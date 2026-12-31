"""CLI selection, Wasm memory export patching and streaming release ABI tests."""

from contextlib import ExitStack, redirect_stdout
from io import StringIO
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import differential
from differential import stream_encode as stream
from wasm_harness import expose_memory, read_u32, u32


class DifferentialCliTest(unittest.TestCase):
    suites = ["crc32", "flate", "zlib", "gzip", "deflate", "stream_encode", "stream_decode"]

    def cli(self, *args):
        script = Path(__file__).with_name("differential.py")
        return subprocess.run([sys.executable, "-B", script, *args], text=True, capture_output=True)

    def test_list(self):
        result = self.cli("--list")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), self.suites)

    def test_default_and_selected_suites(self):
        for args, expected in [
            ([], self.suites),
            (["crc32", "zlib"], ["crc32", "zlib"]),
            (["--only", "zlib,crc32"], ["zlib", "crc32"]),
        ]:
            with self.subTest(args=args), ExitStack() as stack:
                called = []
                for name in self.suites:
                    runner = stack.enter_context(patch(f"differential.{name}.run"))
                    runner.side_effect = lambda name=name: called.append(name)
                with redirect_stdout(StringIO()):
                    differential.main(args)
                self.assertEqual(called, expected)

    def test_unknown_suite_rejected_before_running_any_suite(self):
        for args in (["crc32", "bogus"], ["--only", "crc32,bogus"]):
            with self.subTest(args=args):
                result = self.cli(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("unknown suite 'bogus'", result.stderr)
                self.assertEqual(result.stdout, "")

    def test_single_binary_override(self):
        with patch("differential.zlib.run") as run, redirect_stdout(StringIO()):
            differential.main(["zlib", "--wasm", "custom.wasm"])
            run.assert_called_once_with(Path("custom.wasm"))


WASM = b"\0asm\1\0\0\0"
MEMORY = b"\5\3\1\0\1"
EXPORT = b"\6memory\2\0"


def section(kind, payload):
    return bytes([kind]) + u32(len(payload)) + payload


def export(name, kind=2, index=0):
    return u32(len(name)) + name + bytes([kind]) + u32(index)


class ExposeMemoryTest(unittest.TestCase):
    def test_insert_without_exports_preserves_custom_data_and_code(self):
        old_patch = b"\x07\x10\x01\x0czlib_inflate\x00\x03"
        custom = section(0, b"\x03tag" + old_patch * 12)
        before = WASM + custom + section(1, b"\1\x60\0\0") + section(3, b"\1\0") + MEMORY
        after = section(8, b"\0") + section(10, b"\1\2\0\x0b")
        after += section(11, b"\1\0\x41\0\x0b" + u32(len(old_patch)) + old_patch) + custom
        self.assertEqual(expose_memory(before + after), before + section(7, b"\1" + EXPORT) + after)
        self.assertEqual(expose_memory(WASM + MEMORY), WASM + MEMORY + section(7, b"\1" + EXPORT))

    def test_preserve_alias_large_counts_names_and_lengths(self):
        before = WASM + MEMORY
        for aliases in [[], [b"a" * 115], [b"ram", b"x" * 170],
                        [str(i).encode() for i in range(127)]]:
            with self.subTest(count=len(aliases)):
                entries = b"".join(export(n) for n in aliases)
                old = before + section(7, u32(len(aliases)) + entries)
                want = before + section(7, u32(len(aliases) + 1) + entries + EXPORT)
                self.assertEqual(expose_memory(old), want)
                self.assertEqual(expose_memory(want), want)

    def test_existing_export_and_padded_leb_are_unchanged(self):
        entries = export(b"other", 0, 300) + EXPORT + export("表".encode(), 1, 0)
        module = WASM + MEMORY + section(7, b"\x83\0" + entries)
        self.assertEqual(expose_memory(module), module)
        inputs = b"\1\1m\1x\2\0\1"
        imported = WASM + section(2, inputs)
        self.assertEqual(expose_memory(imported), imported + section(7, b"\1" + EXPORT))

    def test_imports_without_defined_memory(self):
        def imported(*descriptors):
            payload = u32(len(descriptors)) + b"".join(b"\1m\1x" + d for d in descriptors)
            return WASM + section(2, payload)

        others = [b"\0" + u32(300), b"\1\x70\1\1\4", b"\3\x7f\0", b"\4\0\1"]
        module = imported(*others, b"\2\0\1")
        self.assertEqual(expose_memory(module), module + section(7, b"\1" + EXPORT))
        for no_memory in (imported(*others), WASM + section(5, b"\0")):
            with self.assertRaisesRegex(ValueError, "no linear memory"):
                expose_memory(no_memory)

    def test_bad_sections_and_name_conflicts_are_rejected(self):
        for bad in [b"", WASM, WASM + MEMORY + b"\7\x80", WASM + MEMORY + b"\7\4\1",
                    WASM + MEMORY + b"\7\1\1", WASM + MEMORY + section(7, b"\0junk"),
                    WASM + MEMORY + section(7, b"\1" + export(b"memory", 0)),
                    WASM + MEMORY + section(7, b"\1" + export(b"memory", 2, 1)),
                    WASM + MEMORY + section(7, b"\0") * 2]:
            with self.subTest(module=bad), self.assertRaises(ValueError):
                expose_memory(bad)

    def test_leb_boundaries(self):
        for n in (0, 127, 128, 16383, 16384, 2**32 - 1):
            data = u32(n)
            self.assertEqual(read_u32(data, 0), (n, len(data)))
        for bad in (b"\x80", b"\xff" * 4 + b"\x10", b"\x80" * 5 + b"\0"):
            with self.assertRaises(ValueError):
                read_u32(bad, 0)


@unittest.skipUnless(shutil.which("wasm-tools"), "assembling fixtures requires wasm-tools")
class StreamReleaseTest(unittest.TestCase):
    def check_module(self, wat, *, hide_tools=False):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "deflate").mkdir()
            (root / "deflate/deflate.wasm").touch()
            wasm = root / "stream_encode.wasm"
            subprocess.run(["wasm-tools", "parse", "-o", wasm], input=wat,
                           text=True, check=True)
            with patch.multiple(stream, BUILD=root, WASM=wasm):
                if hide_tools:
                    with patch.dict("os.environ", PATH=""):
                        stream.check_release()
                else:
                    stream.check_release()

    def test_private_layout_can_change(self):
        wat = """(module
          (memory 1) (global i32 (i32.const 0)) (table 1 funcref)
          (func (drop (memory.grow (i32.const 0))))
          (func (export "deflate_step"))
          (func (export "deflate_init")))"""
        self.check_module(wat)
        self.check_module(wat, hide_tools=True)

    def test_import_rejected(self):
        with self.assertRaisesRegex(ValueError, "imports"):
            self.check_module("""(module (import "env" "f" (func))
              (func (export "deflate_init")) (func (export "deflate_step")))""")

    def test_both_exports_must_be_functions(self):
        for other in ('', '(memory (export "deflate_step") 1)'):
            with self.subTest(other=other), self.assertRaisesRegex(ValueError, "exports"):
                self.check_module(f'(module (func (export "deflate_init")) {other})',
                                  hide_tools=True)


if __name__ == "__main__":
    unittest.main()
