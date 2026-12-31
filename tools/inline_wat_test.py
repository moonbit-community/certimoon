"""Source importer tests. All mutations are confined to temporary trees."""

from dataclasses import replace
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import inline_wat as inline


class ImportTest(unittest.TestCase):
    def setUp(self):
        self.sources = inline.discover(inline.ROOT)

    def test_inventory(self):
        self.assertEqual(len(self.sources), 60)
        self.assertEqual(self.sources.keys(), inline.MANIFEST.keys())
        self.assertEqual(len({key.split("::")[0] for key in self.sources}), 8)
        self.assertEqual([k for k, v in inline.MANIFEST.items() if v == "imported"], [inline.ADLER])
        for name, path in (
            ("raw/deflate::history_ptr", "raw/deflate/entry.mbt"),
            ("raw/deflate::end_view", "raw/deflate/standard.mbt"),
            ("raw/inflate::publish", "raw/inflate/entry.mbt"),
        ):
            src = self.sources[f"{inline.MODULE}/{name}"]
            self.assertEqual(src.path, Path("zlib.wasm") / path)

    def test_source_layout(self):
        src = self.sources[inline.ADLER]
        func, wat = inline.normalize(src, inline.wasm.find_wasm_tools())
        self.assertEqual(func.params, ("i32",) * 4)
        self.assertEqual(func.results, ("i32",))
        self.assertEqual(func.locals, ("i32",) * 4 + ("v128",) * 8)
        self.assertIn("local.set 6\nloop\n  loop\n    local.get 4", wat)
        self.assertIn("v128.load offset=0 align=2**4\n      local.set 14", wat)
        self.assertIn("v128.load offset=16 align=2**4\n      local.set 15", wat)
        self.assertIn("v128.const i32x4 0x001f0020", wat)

    def test_flatten_and_resolve(self):
        src = self.sources[inline.MODULE + "/raw/adler32::expected"]
        wat = """(func (param $x i32) (result i32) (local $y i32)
          (local.set $y (i32.add (local.get $x) (i32.const 1)))
          (block $out (loop $again (br_if $out (local.get $y)) (br $again)))
          (local.get $y))"""
        func, body = inline.normalize(replace(src, wat=wat), inline.wasm.find_wasm_tools())
        self.assertEqual(func.locals, ("i32",))
        self.assertEqual(body, """local.get 0
i32.const 1
i32.add
local.set 1
block
  loop
    local.get 1
    br_if 1
    br 0
  end
end
local.get 1""")

    def test_reject_invalid_or_unsupported_wat(self):
        src = self.sources[inline.MODULE + "/raw/adler32::expected"]
        for expr in (
            "local.get $missing", "local.get 2", "br $unknown", "i32.add",
            "f32.const 0 i32.reinterpret_f32", "local.get 0 call 0",
            "local.get 0) (func", "global.get 0", "i32.const 0 i32.load align=8",
        ):
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                inline.normalize(
                    replace(src, wat=f"(func (param i32) (result i32) {expr})"),
                    inline.wasm.find_wasm_tools(),
                )
        with self.assertRaisesRegex(ValueError, "signature mismatch"):
            inline.normalize(replace(src, wat="(func)"), inline.wasm.find_wasm_tools())

    def test_require_validation_tool(self):
        with mock.patch.object(inline.wasm, "find_wasm_tools", return_value=None):
            with self.assertRaisesRegex(RuntimeError, "wasm-tools"):
                inline.outputs(inline.ROOT)


class FreshnessTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        shutil.copytree(inline.ROOT / "zlib.wasm", self.root / "zlib.wasm")
        for path in (inline.INVENTORY, inline.GENERATED, Path("tools/inline_wat.py"),
                     Path("tools/extract_wasm_export.py")):
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(inline.ROOT / path, self.root / path)
        self.adler = self.root / "zlib.wasm/raw/adler32/adler.wasm.mbt"

    def run_cli(self, mode="--check", error=None, root=None):
        result = subprocess.run(
            [sys.executable, "-B", "tools/inline_wat.py", mode],
            cwd=root or self.root, capture_output=True, text=True,
        )
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr)

    def test_clean_repo(self):
        self.run_cli(root=inline.ROOT)

    def test_source_drift_and_regeneration(self):
        self.adler.write_text(self.adler.read_text().replace("i32.const 5521", "i32.const 5520"))
        self.run_cli(error=str(inline.GENERATED))
        self.run_cli("--write")
        self.run_cli()
        self.assertIn("i32.const 5520", (self.root / inline.GENERATED).read_text())
        # A valid edit to an inventory-only kernel must also invalidate --check.
        self.adler.write_text(self.adler.read_text().replace("i32.load offset=4", "i32.load offset=8"))
        self.run_cli(error=str(inline.INVENTORY))

    def test_missing_or_modified_output(self):
        (self.root / inline.GENERATED).write_text("// edited\n")
        (self.root / inline.INVENTORY).unlink()
        self.run_cli(error=f"stale {inline.GENERATED}, {inline.INVENTORY}")

    def test_new_file_is_not_implicitly_classified(self):
        path = self.adler.with_name("another.mbt")
        path.write_text(
            '/// extern "wasm" fn ignored() -> Unit =\n'
            'extern "wasm" fn extra() -> Unit =\n  #|(func)\n'
        )
        self.run_cli(error="raw/adler32::extra")
        self.run_cli("--write", error="raw/adler32::extra")

    def test_fail_closed_even_on_write(self):
        original = self.adler.read_text()
        for needle, replacement, error in (
            ('extern "wasm" fn expected', 'extern "wasm" fn other', "unclassified kernels"),
            ('extern "wasm" fn expected', 'extern "wasm" fn adler32_update', "duplicate"),
            ('extern "wasm" fn expected', 'extern "wasm" fn[T] expected', "unsupported"),
            ('extern "wasm" fn expected', 'fn expected', "missing kernels"),
            ("i32.load offset=4", "local.get $missing", "::expected"),
            ("i32.load offset=4)", "i32.load offset=4)\n  $|suffix", "unsupported continuation"),
        ):
            with self.subTest(replacement=replacement):
                self.adler.write_text(original.replace(needle, replacement))
                self.run_cli("--write", error=error)
                self.assertEqual((self.root / inline.GENERATED).read_bytes(),
                                 (inline.ROOT / inline.GENERATED).read_bytes())


if __name__ == "__main__":
    unittest.main()
