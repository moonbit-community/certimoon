"""The streaming ABI is independent of the compiler's private Wasm layout."""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import stream_encode_differential as stream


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
