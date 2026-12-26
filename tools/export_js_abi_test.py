"""Unit tests for tools/export_js_abi.py."""

import json
from pathlib import Path
import tempfile
import unittest

import export_js_abi
from zlib_differential import expose_memory


class ExportJsAbiTest(unittest.TestCase):
    def test_minimal_module_memory_export_and_mutation_rejection(self):
        # Minimal valid Wasm module: 1 type ()->(), 1 func, 1 memory (min 1),
        # 1 export "f" -> func 0, 1 empty code body.
        minimal = (
            b"\0asm\1\0\0\0"
            b"\x01\x04\x01\x60\x00\x00"  # type section
            b"\x03\x02\x01\x00"  # function section
            b"\x05\x03\x01\x00\x01"  # memory section
            b"\x07\x05\x01\x01f\x00\x00"  # export section
            b"\x0a\x04\x01\x02\x00\x0b"  # code section: nop/end
        )
        exported = expose_memory(minimal)
        exports = export_js_abi.verify_memory_export_artifact(minimal, exported)
        self.assertEqual(
            exports,
            [
                {"name": "f", "kind": "function", "index": 0},
                {"name": "memory", "kind": "memory", "index": 0},
            ],
        )
        # Idempotent when memory is already exported.
        self.assertEqual(expose_memory(exported), exported)
        # Mutating any code byte must be rejected.
        tampered = bytearray(exported)
        tampered[-1] ^= 1
        with self.assertRaises(ValueError):
            export_js_abi.verify_memory_export_artifact(minimal, bytes(tampered))

    def test_export_all_and_check_roundtrip(self):
        if not (export_js_abi.BUILD / "crc32/crc32.wasm").is_file():
            self.skipTest("release binaries not built yet")
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "js-abi"
            manifest = export_js_abi.export_all(export_js_abi.BUILD, out)
            self.assertEqual(set(manifest["codecs"].keys()), set(export_js_abi.CODECS))
            for name, entry in manifest["codecs"].items():
                self.assertTrue(entry["non_export_sections_identical"])
                self.assertGreater(entry["exported_bytes"], entry["source_bytes"])
                self.assertIn(
                    {"name": "memory", "kind": "memory", "index": 0},
                    entry["exports"],
                )
                self.assertTrue((out / f"{name}.wasm").is_file())
            # --check succeeds on untouched directory
            export_js_abi.export_all(export_js_abi.BUILD, out, check=True)
            # --check fails if manifest is tampered
            mpath = out / "manifest.json"
            data = json.loads(mpath.read_text())
            data["schema_version"] = 99
            mpath.write_text(json.dumps(data))
            with self.assertRaises(ValueError):
                export_js_abi.export_all(export_js_abi.BUILD, out, check=True)


if __name__ == "__main__":
    unittest.main()
