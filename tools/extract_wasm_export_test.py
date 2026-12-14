#!/usr/bin/env python3
"""Unit tests for tools/extract_wasm_export.py."""

from pathlib import Path
import tempfile
import unittest

import extract_wasm_export as ext


SAMPLE_WAT = """\
(module $sample
  (type (;0;) (func (param i32) (result i32)))
  (type (;1;) (func (param i32 i32) (result i32)))
  (export "entry" (func 2))
  (func (;0;) (type 0) (param i32) (result i32)
    local.get 0
    i32.const 4
    i32.sub
    i32.load align=1
  )
  (func (;1;) (type 0) (param i32) (result i32)
    local.get 0
    i32.const 99
    i32.add
  )
  (func (;2;) (type 1) (param i32 i32) (result i32)
    (local i32)
    local.get 0
    call 0
    local.tee 2
    local.get 1
    i32.lt_s
    if ;; label = @1
    else
      i32.const -1
      return
    end
    local.get 2
  )
  (@producers
    (processed-by "moonc" "test-ver")
  )
)
"""


class ExtractWasmExportTest(unittest.TestCase):
    def test_closure_prunes_unreachable_and_remaps_calls(self):
        funcs, exp_idx, producer, block_types = ext.extract_export_closure(SAMPLE_WAT, "entry")
        self.assertEqual(block_types, [])
        self.assertEqual(producer, "moonc test-ver")
        self.assertEqual(exp_idx, 1)
        self.assertEqual([f.orig_index for f in funcs], [0, 2])
        self.assertEqual([f.new_index for f in funcs], [0, 1])
        self.assertEqual(funcs[0].wat.splitlines()[-1], "i32.load offset=0 align=2**0")
        self.assertIn("call 0", funcs[1].wat)
        self.assertIn("i32.const 4294967295", funcs[1].wat)
        self.assertEqual(funcs[1].locals, ("i32",))

    def test_missing_export_raises(self):
        with self.assertRaisesRegex(ValueError, "not found"):
            ext.extract_export_closure(SAMPLE_WAT, "does_not_exist")

    def test_unsupported_opcode_raises(self):
        bad_wat = """\
(module
  (export "bad" (func 0))
  (func (;0;) (param i32) (result f32)
    local.get 0
    f32.reinterpret_i32
  )
)
"""
        with self.assertRaisesRegex(ValueError, "unsupported"):
            ext.extract_export_closure(bad_wat, "bad")

    def test_loop_with_params_keeps_type_index(self):
        wat = """\
(module
  (type (;0;) (func (param i32) (result i32)))
  (type (;1;) (func (param i32 i32) (result i32)))
  (export "count" (func 0))
  (func (;0;) (type 0) (param i32) (result i32)
    (local i32)
    i32.const 0
    local.get 0
    loop (type 1) (param i32 i32) (result i32) ;; label = @1
      local.set 1
      local.tee 0
      local.get 1
      i32.lt_s
      if (result i32) ;; label = @2
        local.get 0
        i32.const 1
        i32.add
        local.get 1
        br 1 (;@1;)
      else
        local.get 0
      end
    end
  )
)
"""
        funcs, _, _, block_types = ext.extract_export_closure(wat, "count")
        self.assertIn("loop (type 1)", funcs[0].wat)
        self.assertIn("if (result i32)", funcs[0].wat)
        self.assertIn("br 1", funcs[0].wat)
        self.assertEqual(
            block_types,
            [ext.WasmType(("i32",), ("i32",)), ext.WasmType(("i32", "i32"), ("i32",))],
        )
        rendered = ext.render_moonbit_code(funcs, 0, "count", "cnt", "x.wasm", None, block_types)
        self.assertIn('let cnt_type_params : Array[Array[String]] = [["i32"], ["i32", "i32"]]', rendered)
        self.assertIn('let cnt_type_results : Array[Array[String]] = [["i32"], ["i32"]]', rendered)

    def test_globals_and_data_segments_extracted(self):
        wat = """\
(module
  (type (;0;) (func (result i32)))
  (memory (;0;) 1)
  (global (;0;) i32 i32.const 10032)
  (export "read_tbl" (func 0))
  (func (;0;) (type 0) (result i32)
    global.get 0
    i32.load align=1
  )
  (data (;0;) (i32.const 10028) "\\00\\01\\00\\00\\960\\07w")
)
"""
        funcs, _, _, block_types = ext.extract_export_closure(wat, "read_tbl")
        globals_, data_segs = ext.extract_globals_and_data(wat, funcs)
        self.assertEqual(len(globals_), 1)
        self.assertEqual(globals_[0].init, 10032)
        self.assertEqual(len(data_segs), 1)
        self.assertEqual(data_segs[0].offset, 10028)
        self.assertEqual(list(data_segs[0].data), [0, 1, 0, 0, 0x96, ord("0"), 0x07, ord("w")])
        rendered = ext.render_moonbit_code(
            funcs, 0, "read_tbl", "tbl", "x.wasm", None, block_types, globals_, data_segs
        )
        self.assertIn("let tbl_global_inits : Array[Int] = [10032]", rendered)
        self.assertIn("let tbl_data_0_offset : Int = 10028", rendered)
        self.assertIn("0, 1, 0, 0, 150, 48, 7, 119,", rendered)

    def test_write_and_check_roundtrip(self):
        with tempfile.TemporaryDirectory() as td:
            wat_file = Path(td) / "sample.wat"
            out_file = Path(td) / "sample_code_test.mbt"
            theory_file = Path(td) / "theory.md"
            wat_file.write_text(SAMPLE_WAT, encoding="utf-8")

            rc = ext.main(
                [
                    "--wasm",
                    str(wat_file),
                    "--export",
                    "entry",
                    "--prefix",
                    "sample",
                    "--write",
                    str(out_file),
                ]
            )
            self.assertEqual(rc, 0)
            self.assertTrue(out_file.exists())

            funcs, _, _, _ = ext.extract_export_closure(SAMPLE_WAT, "entry")
            indented_0 = "\n".join("  " + ln for ln in funcs[0].wat.splitlines())
            indented_1 = "\n".join("  " + ln for ln in funcs[1].wat.splitlines())
            theory_file.write_text(
                f"program `helper_code`\n\n```\nhelper_code ==\n{indented_0}\n```\n\n"
                f"program `entry_code`\n\n```\nentry_code ==\n{indented_1}\n```\n",
                encoding="utf-8",
            )

            rc_check = ext.main(
                [
                    "--wasm",
                    str(wat_file),
                    "--export",
                    "entry",
                    "--prefix",
                    "sample",
                    "--check",
                    str(out_file),
                    "--theory",
                    str(theory_file),
                    "--theory-programs",
                    "helper_code,entry_code",
                ]
            )
            self.assertEqual(rc_check, 0)

            # Mutating the output file triggers drift detection.
            out_file.write_text(out_file.read_text(encoding="utf-8") + "\n// drift\n", encoding="utf-8")
            rc_fail = ext.main(
                [
                    "--wasm",
                    str(wat_file),
                    "--export",
                    "entry",
                    "--prefix",
                    "sample",
                    "--check",
                    str(out_file),
                ]
            )
            self.assertEqual(rc_fail, 1)


if __name__ == "__main__":
    unittest.main()
