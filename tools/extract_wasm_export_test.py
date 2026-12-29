#!/usr/bin/env python3
"""Unit tests for tools/extract_wasm_export.py."""

from contextlib import redirect_stderr, redirect_stdout
import hashlib
import io
from pathlib import Path
import subprocess
import tempfile
import textwrap
import unittest
from unittest import mock

import extract_wasm_export as ext


SAMPLE_WAT = """\
(module $sample
  (type (;0;) (func (param i32) (result i32)))
  (type (;1;) (func (param i32 i32) (result i32)))
  (memory 1)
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


SPARSE_WAT = """\
(module
  (memory 1 2)
  (global i32 (i32.const 7))
  (data (i32.const 32) "abc")
  (func) (func)
  (func $shared (param i32) (result i32) local.get 0 i32.const 1 i32.add)
  (func) (func)
  (func $twice (param i32) (result i32) local.get 0 call $shared call $shared)
  (func)
  (func (export "second") (param i32) (result i32) local.get 0 call $shared)
  (func)
  (func $main (export "entry") (param i32) (result i32) (local i32)
    local.get 0 call $twice))
"""


class ExtractWasmExportTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.wat = Path(tmp.name) / "sample.wat"
        self.output = Path(tmp.name) / "sample_code_test.mbt"
        self.theory = Path(tmp.name) / "theory.md"

    def cli(self, mode, *options, path=None, expected=0):
        with redirect_stderr(io.StringIO()) as errors, redirect_stdout(io.StringIO()):
            rc = ext.main([
                "--wasm", str(path or self.wat), "--export", "entry", "--prefix", "sample",
                mode, str(self.output), *options,
            ])
        self.assertEqual(rc, expected, errors.getvalue())
        return errors.getvalue()

    def write_bindings(self, wat):
        self.wat.write_text(wat)
        self.cli("--write")
        return self.output.read_text()

    def check_mutation(self, original, mutated, expected_diff):
        # Even replacing the SHA-256 in the old bindings must not hide state drift.
        old = self.output.read_text()
        old_hash = hashlib.sha256(original.encode()).hexdigest()
        new_hash = hashlib.sha256(mutated.encode()).hexdigest()
        self.assertIn(old_hash, old)
        self.wat.write_text(mutated)
        self.assertIn("out of sync", self.cli("--check", expected=1))
        self.output.write_text(old.replace(old_hash, new_hash))
        diff = self.cli("--check", expected=1)
        self.assertIn(expected_diff, diff)
        self.output.write_text(old)

    def test_closure_prunes_unreachable_functions(self):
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

    def test_sparse_manifest_and_module_state(self):
        funcs, ordinal, _, _ = ext.extract_export_closure(SPARSE_WAT, "entry")
        self.assertEqual(ordinal, 2)
        self.assertEqual([(f.new_index, f.orig_index, f.callees) for f in funcs],
                         [(0, 2, ()), (1, 5, (2, 2)), (2, 9, (5,))])
        self.assertEqual(funcs[2].exports, ("entry",))
        generated = self.write_bindings(SPARSE_WAT)
        for field in ["sample_export_index : Int = 9", "sample_func_indices : Array[Int] = [2, 5, 9]",
                      "ordinal: 2, index: sample_func_indices[2]", "callees: [2, 2]",
                      'exports: ["entry"], callees: [5]', "locals: sample_func_2_locals",
                      "memory: Some((sample_memory_min, sample_memory_max))",
                      "globals: [(sample_global_types[0], sample_global_mutable[0], 7UL)]",
                      "data: [(sample_data_0_offset, sample_data_0_bytes)]",
                      'sha256: "' + hashlib.sha256(SPARSE_WAT.encode()).hexdigest()]:
            self.assertIn(field, generated)
        self.cli("--check")

    def test_aliases_and_repeated_roots_share_one_manifest_entry(self):
        wat = """(module (func $shared (export "entry") (export "alias"))
                   (func (export "second") call $shared))"""
        names = ["entry", "alias", "entry", "second"]
        funcs, ordinal, _, _ = ext.extract_export_closure(wat, names)
        self.assertEqual(ordinal, 0)
        self.assertEqual([f.exports for f in funcs], [("entry", "alias"), ("second",)])
        self.assertEqual(funcs[0].export_name, "entry")
        self.assertEqual(funcs[1].callees, (0,))
        self.wat.write_text(wat)
        options = [v for name in names[1:] for v in ("--export", name)]
        self.cli("--write", *options)
        bindings = self.output.read_text()
        self.assertEqual(bindings.count('exports: ["entry", "alias"]'), 1)
        self.assertIn('sample_func_0_wat : String = ""', bindings)
        self.cli("--check", *options)

    def test_multi_export_union_and_scoped_native_checks(self):
        funcs, ordinal, _, _ = ext.extract_export_closure(SPARSE_WAT, ["entry", "second"])
        self.assertEqual([f.orig_index for f in funcs], [2, 5, 7, 9])
        self.assertEqual(ordinal, 3)
        self.assertEqual([f.callees for f in funcs], [(), (2, 2), (2,), (5,)])
        self.assertEqual(funcs[2].exports, ("second",))
        ty = "[T_num(T_i32)]"
        listing = "Func_native(inst, Tf(NIL,NIL), NIL, unrelated_code)\n"
        for fn in funcs:
            prog = f"code_{fn.orig_index}"
            listing += f"program `{prog}`\n\n```\n{prog} ==\n{textwrap.indent(fn.wat, '  ')}\n```\n"
            locals_ = ty if fn.locals else "NIL"
            listing += (f"EL(sfunc_ind(inst, {fn.orig_index}), fs) == "
                        f"Func_native(inst, Tf({ty}, {ty}), {locals_}, {prog})\n")
        self.theory.write_text(listing)
        options = ["--theory", str(self.theory), "--theory-programs"]
        self.write_bindings(SPARSE_WAT)
        self.cli("--check", *options, "code_2,code_5,code_9")
        self.cli("--write", "--export", "second")
        union = ["--export", "second", *options, "code_2,code_5,code_7,code_9"]
        self.cli("--check", *union)
        # Check every selected occurrence, even with unrelated natives nearby.
        for old, new, error in [
            ("inst, 7", "inst, 3", "index drift"),
            ("call 5", "call 2", "snapshot drift"),
            (f"{ty}, code_9", "NIL, code_9", "locals drift"),
            ("Tf([T_num(T_i32)]", "Tf([T_num(T_i64)]", "signature drift"),
        ]:
            with self.subTest(mutation=old):
                self.theory.write_text(listing.replace(old, new, 1))
                self.assertIn(error, self.cli("--check", *union, expected=1))

    def test_sparse_drift_survives_replacing_hash(self):
        self.write_bindings(SPARSE_WAT)
        for field, old, new, diff in [
            ("signature", '(export "entry") (param i32)', '(export "entry") (param i32 i64)',
             'params : Array[String] = ["i32", "i64"]'),
            ("body", "i32.const 1 i32.add", "i32.const 8 i32.add", "#|i32.const 8"),
            ("call target", "call $twice", "call $shared", "callees: [2]"),
            ("module index", "(func $main", "(func) (func $main", "[2, 5, 10]"),
            ("local type", "(local i32)", "(local i64)", 'locals : Array[String] = ["i64"]'),
            ("active data", '"abc"', '"abd"', "97, 98, 100"),
        ]:
            with self.subTest(field=field):
                self.check_mutation(SPARSE_WAT, SPARSE_WAT.replace(old, new), diff)

    def test_bulk_memory_indices(self):
        def normalize(op):
            operands = "local.get 0\n    local.get 1\n    i32.const 4"
            wat = SAMPLE_WAT.replace("local.tee 2", f"{operands}\n    {op}\n    local.tee 2")
            return ext.extract_export_closure(wat, "entry")[0][-1].wat

        for op, indices in (("memory.copy", "0 0"), ("memory.fill", "0")):
            with self.subTest(op=op):
                self.assertIn(op, normalize(op).splitlines())
                self.assertEqual(normalize(f"{op} {indices}"), normalize(op))
        for op in ("memory.copy 0 1", "memory.copy 1 0", "memory.copy 0",
                   "memory.fill 1", "memory.fill 0 0", "memory.fill $other"):
            with self.subTest(op=op), self.assertRaisesRegex(ValueError, "memory indices"):
                normalize(op)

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

    def test_original_indices_survive_imports_and_unreachable_functions(self):
        wat = """(module
          (import "unused" "external" (func))
          (func)
          (func $helper (result i32) i32.const 3)
          (func (export "entry") (result i32) call $helper))"""
        funcs, idx, _, _ = ext.extract_export_closure(wat, "entry")
        self.assertEqual(idx, 1)
        self.assertEqual([f.orig_index for f in funcs], [2, 3])
        self.assertEqual(funcs[1].wat, "call 2")
        bindings = self.write_bindings(wat)
        self.assertIn("sample_func_indices : Array[Int] = [2, 3]", bindings)
        self.assertIn("#|call 2", bindings)

    def test_constant_address_data_mutation(self):
        wat = """(module
          (memory 1)
          (func (export "entry") (result i32) i32.const 100 i32.load8_u)
          (data (i32.const 100) "a"))"""
        mutated = wat.replace('"a"', '"b"')
        original = self.write_bindings(wat)
        self.assertIn("sample_data_0_offset : Int = 100", original)
        self.assertIn("sample_data_0_bytes : Array[Int] = [\n  97,", original)
        self.assertIn("sample_memory_min : Int = 1", original)
        self.assertIn("sample_memory_max : Int? = None", original)
        self.check_mutation(wat, mutated, "98,")
        updated = self.write_bindings(mutated)
        self.assertIn("sample_data_0_bytes : Array[Int] = [\n  98,", updated)
        self.assertNotEqual(original, updated)

    def test_multiple_active_segments_preserve_order_offsets_and_literal_bytes(self):
        wat = r'''(module
          (memory 1 2) (; (data "ignored") (; nested ;) ;)
          (func (export "entry"))
          (data $first (memory 0) (offset (i32.const 100))
            "(;;)" "\00" "\22")
          (data (i32.const 100) "b") (data (i32.const 200) ""))'''
        globals_, segments = ext.parse_globals_and_data(wat)
        self.assertEqual(globals_, {})
        self.assertEqual(segments, [
            ext.WasmDataSegment(0, 100, b'(;;)\x00"'),
            ext.WasmDataSegment(1, 100, b'b'),
            ext.WasmDataSegment(2, 200, b''),
        ])
        bindings = self.write_bindings(wat)
        self.assertIn("sample_data_2_offset : Int = 200", bindings)
        self.assertIn("sample_memory_max : Int? = Some(2)", bindings)
        self.check_mutation(wat, wat.replace("1 2", "1 3"), "Some(3)")
        self.check_mutation(wat, wat.replace("1 2", "2 2"), "memory_min : Int = 2")

    def test_global_mutability_type_and_unused_initializer_drift(self):
        wat = """(module
          (global i32 (i32.const 42))
          (global i32 (i32.const 7))
          (func (export "entry") global.get 0 drop))"""
        bindings = self.write_bindings(wat)
        self.assertIn('sample_global_types : Array[String] = ["i32", "i32"]', bindings)
        self.assertIn("sample_global_mutable : Array[Bool] = [false, false]", bindings)
        self.assertIn("sample_global_inits : Array[Int] = [42, 7]", bindings)
        self.check_mutation(wat, wat.replace("global i32", "global (mut i32)", 1),
                            "global_mutable : Array[Bool] = [true, false]")
        self.check_mutation(wat, wat.replace("i32", "i64", 2),
                            'global_types : Array[String] = ["i64", "i32"]')
        self.check_mutation(wat, wat.replace("const 7", "const 8"),
                            "global_inits : Array[Int] = [42, 8]")

    def test_global_initializers_retain_all_bits(self):
        wat = """(module (global (mut i64) (i64.const -1))
          (global i32 (i32.const -1)) (func (export "entry")))"""
        self.assertIn(
            "sample_global_inits : Array[UInt64] = [18446744073709551615UL, 4294967295UL]",
            self.write_bindings(wat),
        )
        self.assertIn("sample_global_inits : Array[Int] = [0xffffffff]",
                      self.write_bindings(wat.replace("(global (mut i64) (i64.const -1))", "")))

    def test_named_global_references_use_module_indices(self):
        wat = """(module (global i32 (i32.const 1))
          (global $counter (mut i32) (i32.const 2))
          (func (export "entry") global.get $counter global.set $counter))"""
        bindings = self.write_bindings(wat)
        self.assertIn("sample_global_inits : Array[Int] = [1, 2]", bindings)
        self.assertIn("#|global.get 1\n  #|global.set 1", bindings)

    def test_reject_unsupported_module_state_even_if_unreferenced(self):
        for field, error in [
            ("(start 0)", "start section"),
            ("(memory 1) (memory 1)", "multi-memory"),
            ("(memory i64 1)", "memory64"),
            ("(memory 1 1 shared)", "shared memory"),
            ('(import "x" "mem" (memory 1))', "imported memory"),
            ('(import "x" "g" (global i32))', "imported global"),
            ("(global f32 (f32.const 1))", "global initializer"),
            ("(global i32 (i64.const 0))", "global initializer"),
            ("(global i32 (i32.const 4294967296))", "out of range"),
            ("(global i32 (global.get 0))", "global initializer"),
            ("(global i32 i32.const 0 i32.const 1 i32.add)", "global initializer"),
        ]:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, error):
                ext.extract_export_closure(f'(module {field} (func (export "entry")))', "entry")

    def test_reject_passive_unsupported_or_malformed_data_instead_of_skipping_it(self):
        for segment in [
            '(data "passive")',
            '(data $named "passive")',
            '(data (global.get 0) "x")',
            '(data (memory 1) (i32.const 0) "x")',
            '(data (i64.const 0) "x")',
            '(data (i32.const 4294967296) "x")',
            '(data (offset i32.const 0 i32.const 1 i32.add) "x")',
            '(data (i32.const 0) "x" extra)',
            '(data (i32.const 0) "\\zz")',
            '(data (i32.const 0) "unterminated)',
            '(data (i32.const 0))',
        ]:
            with self.subTest(segment=segment), self.assertRaises(ValueError):
                ext.extract_globals_and_data(
                    f'(module (memory 1) (data (i32.const 0) "valid") {segment})', []
                )

    def test_cli_rejects_start_and_passive_data(self):
        for field, error in [('(start 0)', "start"), ('(data "a")', "passive")]:
            with self.subTest(field=field):
                self.wat.write_text(f'(module (func (export "entry")) {field})')
                self.assertIn(error, self.cli("--write", expected=1))
                self.assertFalse(self.output.exists())

    @unittest.skipUnless(ext.find_wasm_tools(), "validation requires wasm-tools")
    def test_validate_rejects_semantically_invalid_wat_and_binary_before_writing(self):
        # Parsing and printing both succeed. Only validation detects the bad return type.
        invalid = b'(module (func (export "entry") (result i32) i64.const 0))'
        self.wat.write_bytes(invalid)
        binary = self.wat.with_suffix(".wasm")
        binary.write_bytes(subprocess.check_output(
            [ext.find_wasm_tools(), "parse", "-"], input=invalid
        ))
        for path in (self.wat, binary):
            with self.subTest(suffix=path.suffix):
                error = self.cli("--write", path=path, expected=1)
                self.assertIn("wasm-tools validate failed", error)
                self.assertFalse(self.output.exists())

    @unittest.skipUnless(ext.find_wasm_tools(), "binary extraction requires wasm-tools")
    def test_provenance_hashes_the_input_binary(self):
        binary = self.wat.with_suffix(".wasm")
        binary.write_bytes(subprocess.check_output(
            [ext.find_wasm_tools(), "parse", "-"], input=SAMPLE_WAT.encode()
        ))
        self.cli("--write", path=binary)
        bindings = self.output.read_text()
        self.assertIn("// SHA-256: " + hashlib.sha256(binary.read_bytes()).hexdigest(), bindings)
        self.assertIn("// Validated and printed by wasm-tools ", bindings)

    @mock.patch.object(ext, "find_wasm_tools", return_value=None)
    def test_fallback_only_accepts_text_and_still_checks_module_state(self, _):
        self.assertIn("sample_func_indices", self.write_bindings(SAMPLE_WAT))
        self.wat.write_text('(module (func (export "entry")) (start 0))')
        self.assertIn("start section", self.cli("--write", expected=1))
        binary = self.wat.with_suffix(".wasm")
        binary.write_bytes(b"\0asm")
        self.assertIn("wasm-tools is required", self.cli("--write", path=binary, expected=1))

    def test_write_and_check_roundtrip(self):
        original = self.write_bindings(SAMPLE_WAT)
        funcs, _, _, _ = ext.extract_export_closure(SAMPLE_WAT, "entry")
        names = ["helper_code", "entry_code"]
        listing = "".join(
            f"program `{name}`\n\n```\n{name} ==\n{textwrap.indent(fn.wat, '  ')}\n```\n"
            for name, fn in zip(names, funcs)
        )
        options = ["--theory", str(self.theory), "--theory-programs", ",".join(names)]
        self.theory.write_text(listing)
        self.cli("--check", *options)
        self.theory.write_text(listing.replace("call 0", "call 1"))
        self.assertIn("snapshot drift for entry_code", self.cli("--check", *options, expected=1))
        self.output.write_text(original + "\n// drift\n")
        self.assertIn("out of sync", self.cli("--check", expected=1))

    def test_vector_memory_arithmetic_and_native_signature(self):
        wat = """(module (memory 1)
          (func (export "entry") (param v128) (result v128) (local v128)
            i32.const 0 i32.const 4 v128.load offset=7 align=1
            i16x8.extend_high_i8x16_u
            v128.const i16x8 -1 1 2 3 4 5 6 7 i16x8.add
            local.tee 1 v128.store
            local.get 0 i16x8.extadd_pairwise_i8x16_u
            i32x4.extadd_pairwise_i16x8_u local.get 1
            i32.const 5 i16x8.splat i32x4.extmul_low_i16x8_u
            i32x4.add i32x4.extract_lane 3 i32x4.splat))"""
        self.write_bindings(wat)
        funcs, _, _, _ = ext.extract_export_closure(wat, "entry")
        fn, = funcs
        self.assertEqual((fn.params, fn.results, fn.locals), (("v128",),) * 3)
        self.assertIn("v128.load offset=7 align=2**0", fn.wat)
        self.assertIn("v128.store offset=0 align=2**4", fn.wat)
        self.assertIn("v128.const i32x4 0x0001ffff 0x00030002 0x00050004 0x00070006", fn.wat)
        listing = "program `entry_code`\n\n```\nentry_code ==\n" + textwrap.indent(fn.wat, "  ") + "\n```\n"
        vec = "[T_vec(T_v128)]"
        native = f"Func_native(inst, Tf({vec}, {vec}), {vec}, entry_code)"
        options = ["--theory", str(self.theory), "--theory-programs", "entry_code"]
        self.theory.write_text(listing + native)
        self.cli("--check", *options)
        self.theory.write_text(listing + native.replace("T_vec(T_v128)", "T_num(T_i32)", 1))
        self.assertIn("signature drift", self.cli("--check", *options, expected=1))

    def test_vector_immediates(self):
        for literal in ("i8x16 " + "-1 " * 16, "i64x2 -1 0xffffffffffffffff"):
            wat = f'(module (func (export "entry") (result v128) v128.const {literal}))'
            funcs, _, _, _ = ext.extract_export_closure(wat, "entry")
            self.assertEqual(funcs[0].wat, "v128.const i32x4" + " 0xffffffff" * 4)
        for body in ("i32x4.extract_lane 4", "v128.const i32x4 0 0 0",
                     "v128.const i64x2 0 -9223372036854775809",
                     "v128.load align=32", "v128.store offset=4294967296"):
            with self.assertRaises(ValueError):
                ext.extract_export_closure(f'(module (func (export "entry") {body}))', "entry")

    def test_theory_checks_every_signature_and_local_list(self):
        wat = """(module (func (export "entry") (param i32 i64) (result i64)
          (local i32 i64) local.get 1))"""
        self.write_bindings(wat)
        listing = "program `entry_code`\n\n```\nentry_code ==\n  local.get 1\n```\n"
        native = """EL(sfunc_ind(inst, 0), fs) == Func_native(
          inst, Tf([T_num(T_i32), T_num(T_i64)], [T_num(T_i64)]),
          [T_num(T_i32),
           T_num(T_i64)], entry_code)\n"""
        options = ["--theory", str(self.theory), "--theory-programs", "entry_code"]
        self.theory.write_text(listing + native)
        self.cli("--check", *options)
        for old, new, error in [
            ("T_i32", "T_i64", "signature drift"),
            ("[T_num(T_i64)]", "NIL", "signature drift"),
            ("T_num(T_i32),\n", "T_num(T_i64),\n", "locals drift"),
            ("T_num(T_i32),\n", "", "locals drift"),
            ("inst, 0", "inst, 1", "index drift"),
            ("entry_code)", "entry_code", "malformed Func_native"),
        ]:
            with self.subTest(change=(old, new)):
                self.theory.write_text(listing + native + native.replace(old, new, 1))
                self.assertIn(error, self.cli("--check", *options, expected=1))

    def test_theory_rejects_missing_native_declaration(self):
        funcs, _, _, _ = ext.extract_export_closure(SAMPLE_WAT, "entry")
        native = "Func_native(inst, Tf([T_num(T_i32)], [T_num(T_i32)]), NIL, helper_code)"
        with self.assertRaisesRegex(ValueError, "missing Func_native declaration for entry_code"):
            ext.check_theory_signatures(native, dict(zip(["helper_code", "entry_code"], funcs)))

    def test_ignore_metadata_allows_producer_change_but_rejects_code_change(self):
        self.write_bindings(SAMPLE_WAT)
        # Producer/sha256 metadata change fails strict --check but passes --ignore-metadata.
        self.wat.write_text(SAMPLE_WAT.replace("test-ver", "other-ver"))
        self.cli("--check", expected=1)
        self.cli("--check", "--ignore-metadata", expected=0)
        # Actual Wasm instruction drift must still fail --ignore-metadata.
        self.wat.write_text(SAMPLE_WAT.replace("i32.const 4", "i32.const 8"))
        self.assertIn("i32.const 8", self.cli("--check", "--ignore-metadata", expected=1))


if __name__ == "__main__":
    unittest.main()
