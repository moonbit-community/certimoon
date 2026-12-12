// CRC-32 by slicing-by-4 (as zlib's crc32 did before braiding): four bytes
// per iteration with four 256-entry tables, then the bytes left one at a
// time with the first table. Locals: 0 the input pointer p, 1 the bytes
// left n, 2 the tables' address t, 3 the register c.
//
//   local.get 3; i32.const -1; i32.xor; local.set 3       ;; c = ~c
//   local.get 1; i32.const 3; i32.gt_u
//   if
//     loop                                                ;; while n > 3
//       local.get 3; local.get 0; i32.load; i32.xor; local.set 3
//       ;; c = T3[c & 255] ^ T2[(c >> 8) & 255] ^ T1[(c >> 16) & 255] ^ T0[c >> 24]
//       local.get 2; local.get 3; i32.const 255; i32.and; i32.const 2; i32.shl; i32.add
//       i32.load offset=3072
//       local.get 2; local.get 3; i32.const 8; i32.shr_u; i32.const 255; i32.and
//       i32.const 2; i32.shl; i32.add; i32.load offset=2048; i32.xor
//       local.get 2; local.get 3; i32.const 16; i32.shr_u; i32.const 255; i32.and
//       i32.const 2; i32.shl; i32.add; i32.load offset=1024; i32.xor
//       local.get 2; local.get 3; i32.const 24; i32.shr_u
//       i32.const 2; i32.shl; i32.add; i32.load; i32.xor
//       local.set 3
//       local.get 0; i32.const 4; i32.add; local.set 0      ;; p += 4
//       local.get 1; i32.const 4; i32.sub; local.tee 1      ;; n -= 4
//       i32.const 3; i32.gt_u; br_if 0
//     end
//   end
//   local.get 1
//   if
//     loop                                                ;; while n > 0
//       local.get 2
//       local.get 3; local.get 0; i32.load8_u; i32.xor; i32.const 255; i32.and
//       i32.const 2; i32.shl; i32.add; i32.load               ;; T0[(c ^ *p) & 255]
//       local.get 3; i32.const 8; i32.shr_u; i32.xor; local.set 3
//       local.get 0; i32.const 1; i32.add; local.set 0      ;; p += 1
//       local.get 1; i32.const 1; i32.sub; local.tee 1      ;; n -= 1
//       br_if 0
//     end
//   end
//   local.get 3; i32.const -1; i32.xor                    ;; ~c
//
// From the input bytes bs at p (n of them) and the tables at t, it leaves
// ~crc_upd(~c, bs) on the stack: the CRC-32 of bs continued from the
// checksum c, so crc32(bs) for c = 0 (crc32_code_correct).

///|
fn prove_crc32_code() -> Unit raise {
  let w = w32
  let lb = "List[\{w8}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let k = (n : String) => "EConstNum(ConstInt32(word(\{n})))"
  let bin = (op : String) => "Binop(T_i32, Binop_i(\{op}))"
  let gt = "Relop(T_i32, Relop_i(Gt(U)))"
  let tab = (shift : Int, mask : Bool, off : Int) => {
    let s = if shift == 0 { "" } else { "\{k(shift.to_string())}, \{bin("Shr(U)")}, " }
    let m = if mask { "\{k("255")}, \{bin("And")}, " } else { "" }
    "Local_get(2), Local_get(3), \{s}\{m}\{k("2")}, \{bin("Shl")}, \{bin("Add")}, Load(T_i32, NONE, 2, \{off})"
  }
  let body4 = [
    "Local_get(3), Local_get(0), Load(T_i32, NONE, 0, 0), \{bin("Xor")}, Local_set(3)",
    tab(0, true, 3072),
    tab(8, true, 2048),
    bin("Xor"),
    tab(16, true, 1024),
    bin("Xor"),
    tab(24, false, 0),
    bin("Xor"),
    "Local_set(3)",
    "Local_get(0), \{k("4")}, \{bin("Add")}, Local_set(0)",
    "Local_get(1), \{k("4")}, \{bin("Sub")}, Local_tee(1), \{k("3")}, \{gt}, Br_if(0)",
  ].join(", ")
  let body1 = [
    "Local_get(2)",
    "Local_get(3), Local_get(0), Load(T_i32, SOME((Tp_i8, U)), 0, 0), \{bin("Xor")}, \{k("255")}, \{bin("And")}, \{k("2")}, \{bin("Shl")}, \{bin("Add")}, Load(T_i32, NONE, 2, 0)",
    "Local_get(3), \{k("8")}, \{bin("Shr(U)")}, \{bin("Xor")}, Local_set(3)",
    "Local_get(0), \{k("1")}, \{bin("Add")}, Local_set(0)",
    "Local_get(1), \{k("1")}, \{bin("Sub")}, Local_tee(1), Br_if(0)",
  ].join(", ")
  let if4 = "If(Tbv(NONE), [Loop(Tbv(NONE), [\{body4}])], NIL)"
  let if1 = "If(Tbv(NONE), [Loop(Tbv(NONE), [\{body1}])], NIL)"
  let code = program(
    "crc32_code",
    "[Local_get(3), \{k("4294967295")}, \{bin("Xor")}, Local_set(3), Local_get(1), \{k("3")}, \{gt}, \{if4}, Local_get(1), \{if1}, Local_get(3), \{k("4294967295")}, \{bin("Xor")}]",
  )
  let mem = (h : String) => "star(arr(val((t : \{w})), crc_tables), star(pts(val((p : \{w})), (bs : \{lb})), (fp : \{rty})(gs, ms)), \{h})"
  let region = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{mem("h")}"
  let cc = "word_not((c : \{w}))"
  let split = (ys : String, zs : String) => "∃ \{ys} : \{lb}, ∃ \{zs} : \{lb}, lc == [\{i("word_add(p, word(LENGTH(\{ys})))")}, \{i("word(LENGTH(\{zs}))")}, \{i("t")}, \{i("crc_upd(\{cc}, \{ys})")}] && bs == APPEND(\{ys}, \{zs})"
  let fprop = "(lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) =>"
  let state = "(vs : List[Value]) => \{fprop}"
  let inv4 = "\{fprop} \{split("ys", "zs")} && 4 <= LENGTH(zs) && \{mem("h")}"
  let inv1 = "\{fprop} \{split("ys1", "zs1")} && !(zs1 == NIL) && \{mem("h")}"
  let after4 = "\{state} \{split("ys", "zs")} && vs == (vs0 : List[Value]) && \{mem("h")}"
  let after1 = "\{state} vs == (vs0 : List[Value]) && lc == [\{i("word_add(p, n)")}, \{i("word(0)")}, \{i("t")}, \{i("crc_upd(\{cc}, bs)")}] && \{mem("h")}"
  let _ = sym_prove(
    "crc32_code_spec",
    "∀ vs0 : List[Value], ∀ p : \{w}, ∀ n : \{w}, ∀ t : \{w}, ∀ c : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, LENGTH(bs) == val(n) && val(p) + LENGTH(bs) <= 4294967296 && val(t) + 4096 <= 4294967296 → sl_triple(st(vs0, [\{i("p")}, \{i("n")}, \{i("t")}, \{i("c")}], \{region}), \{code}, st(APPEND(vs0, [\{i("word_not(crc_upd(\{cc}, bs))")}]), [\{i("word_add(p, n)")}, \{i("word(0)")}, \{i("t")}, \{i("crc_upd(\{cc}, bs)")}], \{region}))",
    [inv4, inv1],
    crc32_vcs,
    afters=[after4, after1],
    rules=[
      "st_const", "st_binop", "st_relop", "st_local_get", "st_local_set", "st_local_tee", "st_crc_tab_load", "st_crc_word_load",
      "st_crc_byte_load",
    ],
    rws=[@logic.thm("crc_tables_length"), @logic.thm("xor_ones")],
  )
  let _ = lemma(
    "crc32_code_correct",
    "∀ vs0 : List[Value], ∀ p : \{w}, ∀ n : \{w}, ∀ t : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, LENGTH(bs) == val(n) && val(p) + LENGTH(bs) <= 4294967296 && val(t) + 4096 <= 4294967296 → sl_triple(st(vs0, [\{i("p")}, \{i("n")}, \{i("t")}, \{i("word(0)")}], \{region}), \{code}, st(APPEND(vs0, [\{i("crc32(bs)")}]), [\{i("word_add(p, n)")}, \{i("word(0)")}, \{i("t")}, \{i("crc_upd(word_not(word(0)), bs)")}], \{region}))",
    () => seq([
      @simp.rewrite_tac(ths([@logic.thm("crc32")])),
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.match_mp_tac(@logic.thm("crc32_code_spec")),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
}
