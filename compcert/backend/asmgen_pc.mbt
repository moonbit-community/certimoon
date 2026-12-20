// CompCert v3.18, backend/Asmgenproof0.v, positions in assembly code.
// See asmgen.mbt for the license. asmgen_code_length and its constructor
// equations relate Coqlib's integer-valued length to HOL's LENGTH.
// asmgen_code_tail_length recovers the exact distance to the suffix.

///|
let asmgen_max_offset : String = "two_power_nat(64) - int_of_num(1)"

///|
fn prove_asmgen_code_tail() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let arith = @int.int_arith_tac
  let pos = "∀ pos : Int, "
  let i = "∀ i : Asm_instruction, "
  let code = "∀ c : Asm_code, "
  let codes = "∀ c1 : Asm_code, ∀ c2 : Asm_code, "
  let zero = "int_of_num(0)"
  let one = "int_of_num(1)"
  let head = "asmgen_code_tail(pos, c1, c2) → "
  let aux = @tactics.prove(tm(code + (
    #|∀ z : Int, list_length_z_aux(c, z) == z + int_of_num(LENGTH(c))
  )), seq([
    @lists.list_induct_tac, kildall_asm_rw([
      thm("list_length_z_aux"), @lists.thm("LENGTH"), @equal.gsym(@int.thm("INT_OF_NUM_SUC")),
    ]), arith,
  ]))
  lemma("asmgen_code_length", code + "list_length_z(c) == int_of_num(LENGTH(c))",
    seq([rw([thm("list_length_z"), aux]), arith]))
  let length = thm("asmgen_code_length")
  lemma("asmgen_code_length_cons", i + code +
    "list_length_z(CONS(i, c)) == list_length_z(c) + \{one}",
    rw([length, @lists.thm("LENGTH"), @int.thm("INT_OF_NUM_SUC")]))
  lemma("asmgen_code_length_pos", code + "\{zero} <= list_length_z(c)", rw([length, @int.thm("INT_POS")]))
  let cons = thm("asmgen_code_length_cons")
  let positive = thm("asmgen_code_length_pos")
  lemma("asmgen_find_instr_in", code + pos + i +
    "asm_find_instr(pos, c) == SOME(i) → MEM(i, c)",
    seq([rw([thm("asm_find_instr")]), @tactics.match_accept_tac(thm("list_nth_z_in"))]))
  relation("asmgen_code_tail", "(Int, Asm_code, Asm_code) -> Bool", [
    code + "asmgen_code_tail(\{zero}, c, c)",
    pos + i + codes + head + "asmgen_code_tail(pos + \{one}, CONS(i, c1), c2)",
  ])
  let induction = @tactics.match_mp_tac(thm("asmgen_code_tail_induct"))
  let (start, next) = @bool.conj_pair(thm("asmgen_code_tail_rules"))
  let tail = pos + codes + head
  lemma("asmgen_code_tail_pos", tail + "int_of_num(0) <= pos", seq([induction, arith]))
  lemma("asmgen_code_tail_length", tail + "list_length_z(c1) == pos + list_length_z(c2)",
    seq([induction, rw([cons]), arith]))
  let distance = thm("asmgen_code_tail_length")
  let bound = thm("asmgen_code_tail_pos")
  let read = [thm("asm_find_instr"), thm("list_nth_z")]
  let find = @tactics.prove(tm(tail + (
    #|int_of_num(0) <= pos && (∀ j : Asm_instruction, ∀ k : Asm_code,
    #|  c2 == CONS(j, k) → asm_find_instr(pos, c1) == SOME(j))
  )), seq([
    induction, @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([rw([@int.thm("INT_LE_REFL")]), gens, @tactics.disch_then(eq => rw([eq] + read))]),
      seq([gens, @tactics.disch_then(h => {
        let skip = @drule.match_mp(@int.int_arith(tm((
          #|∀ x : Int, int_of_num(0) <= x →
          #| int_of_num(0) <= x + int_of_num(1) && !(x + int_of_num(1) == int_of_num(0))
        ))))(@bool.conjunct1(h))
        let cancel = @int.int_arith(tm("∀ x : Int, x + int_of_num(1) - int_of_num(1) == x"))
        seq([rw(read + [skip, cancel]), @tactics.accept_tac(@simp.rewrite_rule(@list.List(read))(@bool.conjunct2(h)))])
      })]),
    ])),
  ]))
  let suffix = "asmgen_code_tail(pos, c1, CONS(i, c2)) → "
  lemma("asmgen_find_instr_tail", "∀ c1 : Asm_code, " + i + "∀ c2 : Asm_code, " + pos + suffix +
    "asm_find_instr(pos, c1) == SOME(i)", op_meson([find]))
  let args = "∀ body : Asm_code, ∀ ofs : Int, "
  let premise = "asmgen_code_tail(ofs, body, CONS(i, c)) → "
  let bounds = "int_of_num(0) <= ofs && ofs "
  for strict in [false, true] {
    let source = if strict { i + code + premise } else { code + "asmgen_code_tail(ofs, body, c) → " }
    lemma("asmgen_code_tail_bounds_" + (if strict { "2" } else { "1" }),
      args + source + bounds + (if strict { "<" } else { "<=" }) + " list_length_z(body)", seq([
        gens, @tactics.disch_then(h => seq([
          @tactics.mp_tac(@bool.spec(tm("(c : Asm_code)"), positive)),
          @tactics.mp_tac(@drule.match_mp(distance)(h)), @tactics.mp_tac(@drule.match_mp(bound)(h)),
          rw([cons]), arith,
        ])),
      ]))
  }
  let advance = @tactics.prove(tm(tail + (
    #|(∀ i : Asm_instruction, ∀ c : Asm_code, c2 == CONS(i, c) →
    #|   asmgen_code_tail(pos + int_of_num(1), c1, c))
  )), seq([
    induction, @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([gens, @tactics.disch_then(eq => rw([eq])), @tactics.match_mp_tac(next), rw([start])]),
      seq([gens, @tactics.disch_then(ih => seq([
        gens, @tactics.disch_then(eq => {
          let step = @drule.match_mp(ih)(eq)
          @tactics.match_accept_tac(@drule.match_mp(next)(step))
        }),
      ]))]),
    ])),
  ]))
  lemma("asmgen_code_tail_next", args + i + code + premise +
    "asmgen_code_tail(ofs + int_of_num(1), body, c)", op_meson([advance]))
  lemma("asmgen_code_tail_next_int", "∀ body : Asm_code, ∀ ofs : Word[64], " + i + code + (
    $|list_length_z(body) <= \{asmgen_max_offset} →
    #|asmgen_code_tail(integers_unsigned(ofs), body, CONS(i, c)) →
    #|asmgen_code_tail(integers_unsigned(integers_add(ofs, integers_one)), body, c)
  ), seq([
    gens, cminorgen_intros(2, h => {
      let advanced = cminorgen_apply("asmgen_code_tail_next", [h[1]])
      let limits = cminorgen_apply("asmgen_code_tail_bounds_2", [h[1]])
      let add = tm("integers_unsigned((ofs : Word[64])) + int_of_num(1)")
      let ok = @tactics.prove(tm((
        #|∀ n : Int, ∀ len : Int, ∀ mx : Int, len <= mx → int_of_num(0) <= n && n < len →
        #| int_of_num(0) <= n + int_of_num(1) && n + int_of_num(1) <= mx
      )), arith)
      let range = rtlgen_apply(ok, [h[0], limits])
      let roundtrip = @tactics.prove(tm((
        #|∀ z : Int, int_of_num(0) <= z && z <= two_power_nat(64) - int_of_num(1) →
        #| integers_unsigned((integers_repr(z) : Word[64])) == z
      )), seq([gen, @tactics.disch_tac, @tactics.match_mp_tac(thm("integers_unsigned_repr")),
        kildall_asm_rw([@words.thm("DIMINDEX_64")])]))
      rw([thm("integers_add_unsigned"), thm("integers_unsigned_one"), @bool.mp(@bool.spec(add, roundtrip), range), advanced])
    }),
  ]))
  lemma("asmgen_is_tail_code_tail", codes + (
    #|is_tail(c1, c2) → (∃ ofs : Int, asmgen_code_tail(ofs, c2, c1))
  ), seq([@tactics.match_mp_tac(thm("is_tail_induct")), op_meson([start, next])]))
  lemma("asmgen_code_tail_no_bigger", tail + "LENGTH(c2) <= LENGTH(c1)", seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.mp_tac(@drule.match_mp(distance)(h)), @tactics.mp_tac(@drule.match_mp(bound)(h)),
      rw([@equal.gsym(length), @equal.gsym(@int.thm("INT_OF_NUM_LE"))]), arith,
    ])),
  ]))
  lemma("asmgen_code_tail_unique", "∀ body : Asm_code, " + code + pos + (
    #|∀ pos' : Int, asmgen_code_tail(pos, body, c) → asmgen_code_tail(pos', body, c) → pos == pos'
  ), seq([
    gens, cminorgen_intros(2, h => seq([
      @tactics.mp_tac(@drule.match_mp(distance)(h[0])), @tactics.mp_tac(@drule.match_mp(distance)(h[1])),
      arith,
    ])),
  ]))
}
