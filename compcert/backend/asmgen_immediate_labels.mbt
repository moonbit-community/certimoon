// CompCert's riscV/Asmgenproof.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.

///|
/// Peel a prefix of explicit instructions and smart constructors. For a
/// constructor the final argument is the intermediate suffix, so transitivity
/// composes its label lemma with the proof for the rest of the code.
fn asmgen_tail_tac(extra? : Array[@kernel.Thm] = []) -> @tactics.Tactic raise {
  let no_label = @tactics.first(@list.List([
    @tactics.first_assum(h => @tactics.match_accept_tac(h)),
  ] + extra.map(h => @tactics.match_accept_tac(h)) + [
    rw([thm("asmgen_nolabel")]),
  ]))
  fn walk(g : @tactics.Goal) -> @tactics.Goalstate raise {
    let k = @basics.strip_comb(g.1).1.unsafe_nth(0)
    let c = @kernel.rand(g.1)
    if @basics.aconv(k, c) {
      return @tactics.match_accept_tac(thm("asmgen_tail_nolabel_refl"))(g)
    }
    let (head, args) = @basics.strip_comb(c)
    let name = @kernel.dest_const(head).0
    if name == "CONS" {
      let cons = @bool.specl(@list.List([args.unsafe_nth(0), args.unsafe_nth(1), k]),
        thm("asmgen_tail_nolabel_cons"))
      let pred = @basics.dest_imp(@kernel.concl(cons)).0
      @tactics.thenl(@tactics.subgoal_then(pred, h => @tactics.match_mp_tac(@bool.mp(cons, h))),
        @list.List([no_label, walk]))(g)
    } else {
      let prefix = @bool.specl(args, thm(name + "_label"))
      let trans = @bool.spec(k, thm("asmgen_tail_nolabel_trans"))
      seq([@tactics.match_mp_tac(@drule.match_mp(trans)(prefix)), walk])(g)
    }
  }
  walk
}

///|
fn prove_asmgen_immediate_labels() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let tail = asmgen_tail_tac()
  for (bits, suffix) in [("32", "w"), ("64", "l")] {
    let word = "Word[\{bits}]"
    let k = "∀ n : \{word}, ∀ k : Asm_code, "
    let params = "∀ rd : Asm_ireg, ∀ rs : Asm_ireg, " + k
    let proof = (name : String) => seq([
      kildall_split("asmgen_make_immed\{bits}((n : \{word}))", "asmgen_immed" + bits),
      kildall_asm_rw([thm(name + bits), thm("asmgen_load_hilo" + bits)]),
      @tactics.try_tac(@class.cond_cases_tac), tail,
    ])
    lemma("asmgen_loadimm\{bits}_label", "∀ r : Asm_ireg, " + k +
      "asmgen_tail_nolabel(k, asmgen_loadimm\{bits}(r, n, k))",
      seq([gens, proof("asmgen_loadimm")]))
    let op = "asmgen_opimm\{bits}_label"
    lemma(op, asmgen_opimm_params(bits) + (
      #|(∀ r1 : Asm_ireg, ∀ r2 : Asm_ireg0, ∀ r3 : Asm_ireg0, asmgen_nolabel(op(r1, r2, r3))) →
      $|(∀ r1 : Asm_ireg, ∀ r2 : Asm_ireg0, ∀ i : \{word}, asmgen_nolabel(opimm(r1, r2, i))) →
      $|asmgen_tail_nolabel(k, asmgen_opimm\{bits}(op, opimm, rd, rs, n, k))
    ), seq([gens, @tactics.disch_tac, @tactics.disch_tac, proof("asmgen_opimm")]))
    for (reg, imm) in asmgen_imm_ops {
      let name = "asmgen_\{reg}imm\{bits}"
      let rule = kildall_spec_at(thm(op), [
        "Asm_P\{reg}\{suffix}", "Asm_P\{imm}\{suffix}",
        "(rd : Asm_ireg)", "(rs : Asm_ireg)", "(n : \{word})", "(k : Asm_code)",
      ])
      lemma(name + "_label", params + "asmgen_tail_nolabel(k, \{name}(rd, rs, n, k))",
        seq([gens, rw([thm(name)]), cminorgen_premises(rule), rw([thm("asmgen_nolabel")])]))
    }
  }
  lemma("asmgen_addptrofs_label", (
    #|∀ rd : Asm_ireg, ∀ rs : Asm_ireg, ∀ n : Word[64], ∀ k : Asm_code,
    #|asmgen_tail_nolabel(k, asmgen_addptrofs(rd, rs, n, k))
  ), seq([gens, rw([thm("asmgen_addptrofs")]), @class.cond_cases_tac, tail]))
}
