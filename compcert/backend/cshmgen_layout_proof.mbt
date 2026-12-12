// Cshmgenproof.v, size and alignment after extending a compilation unit.
// See cshmgenproof.mbt for the license.

///|
fn prove_cshmgen_layout() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let small = "ctypes_prog_comp_env((cunit : Clight_program))"
  let large = "ctypes_prog_comp_env((prog : Clight_program))"
  let ctx = "∀ cunit : Clight_program, ∀ prog : Clight_program, ∀ t : Ctypes_type,"
  let assume_link = "ctypes_linkorder_program(cunit, prog)"
  let lift = (name : String, sym : Bool) => {
    let stability = @bool.specl(@list.List([tm(small), tm(large)]), thm("ctypes_\{name}_stable"))
    @tactics.first_assum(ext => {
      let stable = @drule.match_mp(stability)(ext)
      let stable = @bool.spec(tm("(t : Ctypes_type)"), stable)
      @tactics.first_assum(complete => {
        let same = @drule.match_mp(stable)(complete)
        @tactics.accept_tac(if sym { @equal.sym(same) } else { same })
      })
    })
  }
  let invert = (name : String) => seq([
    gens, rw([thm("ctypes_linkorder_program"), thm("cshmgen_" + name)]),
    @tactics.strip_tac, @class.cond_cases_tac,
    asm_rw([@ind_types.distinctness("res"), @ind_types.injectivity("res")]),
    strip, subst_vars(),
  ])
  for name in ["sizeof", "alignof"] {
    lemma("cshmgen_transl_" + name,
      "\{ctx} ∀ n : Int, \{assume_link} → cshmgen_\{name}(\{small}, t) == OK(n) → n == ctypes_\{name}(\{large}, t)",
      seq([invert(name), lift(name, true)]))
  }
  lemma("cshmgen_transl_alignof_blockcopy",
    (
      $|\{ctx} ∀ sz : Int, \{assume_link} → cshmgen_sizeof(\{small}, t) == OK(sz) →
      $|sz == ctypes_sizeof(\{large}, t) && ctypes_alignof_blockcopy(\{small}, t) == ctypes_alignof_blockcopy(\{large}, t)
    ),
    seq([invert("sizeof"), @tactics.first(@list.List([
      lift("sizeof", true), lift("alignof_blockcopy", true),
    ]))]))
}
