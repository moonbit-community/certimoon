// Ctypes.v, the type and fundef linker instances used by linkorder_program.
// See ctypes.mbt for the license. The order on Ctypes programs uses the
// AST order and preservation of composite lookups.

///|
fn define_ctypes_linkorder() -> Unit raise {
  def("ctypes_linker_types",
    (
      #|(ctypes_linker_types : Linker[Ctypes_type]) == mk_linker((
      #|  (x : Ctypes_type) => (y : Ctypes_type) => if x == y { SOME(x) } else { NONE },
      #|  (x : Ctypes_type) => (y : Ctypes_type) => x == y))
    ))
  csem_relation("ctypes_linkorder_fundef", "(Ctypes_fundef[F], Ctypes_fundef[F]) -> Bool", [
    "∀ fd : Ctypes_fundef[F], ctypes_linkorder_fundef(fd, fd)",
    (
      #|∀ f : F, ∀ id : List[Char], ∀ sg : Signature,
      #|∀ args : List[Ctypes_type], ∀ res : Ctypes_type, ∀ cc : Calling_convention,
      #|ctypes_linkorder_fundef(Ctypes_External(EF_external(id, sg), args, res, cc), Ctypes_Internal(f))
    ),
  ])
  let ordinary_external = "(∃ id : List[Char], ∃ sg : Signature, ef == EF_external(id, sg))"
  def("ctypes_link_fundef",
    (
      $|∀ x : Ctypes_fundef[F], ∀ y : Ctypes_fundef[F],
      $|ctypes_link_fundef(x, y) == match (x, y) {
      $|  (Ctypes_Internal(f), Ctypes_Internal(g)) => NONE;
      $|  (Ctypes_Internal(f), Ctypes_External(ef, args, res, cc)) =>
      $|    if \{ordinary_external} { SOME(Ctypes_Internal(f)) } else { NONE };
      $|  (Ctypes_External(ef, args, res, cc), Ctypes_Internal(f)) =>
      $|    if \{ordinary_external} { SOME(Ctypes_Internal(f)) } else { NONE };
      $|  (Ctypes_External(ef1, args1, res1, cc1), Ctypes_External(ef2, args2, res2, cc2)) =>
      $|    if ef1 == ef2 && args1 == args2 && res1 == res2 && cc1 == cc2 {
      $|      SOME(Ctypes_External(ef1, args1, res1, cc1))
      $|    } else { NONE }
      $|}
    ))
  def("ctypes_linker_fundef",
    "(ctypes_linker_fundef : Linker[Ctypes_fundef[F]]) == mk_linker((ctypes_link_fundef, ctypes_linkorder_fundef))")
  def("ctypes_linkorder_program",
    (
      #|∀ p1 : Ctypes_program[F], ∀ p2 : Ctypes_program[F],
      #|ctypes_linkorder_program(p1, p2) ==
      #|  (linkorder_program(ctypes_linker_fundef, ctypes_linker_types, ctypes_program_of_program(p1), ctypes_program_of_program(p2)) &&
      #|   (∀ id : Positive, ∀ co : Ctypes_composite, ptree_get(id, ctypes_prog_comp_env(p1)) == SOME(co) →
      #|     ptree_get(id, ctypes_prog_comp_env(p2)) == SOME(co)))
    ))
}

///|
fn prove_ctypes_linkorder() -> Unit raise {
  let frep = "(((Ctypes_fundef[F], Ctypes_fundef[F]) -> Option[Ctypes_fundef[F]]), ((Ctypes_fundef[F], Ctypes_fundef[F]) -> Bool))"
  let trep = "(((Ctypes_type, Ctypes_type) -> Option[Ctypes_type]), ((Ctypes_type, Ctypes_type) -> Bool))"
  let projections = [thm("linker_wf"), @pair.thm("FST"), @pair.thm("SND")]
  let fundef_rules = thm("ctypes_linkorder_fundef_rules")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let rinj = @ind_types.injectivity("option")
  let rdis = @ind_types.distinctness("option")
  let inj = @ind_types.injectivity("ctypes_fundef")
  let dis = @ind_types.distinctness("ctypes_fundef")
  let split_rule = @decl.once_rewrite_rule(@list.List([thm("ctypes_linkorder_fundef_cases")]))
  let subst = @tactics.repeat_tac(@tactics.first_x_assum(h => {
    let (l, r) = @kernel.dest_eq(@kernel.concl(h))
    if @kernel.is_var(l) && !@kernel.vfree_in(l, r) {
      @tactics.subst_all_tac(h)
    } else if @kernel.is_var(r) && !@kernel.vfree_in(r, l) {
      @tactics.subst_all_tac(@equal.sym(h))
    } else {
      raise Failure("expected a variable equality")
    }
  }))
  let trans = "ctypes_linkorder_fundef_trans"
  lemma(trans,
    "∀ x : Ctypes_fundef[F], ∀ y : Ctypes_fundef[F], ∀ z : Ctypes_fundef[F], ctypes_linkorder_fundef(x, y) → ctypes_linkorder_fundef(y, z) → ctypes_linkorder_fundef(x, z)",
    seq([
      gens, @tactics.disch_then(h => @tactics.strip_assume_tac(split_rule(h))),
      subst, @tactics.disch_then(h => @tactics.strip_assume_tac(split_rule(h))),
      subst, asm_rw([inj, dis]), meson([fundef_rules, dis]),
    ]))
  let upper = "ctypes_link_fundef_linkorder"
  lemma(upper,
    "∀ x : Ctypes_fundef[F], ∀ y : Ctypes_fundef[F], ∀ z : Ctypes_fundef[F], ctypes_link_fundef(x, y) == SOME(z) → ctypes_linkorder_fundef(x, z) && ctypes_linkorder_fundef(y, z)",
    seq([
      gens, cases_on("(x : Ctypes_fundef[F])", "ctypes_fundef"),
      cases_on("(y : Ctypes_fundef[F])", "ctypes_fundef"),
      rw([thm("ctypes_link_fundef"), rdis]),
      @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)), rw([rdis]),
      @class.cond_cases_tac, asm_rw([rdis, rinj]), strip(), subst,
      @tactics.repeat_tac(@tactics.first_x_assum(h => {
        let _ = @bool.conjunct1(h)
        @tactics.strip_assume_tac(h)
      })),
      @tactics.repeat_tac(@tactics.first_x_assum(h => @tactics.choose_tac(h))),
      subst, asm_rw([fundef_rules]),
    ]))
  lemma("ctypes_linker_fundef_wf",
    "linker_wf(((ctypes_link_fundef, ctypes_linkorder_fundef) : \{frep}))",
    seq([rw(projections), meson([fundef_rules, thm(trans), thm(upper)])]))
  lemma("ctypes_linker_types_wf",
    "linker_wf((((x : Ctypes_type) => (y : Ctypes_type) => if x == y { SOME(x) } else { NONE }, (x : Ctypes_type) => (y : Ctypes_type) => x == y) : \{trep}))",
    seq([
      rw(projections), @tactics.repeat_tac(@tactics.conj_tac), gens,
      @tactics.try_tac(@class.cond_cases_tac), asm_rw([rdis, rinj]),
      strip(), subst, rw([]),
    ]))
  let repr = @bool.conjunct2(thm("linker_tybij"))
  for (name, statement) in [
    ("types", "∀ x : Ctypes_type, ∀ y : Ctypes_type, linkorder(ctypes_linker_types, x, y) == (x == y)"),
    ("fundef", "∀ x : Ctypes_fundef[F], ∀ y : Ctypes_fundef[F], linkorder(ctypes_linker_fundef, x, y) == ctypes_linkorder_fundef(x, y)"),
  ] {
    let valid = thm("ctypes_linker_\{name}_wf")
    let arg = @kernel.rand(@kernel.concl(valid))
    let unpack = @kernel.eq_mp(@bool.ispec(arg, repr), valid)
    lemma("ctypes_linker_\{name}_order", statement,
      rw([thm("linkorder"), thm("ctypes_linker_" + name), unpack, @pair.thm("SND")]))
  }
  lemma("ctypes_linkorder_program_refl",
    "∀ p : Ctypes_program[F], ctypes_linkorder_program(p, p)",
    rw([thm("ctypes_linkorder_program"), thm("linkorder_program_refl")]))
}
