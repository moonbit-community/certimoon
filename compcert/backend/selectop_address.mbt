// SelectOp.vp and SelectOpproof.v, addressing modes. See selectop.mbt.
// symbol_is_relocatable is a parameter, as in the upstream implementation.

///|
fn define_selectop_addressing() -> Unit raise {
  def("selectop_addressing", (
    #|∀ reloc : (Positive) -> Bool, ∀ chunk : Memory_chunk, ∀ a : Cminorsel_expr,
    #|selectop_addressing(reloc, chunk, a) == (match a {
    #|  CminorSel_Eop(Oaddrstack(n), CminorSel_Enil) => (Ainstack(n), CminorSel_Enil);
    #|  CminorSel_Eop(Oaddrsymbol(id, ofs), CminorSel_Enil) =>
    #|    if reloc(id) { (Aindexed(integers_zero), CminorSel_Econs(a, CminorSel_Enil)) }
    #|    else { (Aglobal(id, ofs), CminorSel_Enil) };
    #|  CminorSel_Eop(Oaddimm(i), CminorSel_Econs(t, CminorSel_Enil)) =>
    #|    (Aindexed(ptrofs_of_int(i)), CminorSel_Econs(t, CminorSel_Enil));
    #|  CminorSel_Eop(Oaddlimm(l), CminorSel_Econs(t, CminorSel_Enil)) =>
    #|    (Aindexed(ptrofs_of_int64(l)), CminorSel_Econs(t, CminorSel_Enil));
    #|  other => (Aindexed(integers_zero), CminorSel_Econs(a, CminorSel_Enil))
    #|})
  ))
}

///|
fn prove_selectop_addressing() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let pointer = (name : String, bits : Int, ctor : String, offset : String) => @tactics.prove(@common.tm((
    $|∀ x : Val, ∀ i : Word[\{bits}], ∀ b : Positive, ∀ ofs : Word[64],
    $|val_\{name}(x, \{ctor}(i)) == Vptr(b, ofs) →
    $|  val_offset_ptr(x, \{offset}(i)) == Vptr(b, ofs)
  )), seq([
    gens, cases_on("x", "Val", "val"),
    rw([thm("val_" + name), thm("val_offset_ptr"), thm("archi_ptr64"), @ind_types.distinctness("val")]),
  ]))
  let nil = @bool.conjunct1(thm("cminorsel_eval_exprlist_rules"))
  let cons = @bool.conjunct2(thm("cminorsel_eval_exprlist_rules"))
  let addr = [thm("eval_addressing"), thm("eval_addressing_with_symbols"), @ind_types.injectivity("option")]
  let direct = seq([@tactics.exists_tac(@common.tm("(NIL : List[Val])")), rw([nil] + addr)])
  let absolute = seq([rw(selectop_eval_rules()), @tactics.disch_tac, direct, op_meson([])])
  let fallback = seq([
    @tactics.disch_tac, @tactics.exists_tac(@common.tm("[Vptr(b, ofs)]")),
    rw([thm("val_offset_ptr"), thm("integers_add_zero")] + addr),
    op_meson([nil, cons]),
  ])
  let indexed = (fact : @kernel.Thm) => seq([
    rw(selectop_eval_rules()), @tactics.strip_tac,
    @tactics.exists_tac(@common.tm("[(x : Val)]")), rw(addr),
    @tactics.conj_tac, op_meson([nil, cons, fact]),
  ])
  let eval = selectop_eval
  let mode = "selectop_addressing(reloc, chunk, a)"
  lemma("selectop_eval_addressing", cminorsel_eval_context + (
    #|∀ reloc : (Positive) -> Bool, ∀ chunk : Memory_chunk, ∀ a : Cminorsel_expr, ∀ b : Positive, ∀ ofs : Word[64],
    $|\{eval}a, Vptr(b, ofs)) → (∃ vl : List[Val],
    $|  cminorsel_eval_exprlist(ge, sp, e, m, le, SND(\{mode}), vl) &&
    $|  eval_addressing(ge, sp, FST(\{mode}), vl) == SOME(Vptr(b, ofs)))
  ), seq([
    gens, rw([thm("selectop_addressing")]),
    selectop_match([
      absolute, @tactics.thenl(@class.cond_cases_tac, @list.List([fallback, absolute])),
      indexed(pointer("add", 32, "Vint", "ptrofs_of_int")),
      indexed(pointer("addl", 64, "Vlong", "ptrofs_of_int64")), fallback,
    ]),
  ]))
}
