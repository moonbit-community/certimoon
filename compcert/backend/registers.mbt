// CompCert's backend/Registers.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// Reg is Positive, Reg.eq is HOL equality, Reg.typenv is PMap over Typ,
// and Regmap is the PMap implementation from lib/maps.mbt. Coq's #,
// ## and update notations expand to pmap_get, MAP and pmap_set.
// Regset (FSetAVL) has no callers in RTL or Renumber.

///|
fn define_registers() -> Unit raise {
  let regmap = "(A, Ptree_tree[A])"
  def("regmap_optget",
    "(regmap_optget : (Option[Positive], A, \{regmap}) -> A)(NONE, dfl, rs) == dfl && regmap_optget(SOME(r), dfl, rs) == pmap_get(r, rs)")
  def("regmap_optset",
    "(regmap_optset : (Option[Positive], A, \{regmap}) -> \{regmap})(NONE, v, rs) == rs && regmap_optset(SOME(r), v, rs) == pmap_set(r, v, rs)")
  def("regmap_setres",
    "(regmap_setres : (Builtin_res[Positive], A, \{regmap}) -> \{regmap})(BR(r), v, rs) == pmap_set(r, v, rs) && regmap_setres(BR_none, v, rs) == rs && regmap_setres(BR_splitlong(hi, lo), v, rs) == rs")
  def("regs_lessdef",
    "∀ rs1 : (Val, Ptree_tree[Val]), ∀ rs2 : (Val, Ptree_tree[Val]), regs_lessdef(rs1, rs2) == (∀ r : Positive, val_lessdef(pmap_get(r, rs1), pmap_get(r, rs2)))")
}

///|
fn prove_registers() -> Unit raise {
  let rs = "(Val, Ptree_tree[Val])"
  let map_regs = (s : String) => "MAP((r : Positive) => pmap_get(r, \{s}), rl)"
  lemma(
    "regs_lessdef_regs",
    "∀ rs1 : \{rs}, ∀ rs2 : \{rs}, regs_lessdef(rs1, rs2) → (∀ rl : List[Positive], val_lessdef_list(\{map_regs("rs1")}, \{map_regs("rs2")}))",
    seq([
      rw([thm("regs_lessdef")]), @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac,
      @lists.list_induct_tac, @simp.asm_rewrite_tac(@list.List([
        @lists.thm("MAP"), thm("val_lessdef_list_nil"), thm("val_lessdef_list_cons"),
      ])),
    ]),
  )
  lemma(
    "set_reg_lessdef",
    "∀ r : Positive, ∀ v1 : Val, ∀ v2 : Val, ∀ rs1 : \{rs}, ∀ rs2 : \{rs}, val_lessdef(v1, v2) → regs_lessdef(rs1, rs2) → regs_lessdef(pmap_set(r, v1, rs1), pmap_set(r, v2, rs2))",
    seq([
      rw([thm("regs_lessdef"), thm("pmap_gsspec")]), @tactics.repeat_tac(@tactics.strip_tac),
      @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
    ]),
  )
  lemma(
    "set_res_lessdef",
    "∀ res : Builtin_res[Positive], ∀ v1 : Val, ∀ v2 : Val, ∀ rs1 : \{rs}, ∀ rs2 : \{rs}, val_lessdef(v1, v2) → regs_lessdef(rs1, rs2) → regs_lessdef(regmap_setres(res, v1, rs1), regmap_setres(res, v2, rs2))",
    seq([
      @tactics.gen_tac, @tactics.struct_cases_tac(@bool.ispec(@common.tm("(res : Builtin_res[Positive])"), @ind_types.cases("builtin_res"))),
      rw([thm("regmap_setres")]), @meson.asm_meson_tac(@list.List([thm("set_reg_lessdef")])),
    ]),
  )
}
