// Derived select and bulk-copy separation-logic rules with arbitrary frames.

///|
fn sd_select_rule() -> Unit raise {
  let push = lemma(
    "sd_push",
    "∀ v : List[Value], ∀ l : List[Value], ∀ R : \{rty}, ∀ ys : List[Value], " +
    "∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, " +
    "(∃ xs : List[Value], vs == APPEND(xs,ys) && st(v,l,R,xs,lc,gs,ms,h)) == st(APPEND(v,ys),l,R,vs,lc,gs,ms,h)",
    seq([rw([thm("st")]), @meson.meson_tac(ths([]))]),
  )
  let val_ = (x : String) => "V_num(ConstInt32(\{word(x)}))"
  let select = at("sl_select", [
    "st((v : List[Value]),(l : List[Value]),(R : \{rty}))",
    "(NONE : Option[Valtype])",
    val_("x"),
    val_("y"),
    word("c"),
  ])
  let pick = lemma(
    "sd_pick",
    "∀ x : Word[32], ∀ y : Word[32], ∀ c : Word[32], " +
    "(if c == word(0) { \{val_("y")} } else { \{val_("x")} }) == \{val_("if c == word(0) { y } else { x }")}",
    seq([gen, @class.bool_cases_tac(tm("(c : Word[32]) == word(0)")), rw([])]),
  )
  @logic.record(
    "sd_select",
    @bool.gen_all(@simp.rewrite_rule(ths([push, pick]))(select)),
  )
  let assoc = @class.taut(tm("((a && b) && c) == (a && b && c)"))
  @logic.record(
    "sd_copy_range",
    @simp.pure_rewrite_rule(ths([assoc]))(thm("st_memory_copy")),
  )
}
