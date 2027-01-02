///|
let nil = "(NIL : \{bs})"
///|
fn header_rules() -> Unit raise {
  def("enc_size","enc_size(n) == (n == 0 || n == 2 || n == 6 || n == 10)")
  def("enc_head",
    "enc_head(n,id) == (if n == 10 { store_ghead } else if n == 0 { NIL } else if n == 2 { store_zhead(NONE) } else { CONS(word(120),CONS(word(32),store_be32(id))) })")
  let _ = lemma("enc_size_bound","∀ n : Num, enc_size(n) → n <= 10",
    seq([rw([thm("enc_size")]),@int.arith_tac]))
  let rule = @kernel.inst_rule(@list.List([
    (tm(i32("x1")),tm("(x : Value)")),(tm(i32("y1")),tm("(y : Value)")),
  ]),@bool.spec_all(thm("zselect")))
  let pick = lemma("enc_pick",
    "∀ x : Word[32], ∀ y : Word[32], ∀ c : Word[32], (if c == word(0) { \{i32("y")} } else { \{i32("x")} }) == \{i32("if c == word(0) { y } else { x }")}",
    seq([gen(),@class.bool_cases_tac(tm("(c : Word[32]) == word(0)")),rw([])]))
  @logic.record("enc_select",@bool.gen_all(@simp.rewrite_rule(ths([pick]))(rule)))
}
