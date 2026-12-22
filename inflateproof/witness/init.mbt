// Shared test-only proof support for the two concrete Wasm closures.

///|
using @logic { seq, ths, tm, thm, have }

///|
let bs = "List[Word[8]]"

///|
let mem_type = "(Limit_t,List[Word[8]])"

///|
fn arw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_rewrite_tac(ths(ts))
}

///|
fn rw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.rewrite_tac(ths(ts))
}

///|
fn hol_list(items : Array[String]) -> String {
  if items.is_empty() {
    "NIL"
  } else {
    "[" + items.join(", ") + "]"
  }
}

///|
fn specialize(th : @kernel.Thm, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), th)
}

///|
fn star_rules() -> Array[@kernel.Thm] {
  [thm("star_assoc"), thm("star_comm"), thm("star_left_comm")]
}

///|
fn as_word(s : String) -> String {
  "(\{s} : Word[32])"
}

///|
fn strip() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.strip_tac)
}

///|
fn exs(xs : Array[String]) -> @tactics.Tactic raise {
  seq(xs.map(x => @tactics.exists_tac(tm(x))))
}
