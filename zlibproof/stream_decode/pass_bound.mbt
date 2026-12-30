// A loop bound must work for every set of locals at re-entry. Helper
// costs can still mention words read in this pass. Bound each such
// leaf and combine the bounds without expanding the path conditions.

///|
let sd_pass_fuel = "79228162514264337593543950336"

///|
fn sd_pass_bound_rules() -> Unit raise {
  let _ = lemma(
    "sd_word_cost",
    "∀ x : Word[32], val(x) <= 4294967295",
    seq([
      gen,
      @tactics.mp_tac(@bool.ispec(tm(word("x")), @words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_choice_cost",
    "∀ c : Bool, ∀ x : Num, ∀ y : Num, ∀ a : Num, ∀ b : Num, x <= a && y <= b → (if c { x } else { y }) <= a+b",
    seq([gen, @class.cond_cases_tac, @int.arith_tac]),
  )
  let _ = lemma(
    "sd_term_increase",
    mod_vars +
    "∀ p : \{@logic.sassn}, ∀ es : List[B_e], ∀ b : Num, ∀ k : Num, " +
    "sl_term(fs,tabs,inst,p,es,b) && b <= k → sl_term(fs,tabs,inst,p,es,k)",
    seq([
      rw([thm("sl_term")]),
      strip,
      @tactics.match_mp_tac(thm("bounded_mono")),
      @tactics.exists_tac(tm("(b : Num)")),
      arw([]),
      @tactics.first_assum(th => @tactics.match_mp_tac(th)),
      @tactics.exists_tac(tm("(fr : \{@logic.hprop})")),
      arw([]),
    ]),
  )
}

///|
fn sd_cost_upper(t : @kernel.Term) -> @kernel.Thm raise {
  if @nums.is_numeral(t) {
    return @bool.spec(t, @arith.thm("LE_REFL"))
  }
  let args = parts(t)
  let rule = match @logic.head_name(t) {
    "val" => return @bool.ispec(args[0], thm("sd_word_cost"))
    "+" => @arith.thm("LE_ADD2")
    "*" => @arith.thm("LE_MULT2")
    "COND" => @bool.spec(args[0], thm("sd_choice_cost"))
    _ => raise Failure("unexpected cost in decoder pass: " + @logic.show(t))
  }
  let x = sd_cost_upper(args[args.length() - 2])
  let y = sd_cost_upper(args[args.length() - 1])
  let result = @drule.match_mp(rule)(@bool.conj(x, y))
  @equal.conv_rule(@equal.rand_conv(@calc_num.num_reduce_conv), result)
}

///|
fn Piece::uniform(self : Piece) -> Piece raise {
  let args = parts(@kernel.concl(self.term))
  let upper = sd_cost_upper(args[5])
  let limit = tm(sd_pass_fuel)
  let b = @kernel.rand(@kernel.concl(upper))
  let lt = @tactics.prove(
    @basics.list_mk_icomb("<=", @list.List([b, limit])),
    seq([@tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
  )
  let bound = @drule.match_mp(@arith.thm("LE_TRANS"))(@bool.conj(upper, lt))
  let rule = @bool.ispecl(@list.List(args + [limit]), thm("sd_term_increase"))
  { safe: self.safe, term: @bool.mp(rule, @bool.conj(self.term, bound)), }
}
