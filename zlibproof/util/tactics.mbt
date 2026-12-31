// Shared pure proof tactics and term-string helpers.
// Contains only pure MoonBit helper functions — no HOL definitions, lemmas,
// constants, or theory extensions.

///|
pub let bs : String = "List[Word[8]]"

///|
pub let ns : String = "List[Num]"

///|
pub let zero : String = "word(0)"

///|
pub let frame : String = "(fp : \{@logic.rty})(gs,ms)"

///|
pub fn rw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.rewrite_tac(@logic.ths(ts))
}

///|
pub fn arw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_rewrite_tac(@logic.ths(ts))
}

///|
pub fn pure_rw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.pure_rewrite_tac(@logic.ths(ts))
}

///|
pub fn simp(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.simp_tac(@logic.ths(ts))
}

///|
pub fn asimp(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_simp_tac(@logic.ths(ts))
}

///|
pub fn both(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @logic.seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(@logic.ths(ts))),
    rw(ts),
  ])
}

///|
pub fn gen() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.gen_tac)
}

///|
pub fn strip() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.strip_tac)
}

///|
pub fn calc() -> @tactics.Tactic {
  @tactics.conv_tac(@calc_num.num_reduce_conv)
}

///|
pub fn exs(xs : Array[String]) -> @tactics.Tactic raise {
  @logic.seq(xs.map(x => @tactics.exists_tac(@logic.tm(x))))
}

///|
pub fn at(name : String, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(@logic.tm)), @logic.thm(name))
}

///|
pub fn specialize(th : @kernel.Thm, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(@logic.tm)), th)
}

///|
/// `t` proved by `proof`, as an assumption.
pub fn have_tm(t : @kernel.Term, proof : @tactics.Tactic) -> @tactics.Tactic {
  @tactics.thenl(
    @tactics.subgoal_then(t, th => @tactics.assume_tac(th)),
    @list.List([proof, @tactics.all_tac]),
  )
}

///|
pub fn take_star() -> @tactics.Tactic {
  @tactics.first_x_assum(t => {
    if @logic.head_name(@kernel.concl(t)) == "star" {
      @tactics.mp_tac(t)
    } else {
      @tactics.no_tac
    }
  })
}

///|
/// The terms val(word(m)) in t, outside binders.
fn val_words(t : @kernel.Term, acc : Array[@kernel.Term]) -> Unit {
  match t {
    Comb(Const("val", _), Comb(Const("word", _), _)) =>
      if !acc.iter().any(a => @basics.aconv(a, t)) {
        acc.push(t)
      }
    Comb(f, x) => {
      val_words(f, acc)
      val_words(x, acc)
    }
    _ => ()
  }
}

///|
/// Each val(word(m)) of the goal and the assumptions is m, m below 2^32 by
/// arithmetic from the assumptions: rewrites them so.
pub fn val_words_tac() -> @tactics.Tactic {
  g => {
    let found = []
    for a in g.0 {
      val_words(@kernel.concl(a.1), found)
    }
    val_words(g.1, found)
    let haves = found.map(vw => {
      let m = @kernel.rand(@kernel.rand(vw))
      @tactics.try_tac(
        have_tm(
          @basics.mk_eq(vw, m),
          @logic.seq([
            @tactics.match_mp_tac(@logic.thm("val_word_small")),
            @int.asm_arith_tac,
          ]),
        ),
      )
    })
    let is_val_word = (t : @kernel.Term) => {
      @basics.is_eq(t) &&
      (Some(@equal.lhs(t)) catch { _ => None }) is Some(l) &&
      found.iter().any(vw => @basics.aconv(vw, l))
    }
    @logic.seq(haves + [@logic.use_eqs(is_val_word)])(g)
  }
}

///|
pub fn beta() -> @equal.Conv {
  @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
}

///|
pub fn split_loop(
  code : @kernel.Term,
) -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  let ops = @basics.dest_list(code).to_array()
  for i, op in ops {
    if @logic.head_name(op) == "Loop" {
      return (ops[:i].to_owned(), @kernel.rand(op), ops[i + 1:].to_owned())
    }
  }
  raise Failure("expected a loop")
}

///|
pub fn zeros_tac() -> @tactics.Tactic raise {
  let zeros = @logic.ths([
    @wasm.thm("n_zeros"),
    @lists.thm("MAP"),
    @wasm.thm("bitzero"),
    @wasm.thm("bitzero_num"),
    @wasm.thm("bitzero_vec"),
    @wasm.thm("zero_v128"),
    @wasm.thm("those"),
    @wasm.thm("map_option"),
  ])
  @logic.seq([
    @simp.rewrite_tac(zeros),
    @tactics.repeat_tac(
      @logic.seq([
        @tactics.conv_tac(
          @equal.changed_conv(
            @equal.top_depth_conv(x => @ind_types.match_conv(x)),
          ),
        ),
        @simp.rewrite_tac(zeros),
      ]),
    ),
  ])
}

///|
pub fn arity_tac() -> @tactics.Tactic raise {
  @logic.seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(@logic.ths([])),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.asm_rewrite_tac(@logic.ths([@lists.thm("LENGTH")])),
  ])
}

///|
pub fn star_rules() -> Array[@kernel.Thm] {
  [
    @logic.thm("star_assoc"),
    @logic.thm("star_comm"),
    @logic.thm("star_left_comm"),
  ]
}

///|
pub fn i32(x : String) -> String {
  "V_num(ConstInt32((\{x} : \{@logic.w32})))"
}

///|
pub fn v128(v : String) -> String {
  "V_vec(ConstVec128((\{v} : V128)))"
}

///|
pub fn hol_list(items : Array[String]) -> String {
  if items.is_empty() {
    "NIL"
  } else {
    "[" + items.join(", ") + "]"
  }
}

///|
pub fn values(xs : Array[String]) -> String {
  hol_list(xs.map(i32))
}

///|
pub fn as_word(s : String) -> String {
  "(\{s} : \{@logic.w32})"
}

///|
pub fn stars(parts : Array[String], frame : String) -> String {
  parts.rev_fold(init=frame, (q, p) => "star(\{p},\{q})")
}

///|
pub fn cell(p : String, off : Int32, x : String) -> String {
  let addr = "val(\{as_word(p)})" + (if off == 0 { "" } else { " + \{off}" })
  "pts(\{addr},serialise_i32(\{as_word(x)}))"
}

///|
pub fn region(mem : String) -> String {
  "(gs : List[Value]) => (ms : Num) => \{mem}"
}

///|
pub fn region_parts(parts : Array[String]) -> String {
  region(stars(parts, frame))
}

///|
pub fn exists_q(witness : @quote.Quote) -> @tactics.Tactic {
  @quote.exists_tac(witness)
}

///|
pub fn exs_q(xs : Array[@quote.Quote]) -> @tactics.Tactic {
  @quote.exists_l_tac(xs)
}

///|
pub fn exs_term(xs : Array[@kernel.Term]) -> @tactics.Tactic {
  @logic.seq(xs.map(@tactics.exists_tac))
}

///|
/// For specializations built before a goal exists. Use @quote.mp_at for
/// variables introduced by the goal.
pub fn specialize_q(
  th : @kernel.Thm,
  args : Array[@quote.Quote],
  ctx~ : Array[@kernel.Term] = [],
) -> @kernel.Thm raise {
  @quote.inst_thm(th, args, ctx~)
}

///|
pub fn at_q(
  name : String,
  args : Array[@quote.Quote],
  ctx~ : Array[@kernel.Term] = [],
) -> @kernel.Thm raise {
  specialize_q(@logic.thm(name), args, ctx~)
}

///|
pub fn at_term(name : String, args : Array[@kernel.Term]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args), @logic.thm(name))
}
