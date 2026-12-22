// Bridges for the unsigned arithmetic produced by the release compiler.

///|
fn gen() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.gen_tac)
}

///|
fn strip() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.strip_tac)
}

///|
fn calc() -> @tactics.Tactic {
  @tactics.conv_tac(@calc_num.num_reduce_conv)
}

///|
fn asimp(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_simp_tac(ths(ts))
}

///|
fn both(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths(ts))), rw(ts)])
}

///|
fn exs(xs : Array[String]) -> @tactics.Tactic raise {
  seq(xs.map(x => @tactics.exists_tac(tm(x))))
}
///|
/// `t` proved by `proof`, as an assumption.
fn have_tm(t : @kernel.Term, proof : @tactics.Tactic) -> @tactics.Tactic {
  @tactics.thenl(
    @tactics.subgoal_then(t, th => @tactics.assume_tac(th)),
    @list.List([proof, @tactics.all_tac]),
  )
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
fn val_words_tac() -> @tactics.Tactic {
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
          seq([@tactics.match_mp_tac(@logic.thm("val_word_small")), @int.asm_arith_tac]),
        ),
      )
    })
    let is_val_word = (t : @kernel.Term) => {
      @basics.is_eq(t) &&
      (Some(@equal.lhs(t)) catch { _ => None }) is Some(l) &&
      found.iter().any(vw => @basics.aconv(vw, l))
    }
    seq(haves + [@logic.use_eqs(is_val_word)])(g)
  }
}
///|
fn take_star() -> @tactics.Tactic {
  @tactics.first_x_assum(t => {
    if @logic.head_name(@kernel.concl(t)) == "star" {
      @tactics.mp_tac(t)
    } else {
      @tactics.no_tac
    }
  })
}
