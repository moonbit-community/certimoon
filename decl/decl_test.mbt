// A toy development in two registries: polymorphic list lemmas, and lemmas
// at Num that use them.

///|
fn tm(s : String) -> @kernel.Term raise {
  @term_syntax.parse_term(s)
}

///|
fn ths(xs : Array[@kernel.Thm]) -> @list.List[@kernel.Thm] {
  @list.List(xs)
}

///|
/// The message `f` raises, or "" if it returns.
fn error_of(f : () -> Unit raise) -> String {
  f() catch {
    e => return e.to_string()
  }
  ""
}

///|
let app_nil_stmt = "∀ l : List[A], APPEND(l, NIL) == l"

///|
let len_nil_stmt = "∀ l : List[A], LENGTH(l) == 0 → l == NIL"

///|
let one_stmt = "APPEND(CONS(1, NIL), NIL) == CONS(1, NIL)"

///|
let num_len_stmt = "∀ m : List[Num], LENGTH(m) == 0 → m == NIL"

///|
/// A build of registry "toy": two polymorphic lemmas. `ran` collects the
/// proofs that run.
fn toy_lists(ran : Array[String]) -> Unit raise {
  ignore(
    @decl.lemma("toy", "app_nil", tm(app_nil_stmt), () => {
      ran.push("app_nil")
      @decl.prove(tm(app_nil_stmt), @tactics.accept_tac(@lists.thm("APPEND_NIL")))
    }),
  )
  ignore(
    @decl.lemma("toy", "len_nil", tm(len_nil_stmt), () => {
      ran.push("len_nil")
      @decl.prove(
        tm(len_nil_stmt),
        @decl.meson_tac(ths([@lists.thm("LENGTH_EQ_NIL")])),
      )
    }),
  )
}

///|
/// A build of registry "use": lemmas at Num, each through one wrapper.
fn toy_uses(ran : Array[String]) -> Unit raise {
  let prem = (name : String) => match @decl.lookup("toy", name) {
    Some(th) => th
    None => abort("toy: no " + name)
  }
  let at_num = [
    ("by_rewrite", one_stmt, () => @decl.rewrite_tac(ths([prem("app_nil")]))),
    (
      "by_asm_rewrite",
      one_stmt,
      () => @decl.asm_rewrite_tac(ths([prem("app_nil")])),
    ),
    ("by_simp", one_stmt, () => @decl.asm_simp_tac(ths([prem("app_nil")]))),
    ("by_meson", one_stmt, () => @decl.meson_tac(ths([prem("app_nil")]))),
    (
      "by_conv",
      one_stmt,
      () => @tactics.accept_tac(
        @decl.rewrite_conv(ths([prem("app_nil")]))(@equal.lhs(tm(one_stmt))),
      ),
    ),
    (
      "by_match_mp_tac",
      num_len_stmt,
      () => @tactics.then_tac(
        @tactics.repeat_tac(@tactics.strip_tac),
        @tactics.then_tac(
          @decl.match_mp_tac(prem("len_nil")),
          @tactics.first_assum(th => @tactics.accept_tac(th)),
        ),
      ),
    ),
    (
      "by_match_mp",
      num_len_stmt,
      () => @tactics.then_tac(
        @tactics.gen_tac,
        @tactics.disch_then(th => @tactics.accept_tac(
          @decl.match_mp(prem("len_nil"))(th),
        )),
      ),
    ),
    ("by_accept", num_len_stmt, () => @decl.match_accept_tac(prem("len_nil"))),
  ]
  for x in at_num {
    let (name, stmt, tac) = x
    ignore(
      @decl.lemma("use", name, tm(stmt), () => {
        ran.push(name)
        @decl.prove(tm(stmt), tac())
      }),
    )
  }
}

///|
test "normal mode runs every proof and returns closed theorems" {
  let ran = []
  // outside a session lookup knows nothing: use theorems the builds return
  toy_lists(ran)
  assert_eq(ran, ["app_nil", "len_nil"])
  assert_true(!@decl.active())
  assert_eq(@decl.lookup("toy", "app_nil"), None)
}

///|
test "a session assumes lemmas and checks one proof" {
  let ran = []
  let axioms = @kernel.axioms().length()
  let plan = @decl.prepare([() => toy_lists(ran), () => toy_uses(ran)])
  assert_eq(ran.length(), 0)
  assert_eq(plan.names(), [
    "app_nil", "len_nil", "by_rewrite", "by_asm_rewrite", "by_simp", "by_meson",
    "by_conv", "by_match_mp_tac", "by_match_mp", "by_accept",
  ])
  for name in plan.names()[2:] {
    let check = plan.check(name) catch {
      e => fail(name + ": " + e.to_string())
    }
    assert_eq(check.name(), name)
    assert_true(@kernel.hyp(check.theorem()).is_empty())
    assert_true(
      check.premises() == ["app_nil"] || check.premises() == ["len_nil"],
    )
  }
  assert_eq(ran, [
    "by_rewrite", "by_asm_rewrite", "by_simp", "by_meson", "by_conv", "by_match_mp_tac",
    "by_match_mp", "by_accept",
  ])
  // the result is an implication from the premise, at the type the proof
  // used it, to the statement
  let check = plan.check("use:by_rewrite")
  assert_true(
    @basics.aconv(
      @kernel.concl(check.theorem()),
      tm("(∀ l : List[Num], APPEND(l, NIL) == l) → " + one_stmt),
    ),
  )
  assert_eq(@kernel.axioms().length(), axioms)
  @testkit.check_axioms()
  assert_true(@decl.started())
  assert_true(!@decl.active())
}

///|
test "hol_light's own tactics refuse an assumed polymorphic premise" {
  let plan = @decl.prepare([
    () => toy_lists([]),
    () => ignore(
      @decl.lemma("raw", "raw", tm(num_len_stmt), () => {
        let prem = @decl.lookup("toy", "len_nil").unwrap()
        @decl.prove(
          tm(num_len_stmt),
          @tactics.then_tac(
            @tactics.repeat_tac(@tactics.strip_tac),
            @tactics.match_mp_tac(prem),
          ),
        )
      }),
    ),
  ])
  let msg = error_of(() => ignore(plan.check("raw")))
  // match_mp_tac reports PART_MATCH's "instantiated hyps" as no match
  assert_true(msg.contains("MATCH_MP_TAC: No match"))
}

///|
test "collecting stops at until; unknown names are refused" {
  let plan = @decl.prepare([() => toy_lists([]), () => toy_uses([])], until=Some(
    "len_nil",
  ))
  assert_eq(plan.names(), ["app_nil", "len_nil"])
  let unknown = error_of(() => ignore(
    @decl.prepare([() => toy_lists([])], until=Some("nope")),
  ))
  assert_true(unknown.contains("unknown lemma nope"))
}

///|
test "forward and self references are refused" {
  let plan = @decl.prepare([
    () => ignore(
      @decl.lemma("fw", "early", tm("T"), () => {
        let later = @decl.lookup("fw", "late").unwrap()
        @decl.prove(tm("T"), @tactics.accept_tac(later))
      }),
    ),
    () => ignore(
      @decl.lemma("fw", "late", tm("T"), () => {
        let me = @decl.lookup("fw", "late").unwrap()
        @decl.prove(tm("T"), @tactics.accept_tac(me))
      }),
    ),
  ])
  for name in ["early", "late"] {
    let msg = error_of(() => ignore(plan.check(name)))
    assert_true(msg.contains("self or forward reference"))
  }
}

///|
test "a wrong conclusion and a foreign hypothesis are refused" {
  let plan = @decl.prepare([
    () => ignore(
      @decl.lemma("bad", "wrong", tm("T"), () => @bool.eqt_intro(@bool.thm("TRUTH"))),
    ),
    () => ignore(
      @decl.lemma("bad", "foreign", tm("(p : Bool) → p"), () => {
        // a hypothesis that is no earlier lemma's statement
        let p = tm("(p : Bool)")
        @bool.add_assum(tm("(q : Bool)"), @bool.disch(p, @kernel.assume_rule(p)))
      }),
    ),
  ])
  let wrong = error_of(() => ignore(plan.check("wrong")))
  assert_true(wrong.contains("proves another statement"))
  let foreign = error_of(() => ignore(plan.check("foreign")))
  assert_true(foreign.contains("is not an earlier lemma"))
}

///|
test "two registries may share a name; bare names must be unique" {
  let plan = @decl.prepare([
    () => ignore(
      @decl.lemma("a", "same", tm("T"), () => @decl.prove(
        tm("T"),
        @tactics.accept_tac(@bool.thm("TRUTH")),
      )),
    ),
    () => ignore(
      @decl.lemma("b", "same", tm("T"), () => @decl.prove(
        tm("T"),
        @tactics.accept_tac(@bool.thm("TRUTH")),
      )),
    ),
  ])
  assert_eq(plan.names(), ["a:same", "b:same"])
  assert_eq(plan.check("b:same").premises(), [])
  let msg = error_of(() => ignore(plan.check("same")))
  assert_true(msg.contains("ambiguous name same"))
}

///|
test "outside a session the wrappers are hol_light's functions" {
  let app = @lists.thm("APPEND_NIL")
  let goal = tm(one_stmt)
  let same = (a : @tactics.Tactic, b : @tactics.Tactic) => {
    let x = @tactics.prove(goal, a)
    let y = @tactics.prove(goal, b)
    assert_true(@kernel.concl(x) == @kernel.concl(y))
  }
  same(@decl.rewrite_tac(ths([app])), @simp.rewrite_tac(ths([app])))
  same(@decl.asm_rewrite_tac(ths([app])), @simp.asm_rewrite_tac(ths([app])))
  same(@decl.asm_simp_tac(ths([app])), @simp.asm_simp_tac(ths([app])))
  let th = @decl.prove(goal, @decl.rewrite_tac(ths([app])))
  assert_true(@kernel.hyp(th).is_empty())
  // and prove still refuses hypotheses
  let msg = error_of(() => ignore(
    @decl.prove(
      tm("(p : Bool)"),
      @tactics.accept_tac(@kernel.assume_rule(tm("(p : Bool)"))),
    ),
  ))
  assert_true(msg.contains("additional assumptions"))
}

///|
test "a premise may be a term instance of an earlier statement" {
  let plan = @decl.prepare([
    () => {
      let previous = @decl.lemma("inst", "previous", tm("(x : A) == x"), () => {
        abort("unused")
      })
      ignore(
        @decl.lemma("inst", "target", tm("(y : Bool) == y"), () => {
          let inst = @drule.term_match(
            @list.List([]),
            @kernel.concl(previous),
            tm("(y : Bool) == y"),
          )
          @drule.instantiate_all(inst, previous)
        }),
      )
    },
  ])
  let check = plan.check("inst:target")
  assert_eq(check.premises(), ["previous"])
  assert_true(@kernel.hyp(check.theorem()).is_empty())
}

///|
test "a failed collection ends the session; declaring twice fails" {
  let msg = error_of(() => ignore(
    @decl.prepare([
      () => {
        ignore(@decl.lemma("dup", "twice", tm("T"), () => @bool.thm("TRUTH")))
        ignore(@decl.lemma("dup", "twice", tm("T"), () => @bool.thm("TRUTH")))
      },
    ]),
  ))
  assert_true(msg.contains("declared twice: dup:twice"))
  assert_true(!@decl.active())
  let plan = @decl.prepare([
    () => ignore(@decl.lemma("dup2", "once", tm("T"), () => @bool.thm("TRUTH"))),
  ])
  assert_eq(plan.check("dup2:once").premises(), [])
}

///|
test "collecting stops before the code after the selected lemma" {
  let visited = []
  let plan = @decl.prepare(
    [
      () => {
        visited.push("first")
        ignore(@decl.lemma("stop", "first", tm("T"), () => @bool.thm("TRUTH")))
        visited.push("selected")
        ignore(@decl.lemma("stop", "selected", tm("T"), () => @bool.thm("TRUTH")))
        visited.push("later")
      },
      () => visited.push("next build"),
    ],
    until=Some("stop:selected"),
  )
  assert_eq(visited, ["first", "selected"])
  assert_eq(plan.names(), ["first", "selected"])
}


///|
test "MESON takes an assumed polymorphic premise at the goal's own type" {
  let stmt = "∀ l : List[A], l == APPEND(l, NIL)"
  let plan = @decl.prepare([
    () => toy_lists([]),
    () => ignore(
      @decl.lemma("same_type", "sym", tm(stmt), () => {
        let prem = @decl.lookup("toy", "app_nil").unwrap()
        @decl.prove(tm(stmt), @decl.meson_tac(ths([prem])))
      }),
    ),
  ])
  assert_eq(plan.check("sym").premises(), ["app_nil"])
}

///|
test "a statement with free variables is assumed closed" {
  // ⊢ x = x, stated with x free; the target abstracts over x
  let lam = "((x : Num) => x) == ((x : Num) => x)"
  let plan = @decl.prepare([
    () => {
      let free = @decl.lemma("open", "refl_x", tm("(x : Num) == x"), () => {
        @decl.prove(tm("(x : Num) == x"), @tactics.refl_tac)
      })
      ignore(
        @decl.lemma("open", "abs", tm(lam), () => {
          @decl.prove(
            tm(lam),
            @tactics.accept_tac(@kernel.abs_rule(tm("(x : Num)"), free)),
          )
        }),
      )
    },
  ])
  let check = plan.check("abs")
  assert_eq(check.premises(), ["refl_x"])
  assert_true(@kernel.hyp(check.theorem()).is_empty())
}

///|
test "a type instance of an assumed statement still gets its types fixed" {
  // a curried premise in two type variables, used by two matches in a row:
  // after the first, its hypothesis is an instance of the statement
  let both = "∀ l : List[A], ∀ m : List[B], LENGTH(l) == 0 → LENGTH(m) == 0 → LENGTH(l) + LENGTH(m) == 0"
  let at_num = "LENGTH((NIL : List[Num])) + LENGTH((NIL : List[Bool])) == 0"
  let plan = @decl.prepare([
    () => {
      let prem = @decl.lemma("twice", "both", tm(both), () => abort("unused"))
      ignore(
        @decl.lemma("twice", "use", tm(at_num), () => {
          let len = @lists.thm("LENGTH")
          let zero_num = @decl.rewrite_conv(ths([len]))(tm("LENGTH((NIL : List[Num]))"))
          let zero_bool = @decl.rewrite_conv(ths([len]))(tm("LENGTH((NIL : List[Bool]))"))
          let th = @decl.match_mp(@decl.match_mp(prem)(zero_num))(zero_bool)
          @decl.prove(tm(at_num), @tactics.accept_tac(th))
        }),
      )
    },
  ])
  assert_eq(plan.check("use").premises(), ["both"])
}

///|
test "a polymorphic goal gets instances over its own type variables" {
  // len_nil (over List[A]) is needed at A := List[F], which keeps F
  let stmt = "∀ m : List[List[F]], LENGTH(m) == 0 → m == NIL"
  let plan = @decl.prepare([
    () => toy_lists([]),
    () => {
      ignore(
        @decl.lemma("poly_goal", "by_meson", tm(stmt), () => {
          let prem = @decl.lookup("toy", "len_nil").unwrap()
          @decl.prove(tm(stmt), @decl.meson_tac(ths([prem])))
        }),
      )
      ignore(
        @decl.lemma("poly_goal", "by_simp", tm(stmt), () => {
          let prem = @decl.lookup("toy", "len_nil").unwrap()
          @decl.prove(tm(stmt), @decl.asm_simp_tac(ths([prem])))
        }),
      )
    },
  ])
  assert_eq(plan.check("poly_goal:by_meson").premises(), ["len_nil"])
  assert_eq(plan.check("poly_goal:by_simp").premises(), ["len_nil"])
}
