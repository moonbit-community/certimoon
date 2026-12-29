// Symbolic execution: a tactic that proves sl_triple goals on exact states
// by running the code.
//
// `sym_tac` works on goals sl_triple_l(st(v, l, R), code, q, ls). It takes
// the first instruction and:
//
// - for straight-line instructions, instantiates the st_ rule whose
//   precondition matches the state (st_const, st_binop, ..., st_arr_load),
//   computes the result (app_binop and the others, written out by `norm`),
//   and continues from the rule's postcondition (sl_step_l);
// - for br_if, continues with c = 0, and leaves br's goal with c ≠ 0
//   (sl_br_if_st);
// - for if, block and loop, goes into the branches and bodies (sl_if_st,
//   sl_block_st, sl_loop_st), taking the loop's invariant from the caller,
//   and, if more code follows, the state after it (sl_cons_l);
// - for br and the end of the code, leaves an entailment (sl_br_st,
//   sl_nil_st).
//
// A precondition that is not an exact state (a loop invariant) is first
// written as ∃ xs. facts && st(v, l, R): the xs become variables and the
// facts assumptions (sl_ex_l, sl_pure_l). What is left are the
// verification conditions: entailments ∀ gs ms h. R(gs, ms, h) → ...,
// written out and simplified (`vc_tac`), and side conditions of rules
// (an array element's address). `sym_prove` proves a triple with them.

///|
pub let sa_false : String = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => false"

///|
/// The name of a rule for g triples (specs.mbt): sl_x_l is sl_x_g, and
/// any other sl_x is sl_x_g.
fn g_name(name : String) -> String {
  if name.has_suffix("_l") {
    name.unsafe_substring(start=0, end=name.length() - 2) + "_g"
  } else {
    name + "_g"
  }
}

///|
fn prove_sym_rules() -> Unit raise {
  prove_sym_derived(false)
  let _ = lemma(
    "wasm_bool_zero",
    "∀ b : Bool, (wasm_bool(b) == word(0)) == !b",
    seq([
      @tactics.gen_tac,
      @class.bool_cases_tac(tm("(b : Bool)")),
      @simp.rewrite_tac(
        ths([
          @wasm.thm("wasm_bool"),
          @equal.gsym(@words.thm("VAL_EQ")),
          @words.thm("VAL_WORD_1"),
          @words.thm("VAL_WORD_0"),
          arith("!(1 == 0)"),
        ]),
      ),
    ]),
  )
}

///|
/// The rules sym_tac uses, from the triple's basic rules: for sl_triple_l
/// (g = false), or for g triples (specs.mbt), where each also takes G, fs,
/// tabs, inst and rp first, and is named by g_name.
fn prove_sym_derived(g : Bool) -> Unit raise {
  let sa = sassn
  let st = thm("st")
  // the triple, the quantifiers for G, fs, tabs, inst and rp, and the names
  let tr = (p : String, bs : String, q : String, ls : String) => {
    if g {
      triple_g(p, bs, q, ls)
    } else {
      "sl_triple_l(\{p}, \{bs}, \{q}, \{ls})"
    }
  }
  let env = if g { env_vars() } else { "" }
  let name = (n : String) => if g { g_name(n) } else { n }
  let rule = (n : String) => thm(name(n))
  let env_terms = if g {
    [
      "(G : \{specs_ty})",
      "(fs : List[Cl])",
      "(tabs : List[(Tab_t, List[V_ref])])",
      "(inst : Inst)",
      "(rp : \{sa})",
    ].map(tm)
  } else {
    []
  }
  let spec_rule = (n : String, args : Array[String]) => {
    @bool.ispecl(@list.List(env_terms + args.map(tm)), rule(n))
  }
  // reasoning about pre- and postconditions that are lambdas
  let simple = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(ths([st])),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(),
    @simp.asm_rewrite_tac(ths([])),
    @tactics.try_tac(@meson.asm_meson_tac(ths([]))),
  ])
  let conseq = (p : String, q : String, ls : String, triple : @tactics.Tactic) => {
    seq([
      @tactics.match_mp_tac(rule("sl_conseq_l")),
      @tactics.exists_tac(tm(p)),
      @tactics.exists_tac(tm(q)),
      @tactics.exists_tac(tm(ls)),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([solve(triple), solve(simple)])),
    ])
  }
  let _ = lemma(
    name("sl_pre_l"),
    "\{env}∀ p : \{sa}, ∀ p2 : \{sa}, ∀ bs : List[B_e], ∀ q : \{sa}, ∀ ls : List[\{sa}], (∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, p2(vs, lc, gs, ms, h) → p(vs, lc, gs, ms, h)) && \{tr("p", "bs", "q", "ls")} → \{tr("p2", "bs", "q", "ls")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      conseq(
        "(p : \{sa})",
        "(q : \{sa})",
        "(ls : List[\{sa}])",
        @meson.asm_meson_tac(ths([])),
      ),
    ]),
  )
  // [i] then rest
  let cons_append = (i : String, rest : String) => {
    @equal.gsym(
      @simp.rewrite_conv(ths([@lists.thm("APPEND")]))(tm("APPEND([\{i}], \{rest})")),
    )
  }
  if !g {
    let _ = lemma(
      "sl_step_l",
      "∀ p : \{sa}, ∀ i : B_e, ∀ q : \{sa}, ∀ rest : List[B_e], ∀ r : \{sa}, ∀ ls : List[\{sa}], sl_triple(p, [i], q) → sl_triple_l(q, rest, r, ls) → sl_triple_l(p, CONS(i, rest), r, ls)",
      seq([
        @tactics.repeat_tac(@tactics.strip_tac),
        @tactics.subst1_tac(cons_append("(i : B_e)", "(rest : List[B_e])")),
        @tactics.match_mp_tac(thm("sl_seq_l")),
        @tactics.exists_tac(tm("(q : \{sa})")),
        @meson.asm_meson_tac(ths([thm("sl_triple_l_of")])),
      ]),
    )
  }
  let _ = lemma(
    name("sl_cons_l"),
    "\{env}∀ q : \{sa}, ∀ p : \{sa}, ∀ i : B_e, ∀ rest : List[B_e], ∀ r : \{sa}, ∀ ls : List[\{sa}], \{tr("p", "[i]", "q", "ls")} && \{tr("q", "rest", "r", "ls")} → \{tr("p", "CONS(i, rest)", "r", "ls")}",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.subst1_tac(cons_append("(i : B_e)", "(rest : List[B_e])")),
      @tactics.match_mp_tac(rule("sl_seq_l")),
      @tactics.exists_tac(tm("(q : \{sa})")),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
  let state = "st((v : List[Value]), (l : List[Value]), (R : \{rty}))"
  let vars = "\{env}∀ v : List[Value], ∀ l : List[Value], ∀ R : \{rty}"
  let ls = "(ls : List[\{sa}])"
  let _ = lemma(
    name("sl_nil_st"),
    "\{vars}, ∀ r : \{sa}, ∀ ls : List[\{sa}], (∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, R(gs, ms, h) → r(v, l, gs, ms, h)) → \{tr(state, "NIL", "r", "ls")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      conseq(state, state, ls, @tactics.match_accept_tac(rule("sl_nil_l"))),
    ]),
  )
  let br_pre = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (∃ vs0 : List[Value], ∃ vb : List[Value], vs == APPEND(vs0, vb) && EL(i, ls, vb, lc, gs, ms, h))"
  let _ = lemma(
    name("sl_br_st"),
    "\{vars}, ∀ i : Num, ∀ r : \{sa}, ∀ ls : List[\{sa}], i < LENGTH(ls) && (∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, R(gs, ms, h) → (∃ vs0 : List[Value], ∃ vb : List[Value], v == APPEND(vs0, vb) && EL(i, ls, vb, l, gs, ms, h))) → \{tr(state, "[Br(i)]", "r", "ls")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      conseq(
        br_pre,
        sa_false,
        ls,
        seq([
          @tactics.match_mp_tac(rule("sl_br")),
          @tactics.first_assum(th => @tactics.accept_tac(th)),
        ]),
      ),
    ]),
  )
  // the precondition of sl_br_if and sl_if, for p = st(v, l, R)
  let x = "V_num(ConstInt32((c : \{w32})))"
  let pre_c = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (∃ vs0 : List[Value], vs == APPEND(vs0, [\{x}]) && \{state}(vs0, lc, gs, ms, h))"
  let top = "st(APPEND(v, [\{x}]), l, R)"
  let to_pre_c = (rest : @tactics.Tactic) => {
    seq([
      @tactics.match_mp_tac(rule("sl_pre_l")),
      @tactics.exists_tac(tm(pre_c)),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([solve(@simp.rewrite_tac(ths([thm("st_snoc_ex")]))), rest]),
      ),
    ])
  }
  let _ = lemma(
    name("sl_br_if_st"),
    "\{vars}, ∀ c : \{w32}, ∀ i : Num, ∀ rest : List[B_e], ∀ r : \{sa}, ∀ ls : List[\{sa}], (!(c == word(0)) → \{tr(state, "[Br(i)]", sa_false, "ls")}) && (c == word(0) → \{tr(state, "rest", "r", "ls")}) → \{tr(top, "CONS(Br_if(i), rest)", "r", "ls")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.subst1_tac(cons_append("Br_if((i : Num))", "(rest : List[B_e])")),
      @tactics.match_mp_tac(rule("sl_seq_l")),
      @tactics.exists_tac(
        tm(
          "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (c : \{w32}) == word(0) && \{state}(vs, lc, gs, ms, h)",
        ),
      ),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          to_pre_c(
            @tactics.thenl(
              seq([@tactics.match_mp_tac(rule("sl_br_if")), @tactics.conj_tac]),
              @list.List([
                // c ≠ 0: br, whose postcondition is false
                seq([
                  @tactics.disch_tac,
                  conseq(state, sa_false, ls, @meson.asm_meson_tac(ths([]))),
                ]),
                seq([
                  @tactics.disch_tac,
                  @tactics.repeat_tac(@tactics.strip_tac),
                  @simp.asm_rewrite_tac(ths([])),
                ]),
              ]),
            ),
          ),
          seq([
            @tactics.match_mp_tac(rule("sl_pure_l")),
            @simp.rewrite_tac(ths([@class.thm("ETA_AX")])),
            @tactics.first_assum(th => @tactics.accept_tac(th)),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    name("sl_if_st"),
    "\{vars}, ∀ c : \{w32}, ∀ tb : Tb, ∀ bs1 : List[B_e], ∀ bs2 : List[B_e], ∀ r : \{sa}, ∀ ls : List[\{sa}], (!(c == word(0)) → \{tr(state, "[Block(tb, bs1)]", "r", "ls")}) && (c == word(0) → \{tr(state, "[Block(tb, bs2)]", "r", "ls")}) → \{tr(top, "[If(tb, bs1, bs2)]", "r", "ls")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      to_pre_c(
        seq([
          @tactics.match_mp_tac(rule("sl_if")),
          @simp.rewrite_tac(ths([@class.thm("ETA_AX")])),
          @tactics.first_assum(th => @tactics.accept_tac(th)),
        ]),
      ),
    ]),
  )
  // the body's postcondition and label: what r says after vs
  let after = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (r : \{sa})(APPEND(v, vs), lc, gs, ms, h)"
  let ot = "(ot : Option[Valtype])"
  let lb = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => LENGTH(vs) == LENGTH(tbv_results(\{ot})) && (r : \{sa})(APPEND(v, vs), lc, gs, ms, h)"
  let block = @equal.beta_rule(
    spec_rule("sl_block", [
      ot, "(bs : List[B_e])", "st((NIL : List[Value]), l, R)", after, lb, ls, "(v : List[Value])",
    ]),
  )
  let (_, block_concl) = @basics.dest_imp(@kernel.concl(block))
  let (block_pre, _, block_post, _) = triple_l_terms(block_concl)
  let _ = lemma(
    name("sl_block_st"),
    "\{vars}, ∀ ot : Option[Valtype], ∀ bs : List[B_e], ∀ r : \{sa}, ∀ ls : List[\{sa}], \{tr("st(NIL, l, R)", "bs", after, "CONS(\{lb}, ls)")} → \{tr(state, "[Block(Tbv(ot), bs)]", "r", "ls")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      @tactics.match_mp_tac(rule("sl_conseq_l")),
      @tactics.exists_tac(block_pre),
      @tactics.exists_tac(block_post),
      @tactics.exists_tac(tm(ls)),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(block),
              @tactics.conj_tac,
              seq([
                @tactics.repeat_tac(@tactics.strip_tac),
                @simp.asm_rewrite_tac(ths([])),
              ]),
              @tactics.first_assum(th => @tactics.accept_tac(th)),
            ]),
          ),
          solve(simple),
        ]),
      ),
    ]),
  )
  let linv = "(linv : (List[Value], List[Value], Num, \{heap}) -> Bool)"
  let lbl = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == NIL && \{linv}(lc, gs, ms, h)"
  let looped = @equal.beta_rule(
    spec_rule("sl_loop", [
      ot, "(bs : List[B_e])", linv, after, ls, "(v : List[Value])",
    ]),
  )
  let (_, loop_concl) = @basics.dest_imp(@kernel.concl(looped))
  let (loop_pre, _, loop_post, _) = triple_l_terms(loop_concl)
  let _ = lemma(
    name("sl_loop_st"),
    "\{env}∀ linv : (List[Value], List[Value], Num, \{heap}) -> Bool, ∀ v : List[Value], ∀ l : List[Value], ∀ R : \{rty}, ∀ ot : Option[Valtype], ∀ bs : List[B_e], ∀ r : \{sa}, ∀ ls : List[\{sa}], (∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, R(gs, ms, h) → linv(l, gs, ms, h)) && \{tr(lbl, "bs", after, "CONS(\{lbl}, ls)")} → \{tr(state, "[Loop(Tbv(ot), bs)]", "r", "ls")}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(rule("sl_conseq_l")),
      @tactics.exists_tac(loop_pre),
      @tactics.exists_tac(loop_post),
      @tactics.exists_tac(tm(ls)),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(looped),
              @tactics.first_assum(th => @tactics.accept_tac(th)),
            ]),
          ),
          solve(simple),
        ]),
      ),
    ]),
  )
}

// ---------------------------------------------------------------------------
// The tactic.
// ---------------------------------------------------------------------------

///|
/// Position in the original instruction tree, independent of goal order.
/// Splitting a control from its continuation keeps the control at this
/// position. Splitting the precondition reuses it in every subgoal.
priv struct SymPos {
  parent : String
  index : Int32
}

///|
fn SymPos::key(self : SymPos) -> String {
  "\{self.parent}/\{self.index}"
}

///|
fn SymPos::advance(self : SymPos, n : Int32) -> SymPos {
  { ..self, index: self.index + n, }
}

///|
fn SymPos::child(self : SymPos, branch : String) -> SymPos {
  { parent: self.key() + "/" + branch, index: 0, }
}

///|
let sym_root : SymPos = { parent: "", index: 0, }

///|
priv struct Sym {
  loops : Map[String, @kernel.Term]
  afters : Map[String, @kernel.Term]
  rules : Array[String]
  chunks : Array[@kernel.Thm]
  rws : Array[@kernel.Thm]
  // for g triples: theorems ∀ xs. G(a, P, Q), the specs calls use
  specs : Array[@kernel.Thm]
  // for each call, in order, if given: a spec (its index in specs) and
  // the terms for its ∀s; the call then leaves P of the arguments to prove
  calls : Array[(Int32, Array[String])]
  next_call : Ref[Int32]
}

///|
/// Whether the goal is a g triple (specs.mbt).
fn is_g(goal : @kernel.Term) -> Bool {
  head_name(goal) == "sl_triple_g"
}

///|
/// The rule `name` for the goal's triple: as it is for sl_triple_l, and
/// g_name(name) with the goal's G, fs, tabs, inst and rp for a g triple.
fn rule_of(goal : @kernel.Term, name : String) -> @kernel.Thm raise {
  if is_g(goal) {
    let args = @basics.strip_comb(goal).1.to_array()
    @bool.ispecl(@list.List(args[0:5].to_owned()), thm(g_name(name)))
  } else {
    thm(name)
  }
}

let norm_conv_cache : Ref[@equal.Conv?] = Ref::{ val: None }

///|
/// Rewrites `norm_thms` (and `extra`) and numeral arithmetic to the end.
pub fn norm_conv(extra~ : Array[@kernel.Thm] = []) -> @equal.Conv raise {
  if extra.is_empty() {
    match norm_conv_cache.val {
      Some(c) => return c
      None => {
        let rw = @simp.rewrite_conv(ths(norm_thms()))
        let c = @equal.repeatc(
          @equal.changed_conv(@equal.thenc(rw, @calc_num.num_reduce_conv)),
        )
        norm_conv_cache.val = Some(c)
        return c
      }
    }
  }
  let rw = @simp.rewrite_conv(ths(norm_thms() + extra))
  @equal.repeatc(
    @equal.changed_conv(@equal.thenc(rw, @calc_num.num_reduce_conv)),
  )
}

///|
/// A conversion at the precondition of sl_triple_l(p, bs, q, ls).
pub fn pre_conv(c : @equal.Conv) -> @equal.Conv {
  @equal.rator_conv(@equal.rator_conv(@equal.rator_conv(@equal.rand_conv(c))))
}

///|
/// A conversion at the stack of st(v, l, R).
fn stack_conv(c : @equal.Conv) -> @equal.Conv {
  @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(c)))
}

///|
let value_ty : Ref[@kernel.HolType?] = Ref::{ val: None, }

///|
fn values_ty() -> @kernel.HolType raise {
  match value_ty.val {
    Some(t) => t
    None => {
      let t = @kernel.type_of(tm("(x : Value)"))
      value_ty.val = Some(t)
      t
    }
  }
}

///|
fn mk_append(a : @kernel.Term, b : @kernel.Term) -> @kernel.Term raise {
  let va = tm("(a : List[Value])")
  let vb = tm("(b : List[Value])")
  @kernel.vsubst(
    @list.List([(a, va), (b, vb)]),
    tm("APPEND((a : List[Value]), (b : List[Value]))"),
  )
}

///|
/// The stack s as (prefix, its top k values): s is `[x1, ..., xn]`,
/// `APPEND(vs0, [x1, ..., xn])` or `vs0`.
fn split_stack(
  s : @kernel.Term,
  k : Int32,
) -> (@kernel.Term, Array[@kernel.Term]) raise {
  let (base, elems) : (@kernel.Term?, Array[@kernel.Term]) = match
    args_of(s, "APPEND", 2) {
    Some([b, l]) if @basics.is_list(l) =>
      (Some(b), @basics.dest_list(l).to_array())
    _ =>
      if @basics.is_list(s) {
        (None, @basics.dest_list(s).to_array())
      } else {
        (Some(s), [])
      }
  }
  let n = elems.length()
  if k > n {
    raise Failure(
      "certimoon/logic: sym: the stack " +
      show(s) +
      " has fewer than " +
      k.to_string() +
      " values on top",
    )
  }
  let below = @lists.mk_list(@list.List(elems[0:n - k].to_owned()), values_ty())
  let prefix = match base {
    None => below
    Some(b) => if n == k { b } else { mk_append(b, below) }
  }
  (prefix, elems[n - k:].to_owned())
}

///|
/// Rewrites the precondition's stack, `APPEND(prefix, [x1, ..., xk])`
/// (after split_tac), to `APPEND(prefix, APPEND([x1, ..., xk-1], [xk]))`.
fn last_apart_tac() -> @tactics.Tactic {
  g => {
    let (p, _, _, _) = triple_l_terms(g.1)
    guard args_of(p, "st", 3) is Some([s, _, _]) &&
      args_of(s, "APPEND", 2) is Some([_, top]) else {
      raise Failure("last_apart_tac")
    }
    let items = @basics.dest_list(top).to_array()
    let n = items.length()
    let apart = mk_append(
      @lists.mk_list(@list.List(items[:n - 1].to_owned()), values_ty()),
      @lists.mk_list(@list.List([items[n - 1]]), values_ty()),
    )
    let th = @simp.rewrite_conv(ths([@lists.thm("APPEND")]))(apart)
    if !@basics.aconv(@equal.rhs(@kernel.concl(th)), top) {
      raise Failure(
        "certimoon/logic: sym: cannot take the top apart in " + show(s),
      )
    }
    let back = @equal.sym(th)
    let at_top : @equal.Conv = t => {
      if @basics.aconv(t, top) {
        back
      } else {
        raise Failure("last_apart_tac")
      }
    }
    @tactics.conv_tac(pre_conv(stack_conv(@equal.rand_conv(at_top))))(g)
  }
}

///|
/// Rewrites the precondition's stack to `APPEND(prefix, [top k])`.
fn split_tac(k : Int32) -> @tactics.Tactic {
  g => {
    let (p, _, _, _) = triple_l_terms(g.1)
    guard args_of(p, "st", 3) is Some([s, _, _]) else {
      raise Failure("split_tac")
    }
    let (prefix, top) = split_stack(s, k)
    let split = mk_append(prefix, @lists.mk_list(@list.List(top), values_ty()))
    let th = norm_conv()(split)
    if !@basics.aconv(@equal.rhs(@kernel.concl(th)), s) {
      raise Failure("certimoon/logic: sym: cannot split the stack " + show(s))
    }
    let back = @equal.sym(th)
    let at_s : @equal.Conv = t => {
      if @basics.aconv(t, s) {
        back
      } else {
        raise Failure("split_tac")
      }
    }
    @tactics.conv_tac(pre_conv(stack_conv(at_s)))(g)
  }
}

///|
/// `th` (∀ xs. ...) specialised to variables not in `avoid`.
fn fresh_spec(
  th : @kernel.Thm,
  avoid : @list.List[@kernel.Term],
) -> @kernel.Thm raise {
  let (vs, _) = @basics.strip_forall(@kernel.concl(th))
  @bool.ispecl(@basics.variants(avoid, vs), th)
}

///|
/// The st_ rules sym_tac runs straight-line code with.
pub let step_rules : Array[String] = [
  "st_const", "st_rem_u", "st_binop", "st_unop", "st_testop", "st_relop", "st_local_get", "st_local_set",
  "st_local_tee", "st_drop", "st_load_byte_at", "st_store_byte_at", "st_load_byte_offset",
  "st_store_byte_offset", "st_arr_load_offset", "st_arr_store_offset", "st_arr_store", "st_arr_load", "st_arr_load_at", "st_arr_store_at",
]

///|
/// The rule for `instr` from the state st(s, l, r): sl_triple(st(s, l, r),
/// [instr], post), written out, after a side condition if it keeps one.
fn step_rule(
  rules : Array[String],
  instr : @kernel.Term,
  p : @kernel.Term,
) -> @kernel.Thm raise {
  guard args_of(p, "st", 3) is Some([s, l, r]) else {
    raise Failure("step_rule")
  }
  let avoid = @kernel.frees(p) + @kernel.frees(instr)
  // Prefer client-specific views of the heap, then try the general slices.
  let rules = match head_name(instr) {
    "EConstVec" => rules + ["st_const_vec"]
    "Unop_vec" => rules + ["st_unop_vec"]
    "Binop_vec" => rules + ["st_binop_vec"]
    "Extract_vec" => rules + ["st_extract_vec"]
    "Splat_vec" => rules + ["st_splat_vec"]
    "Local_set" => rules + ["st_local_set_vec"]
    "Local_tee" => rules + ["st_local_tee_vec"]
    "Load_vec" => rules + ["st_load_v128_offset", "st_load_v128"]
    "Store_vec" => rules + ["st_store_v128_offset", "st_store_v128"]
    "Memory_copy" => rules + ["st_memory_copy_within", "st_memory_copy_slice", "st_memory_copy_nonempty", "st_memory_copy"]
    "Memory_fill" => rules + ["st_memory_fill_slice", "st_memory_fill_nonempty", "st_memory_fill"]
    _ => rules
  }
  for name in rules {
    let th = @simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(
      fresh_spec(thm(name), avoid),
    )
    let c = @kernel.concl(th)
    let triple = if @basics.is_imp(c) { @basics.dest_imp(c).1 } else { c }
    guard args_of(triple, "sl_triple", 3) is Some([ppat, code, _]) else {
      continue
    }
    let ipat = @basics.dest_list(code).head().unwrap()
    if head_name(ipat) != head_name(instr) {
      continue
    }
    guard args_of(ppat, "st", 3) is Some([spat, _, _]) else { continue }
    let k = match args_of(spat, "APPEND", 2) {
      Some([_, top]) => @basics.dest_list(top).length()
      _ => 0
    }
    guard (Some(split_stack(s, k)) catch { _ => None }) is Some((prefix, top)) else {
      continue
    }
    let split = if k == 0 {
      s
    } else {
      mk_append(prefix, @lists.mk_list(@list.List(top), values_ty()))
    }
    let (st_c, _) = @basics.strip_comb(ppat)
    let target_p = @basics.list_mk_comb(st_c, @list.List([split, l, r]))
    let pat = @kernel.rator(triple)
    let sl_triple_c = @kernel.rator(@kernel.rator(pat))
    let target = @kernel.mk_comb(
      @kernel.mk_comb(sl_triple_c, target_p),
      @lists.mk_list(@list.List([instr]), @kernel.type_of(instr)),
    )
    guard (Some(@drule.term_match(@list.List([]), pat, target)) catch {
        _ => None
      })
      is Some(i) else {
      continue
    }
    let th = @drule.instantiate_rule(i, th)
    return norm(compute_results(th))
  }
  raise Failure(
    "certimoon/logic: sym: no rule for " + show(instr) + " from " + show(p),
  )
}

///|
/// For a rule whose hypothesis is `x == SOME(c)` (c a variable): c is the
/// value x computes to.
fn compute_results(th : @kernel.Thm) -> @kernel.Thm raise {
  let c = @kernel.concl(th)
  if !@basics.is_imp(c) {
    return th
  }
  let (h, _) = @basics.dest_imp(c)
  guard h
    is Comb(Comb(Const("=", _), x), Comb(Const("SOME", _), Var(_, _) as v)) else {
    return th
  }
  let computed = @equal.rhs(@kernel.concl(norm_conv()(x)))
  guard computed is Comb(Const("SOME", _), d) else {
    raise Failure(
      "certimoon/logic: sym: " +
      show(x) +
      " is " +
      show(computed) +
      ", not SOME of a value",
    )
  }
  @bool.spec(d, @bool.gen(v, th))
}

///|
/// The facts a branch adds, simplified.
fn fact_tac() -> @tactics.Tactic {
  @tactics.disch_then(th => {
    let th = @simp.rewrite_rule(ths([thm("wasm_bool_zero")]))(th)
    @tactics.strip_assume_tac(th)
  })
}

///|
/// Simplifies a verification condition: the state written out, the
/// precondition's R assumed, lists and values compared elementwise, ∃s
/// with an equation solved; then tries to finish with the assumptions.
fn vc_tac(sym : Sym) -> @tactics.Tactic raise {
  let rws = [
      thm("st"),
      thm("tbv_results"),
      @lists.thm("LENGTH_EQ_NIL"),
      @lists.thm("CONS_11"),
      @ind_types.injectivity("value"),
      @ind_types.injectivity("v_num"),
    ] +
    sym.rws
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.conv_tac(norm_conv(extra=rws)),
    @tactics.try_tac(@tactics.disch_then(th => @tactics.strip_assume_tac(th))),
    @tactics.try_tac(
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
    ),
    @simp.asm_rewrite_tac(ths(norm_thms() + rws)),
    @tactics.try_tac(
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
    ),
    @simp.asm_rewrite_tac(ths(norm_thms() + rws)),
  ])
}

///|
fn block_body_tac(sym : Sym, body : SymPos) -> @tactics.Tactic {
  g => {
    seq([
      @tactics.conv_tac(pre_conv(norm_conv())),
      @tactics.match_mp_tac(rule_of(g.1, "sl_block_st")),
      beta_goal(),
      sym_tac(sym, body),
    ])(g)
  }
}

///|
/// Runs the goal's code (see the file comment).
fn sym_tac(sym : Sym, pos : SymPos) -> @tactics.Tactic {
  g => {
    let (p, code, _, _) = triple_l_terms(g.1)
    // the precondition, written out as the next step will see it
    let p = @equal.rhs(@kernel.concl(norm_conv()(p)))
    let renorm = @tactics.conv_tac(pre_conv(norm_conv()))
    // A return can leave an unreachable normal continuation.
    if @basics.aconv(@basics.strip_abs(p).1, tm("F")) {
      return seq([renorm, @tactics.match_accept_tac(rule_of(g.1, "sl_false_l"))])(
        g,
      )
    }
    if args_of(p, "st", 3) is None {
      return @tactics.then_tac(intro_tac(), sym_tac(sym, pos))(g)
    }
    if @basics.is_list(code) && @basics.dest_list(code).is_empty() {
      return seq([
        renorm,
        @tactics.match_mp_tac(rule_of(g.1, "sl_nil_st")),
        vc_tac(sym),
      ])(g)
    }
    guard args_of(code, "CONS", 2) is Some([instr, rest]) else {
      raise Failure(
        "certimoon/logic: sym: the code is not a list: " + show(code),
      )
    }
    if !sym.chunks.is_empty() && chunk_step(sym, pos, p, code, g.1) is Some(tac) {
      return seq([renorm, tac])(g)
    }
    let last = @basics.is_list(rest) && @basics.dest_list(rest).is_empty()
    let need_last = (what : String) => {
      if !last {
        raise Failure(
          "certimoon/logic: sym: " + what + " must end its instruction list",
        )
      }
    }
    let name = head_name(instr)
    if !last && (name == "Block" || name == "If" || name == "Loop") {
      // [instr] to the state the caller gives, then the rest from it
      guard sym.afters.get(pos.key()) is Some(q) else {
        raise Failure(
          "certimoon/logic: sym: no state given at \{pos.key()} for after " +
          show(instr),
        )
      }
      return seq([
        renorm,
        @tactics.match_mp_tac(@bool.ispec(q, rule_of(g.1, "sl_cons_l"))),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([sym_tac(sym, pos), sym_tac(sym, pos.advance(1))]),
        ),
      ])(g)
    }
    let br_k = if name == "Br" { br_label_arity(g.1, instr) } else { None }
    match name {
      "Br" if br_k is Some(k) => {
        // a label that takes values (a loop with parameters): its
        // assertion holds of the top k values
        need_last("br")
        seq([
          renorm,
          split_tac(k),
          @tactics.match_mp_tac(rule_of(g.1, "sl_br_top_st")),
          @tactics.conj_tac,
          vc_tac(sym),
        ])(g)
      }
      "Br" => {
        need_last("br")
        seq([
          renorm,
          @tactics.match_mp_tac(rule_of(g.1, "sl_br_st")),
          @tactics.conj_tac,
          vc_tac(sym),
        ])(g)
      }
      "Br_if" =>
        seq([
          renorm,
          split_tac(1),
          @tactics.match_mp_tac(rule_of(g.1, "sl_br_if_st")),
          @tactics.conj_tac,
          fact_tac(),
          @tactics.first(
            @list.List([contra_tac(), sym_tac(sym, pos.advance(1))]),
          ),
        ])(g)
      "If" => {
        need_last("if")
        // sl_if_st wraps each arm in a synthetic Block. Open that
        // wrapper directly so it consumes no source position.
        let arm = (branch : String) => {
          seq([
            fact_tac(),
            @tactics.first(
              @list.List([contra_tac(), block_body_tac(sym, pos.child(branch))]),
            ),
          ])
        }
        seq([
          renorm,
          split_tac(1),
          @tactics.match_mp_tac(rule_of(g.1, "sl_if_st")),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([arm("then"), arm("else")]),
          ),
        ])(g)
      }
      "Block" => {
        need_last("block")
        block_body_tac(sym, pos.child("block"))(g)
      }
      "Loop" => {
        need_last("loop")
        guard sym.loops.get(pos.key()) is Some(inv) else {
          raise Failure(
            "certimoon/logic: sym: no invariant at \{pos.key()} for " + show(instr),
          )
        }
        if args_of(instr, "Loop", 2) is Some([tb, _]) && head_name(tb) == "Tbf" {
          return loop_params_tac(sym, pos.child("loop"), tb, inv)(g)
        }
        @tactics.thenl(
          seq([
            renorm,
            @tactics.match_mp_tac(@bool.ispec(inv, rule_of(g.1, "sl_loop_st"))),
            beta_goal(),
            @tactics.conj_tac,
          ]),
          @list.List([vc_tac(sym), sym_tac(sym, pos.child("loop"))]),
        )(g)
      }
      "Return" if is_g(g.1) =>
        seq([
          renorm,
          @tactics.match_mp_tac(rule_of(g.1, "sl_return_st")),
          vc_tac(sym),
        ])(g)
      "Call" if is_g(g.1) && sym.next_call.val < sym.calls.length() => {
        let (which, terms) = sym.calls[sym.next_call.val]
        sym.next_call.val = sym.next_call.val + 1
        let spec = @bool.ispecl(@list.List(terms.map(tm)), sym.specs[which])
        let k = spec_arity(spec)
        let rule = @drule.match_mp(rule_of(g.1, "sl_call_spec"))(spec)
        @tactics.thenl(
          seq([
            renorm,
            split_tac(k),
            @tactics.match_mp_tac(rule),
            @tactics.conj_tac,
          ]),
          @list.List([
            seq([beta_goal(), vc_tac(sym)]),
            seq([beta_goal(), sym_tac(sym, pos.advance(1))]),
          ]),
        )(g)
      }
      "Call_indirect" if is_g(g.1) => {
        // the index c on top, and below it the arguments of a spec's P
        guard args_of(p, "st", 3) is Some([s, l, r]) else {
          raise Failure("certimoon/logic: sym: call_indirect")
        }
        let below = @basics.list_mk_icomb(
          "st",
          @list.List([split_stack(s, 1).0, l, r]),
        )
        let (k, spec) = call_spec(
          sym,
          g.1,
          instr,
          below,
          rule_name="sl_call_indirect_st",
        )
        let rule = @drule.match_mp(rule_of(g.1, "sl_call_indirect_st"))(spec)
        @tactics.thenl(
          seq([
            renorm,
            split_tac(k + 1),
            last_apart_tac(),
            @tactics.match_mp_tac(rule),
            @tactics.conj_tac,
          ]),
          @list.List([vc_tac(sym), sym_tac(sym, pos.advance(1))]),
        )(g)
      }
      "Call" if is_g(g.1) => {
        let (k, spec) = call_spec(sym, g.1, instr, p)
        let rule = @drule.match_mp(rule_of(g.1, "sl_call_st"))(spec)
        @tactics.thenl(
          seq([
            renorm,
            split_tac(k),
            @tactics.match_mp_tac(rule),
            @tactics.conj_tac,
          ]),
          @list.List([vc_tac(sym), sym_tac(sym, pos.advance(1))]),
        )(g)
      }
      _ if cell_step(sym, instr, p, g.1) is Some(tac) =>
        seq([renorm, tac, sym_tac(sym, pos.advance(1))])(g)
      _ => {
        let th = step_rule(sym.rules, instr, p)
        let c = @kernel.concl(th)
        if @basics.is_imp(c) {
          let (h, _) = @basics.dest_imp(c)
          @tactics.thenl(
            seq([
              renorm,
              @tactics.subgoal_then(h, hth => {
                step_tac(@bool.mp(th, hth), p, g.1)
              }),
            ]),
            @list.List([vc_tac(sym), sym_tac(sym, pos.advance(1))]),
          )(g)
        } else {
          seq([renorm, step_tac(th, p, g.1), sym_tac(sym, pos.advance(1))])(g)
        }
      }
    }
  }
}

///|
/// The number of values a `br i` passes when the i-th label of a g
/// triple is a loop's with parameters: its assertion fixes them as
/// `vs == [x1, ..., xk]`, k > 0 (under ∃s and conjunctions). None for
/// any other label (a br to it is as before).
fn br_label_arity(goal : @kernel.Term, instr : @kernel.Term) -> Int? raise {
  if !is_g(goal) {
    return None
  }
  guard args_of(instr, "Br", 1) is Some([it]) else { return None }
  guard (try Some(@nums.dest_small_numeral(it)) catch { _ => None })
    is Some(i) else {
    return None
  }
  let (_, _, _, ls) = triple_l_terms(goal)
  let mut cur = ls
  for _ in 0L..<i {
    guard args_of(cur, "CONS", 2) is Some([_, rest]) else { return None }
    cur = rest
  }
  guard args_of(cur, "CONS", 2) is Some([lab, _]) else { return None }
  let (bvs, body) = @basics.strip_abs(lab)
  guard bvs.to_array() is [vs, _, _, _, _] else { return None }
  let mut b = body
  while @basics.is_exists(b) {
    b = @basics.dest_exists(b).1
  }
  for c in @basics.conjuncts(b) {
    if args_of(c, "=", 2) is Some([a, l]) && a == vs && @basics.is_list(l) {
      let k = @basics.dest_list(l).length()
      if k > 0 {
        return Some(k)
      }
    }
  }
  None
}

///|
/// A loop with parameters (block type Tbf(i)) in a g triple
/// (sl_loop_p_st_g): its type from the assumptions (`EL(i,
/// inst_types(inst)) == Tf(t1s, t2s)` or `tb_tf(inst, tb) == ...`), its
/// args the top LENGTH(t1s) values, and `inv` the invariant on the args
/// and the locals (`λ vs lc gs ms h. ...`, which must fix vs as a list:
/// that its length is LENGTH(t1s) is proved here). Leaves the condition
/// that the state before the loop has inv, then runs the body from inv.
fn loop_params_tac(
  sym : Sym,
  body : SymPos,
  tb : @kernel.Term,
  inv : @kernel.Term,
) -> @tactics.Tactic {
  g => {
    if !is_g(g.1) {
      raise Failure(
        "certimoon/logic: sym: a loop with parameters needs a g triple: " +
        show(tb),
      )
    }
    let inst = @basics.strip_comb(g.1).1.to_array()[3]
    let t = @basics.list_mk_icomb("tb_tf", @list.List([inst, tb]))
    let facts = g.0
      .to_array()
      .map(a => a.1)
      .filter(th => {
        guard args_of(@kernel.concl(th), "=", 2) is Some([l, _]) else {
          return false
        }
        head_name(l) == "tb_tf" || show(l).contains("inst_types")
      })
    let tf_th = @equal.thenc(
      @simp.rewrite_conv(ths([@wasm.thm("tb_tf")] + facts)),
      norm_conv(),
    )(t)
    guard args_of(@equal.rhs(@kernel.concl(tf_th)), "Tf", 2) is Some([t1s, _]) &&
      @basics.is_list(t1s) else {
      raise Failure(
        "certimoon/logic: sym: no type for the loop's " +
        show(tb) +
        " (assume EL(i, inst_types(inst)) == Tf(...)): " +
        show(@kernel.concl(tf_th)),
      )
    }
    let k = @basics.dest_list(t1s).length()
    let rule = @bool.ispec(
      inv,
      @drule.match_mp(rule_of(g.1, "sl_loop_p_st"))(tf_th),
    )
    // inv fixes the args as a list of the loop's arity
    let arity = seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @simp.asm_rewrite_tac(ths([@lists.thm("LENGTH")])),
    ])
    @tactics.thenl(
      seq([
        @tactics.conv_tac(pre_conv(norm_conv())),
        split_tac(k),
        @tactics.match_mp_tac(rule),
        beta_goal(),
        @tactics.conj_tac,
      ]),
      @list.List([
        arity,
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([vc_tac(sym), sym_tac(sym, body)]),
        ),
      ]),
    )(g)
  }
}

///|
/// Closes a branch whose fact contradicts an assumption: some assumption
/// is ~t and another t (a branch the triple's hypotheses rule out).
fn contra_tac() -> @tactics.Tactic {
  g => {
    let asl = g.0.to_array()
    for a in asl {
      let c = @kernel.concl(a.1)
      if @basics.is_neg(c) {
        let t = @basics.dest_neg(c)
        for b in asl {
          if @basics.aconv(@kernel.concl(b.1), t) {
            return @tactics.accept_tac(
              @bool.contr(g.1, @bool.mp(@bool.not_elim(a.1), b.1)),
            )(g)
          }
        }
      }
    }
    raise Failure("contra_tac")
  }
}

///|
/// An i32.load or i32.store when the state's R is a separating conjunction
/// of parts, among them word cells pts(a, serialise_i32(x)): the tactic
/// that brings the cell at the instruction's address to the front of R
/// (by star's associativity and commutativity) and steps by st_cell_load
/// or st_cell_store. The cell is the first whose address a has
/// val(k) + off == a by rewriting (with sym's rws), k the address on the
/// stack; None if no cell has it.
fn cell_step(
  sym : Sym,
  instr : @kernel.Term,
  p : @kernel.Term,
  goal : @kernel.Term,
) -> @tactics.Tactic? raise {
  let (store, iargs) = match
    (args_of(instr, "Load", 4), args_of(instr, "Store", 4)) {
    (Some(a), _) => (false, a)
    (_, Some(a)) => (true, a)
    _ => return None
  }
  if head_name(iargs[0]) != "T_i32" || head_name(iargs[1]) != "NONE" {
    return None
  }
  guard args_of(p, "st", 3) is Some([s, l, r]) else { return None }
  let (bvs, body) = @basics.strip_abs(r)
  let bvs = bvs.to_array()
  guard bvs.length() >= 2 else { return None }
  let (first, rest0) = match args_of(body, "star", 3) {
    Some([c, x, _]) => (c, x)
    _ =>
      match args_of(body, "star", 2) {
        Some([c, x]) => (c, x)
        _ => return None
      }
  }
  let star_c = @basics.strip_comb(body).0
  let mk_star = (a : @kernel.Term, b : @kernel.Term) => {
    @basics.list_mk_comb(star_c, @list.List([a, b]))
  }
  let parts = [first]
  let mut rest = rest0
  while args_of(rest, "star", 2) is Some([c, x]) {
    parts.push(c)
    rest = x
  }
  let n = if store { 2 } else { 1 }
  guard (Some(split_stack(s, n)) catch { _ => None }) is Some((prefix, top)) else {
    return None
  }
  guard args_of(top[0], "V_num", 1) is Some([c]) &&
    args_of(c, "ConstInt32", 1) is Some([k]) else {
    return None
  }
  let rule = thm(if store { "st_cell_store" } else { "st_cell_load" })
  let addr_rws = ths([@arith.thm("ADD_CLAUSES")] + sym.rws)
  for i, part in parts {
    guard args_of(part, "pts", 2) is Some([a, bs]) &&
      args_of(bs, "serialise_i32", 1) is Some([x0]) else {
      continue
    }
    // the other parts, in order, then the last
    let mut others = rest
    for j = parts.length() - 1; j >= 0; j = j - 1 {
      if j != i {
        others = mk_star(parts[j], others)
      }
    }
    let fp = @kernel.mk_abs(bvs[0], @kernel.mk_abs(bvs[1], others))
    let terms = [prefix, l, a, x0, fp, k, iargs[2], iargs[3]]
    if store {
      guard args_of(top[1], "V_num", 1) is Some([cx]) &&
        args_of(cx, "ConstInt32", 1) is Some([x]) else {
        return None
      }
      terms.push(x)
    }
    let inst = @bool.ispecl(@list.List(terms), rule)
    let (hyp, _) = @basics.dest_imp(@kernel.concl(inst))
    guard (Some(@tactics.prove(hyp, @simp.rewrite_tac(addr_rws))) catch { _ => None })
      is Some(hth) else {
      continue
    }
    let th = norm(@bool.mp(inst, hth))
    // R with the cell first
    let eq = @tactics.prove(
      @basics.mk_eq(mk_star(first, rest0), mk_star(part, others)),
      @simp.rewrite_tac(
        ths([thm("star_assoc"), thm("star_comm"), thm("star_left_comm")]),
      ),
    )
    // at that term only (bound variables as in R)
    let lhs = @equal.lhs(@kernel.concl(eq))
    let rotate = @equal.once_depth_conv(t => {
      if @basics.aconv(t, lhs) {
        eq
      } else {
        raise Failure("rotate")
      }
    })
    let p2 = @equal.rhs(
      @kernel.concl(norm_conv()(@equal.rhs(@kernel.concl(rotate(p))))),
    )
    return Some(
      seq([
        @tactics.conv_tac(pre_conv(rotate)),
        @tactics.conv_tac(pre_conv(norm_conv())),
        step_tac(th, p2, goal),
      ]),
    )
  }
  None
}

///|
/// sl_step_l with the instruction's rule `th`, whose precondition must be
/// the goal's `p`.
fn step_tac(
  th : @kernel.Thm,
  p : @kernel.Term,
  goal : @kernel.Term,
) -> @tactics.Tactic raise {
  guard args_of(@kernel.concl(th), "sl_triple", 3) is Some([p2, code, _]) else {
    raise Failure("step_tac: " + show(@kernel.concl(th)))
  }
  if !@basics.aconv(p, p2) {
    raise Failure(
      "certimoon/logic: sym: the rule's precondition " +
      show(p2) +
      " is not the state " +
      show(p),
    )
  }
  let step = @drule.match_mp(rule_of(goal, "sl_step_l"))(th)
  if is_g(goal) {
    // the instruction has no calls
    let cf = @tactics.prove(
      @basics.list_mk_comb(tm("call_free_b"), @list.List([code])),
      call_free_tac(),
    )
    @tactics.match_mp_tac(@drule.match_mp(step)(cf))
  } else {
    @tactics.match_mp_tac(step)
  }
}

///|
// A previously proved instruction fragment can be composed as one step.
// Matching only selects a theorem; seq and the kernel check its exact code,
// precondition, side condition, and postcondition before execution continues.
fn chunk_step(
  sym : Sym,
  pos : SymPos,
  p : @kernel.Term,
  code : @kernel.Term,
  goal : @kernel.Term,
) -> @tactics.Tactic? raise {
  guard @basics.is_list(code) else { return None }
  let instructions = @basics.dest_list(code).to_array()
  let avoid = @kernel.frees(goal)
  if g_chunk_step(sym, pos, p, instructions, goal, avoid) is Some(tac) {
    return Some(tac)
  }
  for original in sym.chunks {
    guard chunk_terms(original, avoid, false)
      is Some((th, [pp, chunk, _])) else {
      continue
    }
    let count = @basics.dest_list(chunk).length()
    guard chunk_prefix(instructions, 0, count) is Some(prefix) else {
      continue
    }
    let pair = @pair.mk_pair((pp, chunk))
    let wanted = @pair.mk_pair((p, prefix))
    guard (Some(@drule.term_match(@list.List([]), pair, wanted)) catch {
        _ => None
      })
      is Some(matching) else {
      continue
    }
    let th = @drule.instantiate_rule(matching, th)
    let rest = @lists.mk_list(
      @list.List(instructions[count:].to_owned()),
      @kernel.type_of(instructions[0]),
    )
    let apply = (closed : @kernel.Thm) => {
      let a = args_of(@kernel.concl(closed), "sl_triple", 3).unwrap()
      if @basics.dest_list(rest).is_empty() &&
        @basics.aconv(a[2], triple_l_terms(goal).2) {
        return if is_g(goal) {
          seq([
            @tactics.match_mp_tac(thm("sl_triple_g_of")),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                call_free_tac(),
                seq([
                  @tactics.match_mp_tac(thm("sl_triple_l_of")),
                  @tactics.accept_tac(closed),
                ]),
              ]),
            ),
          ])
        } else {
          seq([
            @tactics.match_mp_tac(thm("sl_triple_l_of")),
            @tactics.accept_tac(closed),
          ])
        }
      }
      let app = @basics.mk_icomb(@basics.mk_icomb(tm("APPEND"), prefix), rest)
      let eq = @simp.rewrite_conv(ths([@lists.thm("APPEND")]))(app)
      seq([
        @tactics.subst1_tac(@equal.gsym(eq)),
        @tactics.match_mp_tac(rule_of(goal, "sl_seq_l")),
        @tactics.exists_tac(a[2]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            if is_g(goal) {
              seq([
                @tactics.match_mp_tac(thm("sl_triple_g_of")),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    call_free_tac(),
                    seq([
                      @tactics.match_mp_tac(thm("sl_triple_l_of")),
                      @tactics.accept_tac(closed),
                    ]),
                  ]),
                ),
              ])
            } else {
              seq([
                @tactics.match_mp_tac(thm("sl_triple_l_of")),
                @tactics.accept_tac(closed),
              ])
            },
            sym_tac(sym, pos.advance(count)),
          ]),
        ),
      ])
    }
    return Some(
      if @basics.is_imp(@kernel.concl(th)) {
        @tactics.subgoal_then(@basics.dest_imp(@kernel.concl(th)).0, hth => {
          apply(@bool.mp(th, hth))
        })
      } else {
        apply(th)
      },
    )
  }
  None
}

///|
/// The number of arguments of the spec G(a, P, Q): P says args is a list.
fn spec_arity(spec : @kernel.Thm) -> Int32 raise {
  let (_, sargs) = @basics.strip_comb(@kernel.concl(spec))
  let pp = sargs.to_array()[sargs.length() - 2]
  let (bvs, body) = @basics.strip_abs(pp)
  guard bvs.to_array() is [args, _, _, _] else {
    raise Failure("certimoon/logic: sym: not a spec: " + show(pp))
  }
  for c in @basics.conjuncts(body) {
    if args_of(c, "=", 2) is Some([a, b]) && a == args && @basics.is_list(b) {
      return @basics.dest_list(b).length()
    }
  }
  raise Failure(
    "certimoon/logic: sym: the spec's P does not give its arguments: " +
    show(pp),
  )
}

///|
/// For a call in state p: the number of arguments, and the theorem
/// G(a, P, Q) of a spec in sym.specs whose P takes the arguments on
/// top of p's stack, its variables chosen to match them, and its frame
/// (a variable R applied to gs, ms and h) the state's.
fn call_spec(
  sym : Sym,
  goal : @kernel.Term,
  instr : @kernel.Term,
  p : @kernel.Term,
  rule_name~ : String = "sl_call_st",
) -> (Int32, @kernel.Thm) raise {
  guard args_of(p, "st", 3) is Some([s, _, r]) else {
    raise Failure("call_spec")
  }
  let avoid = @kernel.frees(goal)
  for spec in sym.specs {
    let th = fresh_spec(spec, avoid)
    let (_, sargs) = @basics.strip_comb(@kernel.concl(th))
    let sargs = sargs.to_array()
    if sargs.length() < 3 {
      continue
    }
    let pp = sargs[sargs.length() - 2]
    let (bvs, body) = @basics.strip_abs(pp)
    guard bvs.to_array() is [args, gs, ms, h] else { continue }
    let mut pat : @kernel.Term? = None
    let mut frame : @kernel.Term? = None
    for c in @basics.conjuncts(body) {
      if args_of(c, "=", 2) is Some([a, b]) && a == args && @basics.is_list(b) {
        pat = Some(b)
      } else if @basics.strip_comb(c) is (Var(_, _) as rv, xs) &&
        xs.to_array() == [gs, ms, h] {
        frame = Some(rv)
      }
    }
    guard pat is Some(pat) else { continue }
    let k = @basics.dest_list(pat).length()
    guard (Some(split_stack(s, k)) catch { _ => None }) is Some((_, top)) else {
      continue
    }
    let actual = @lists.mk_list(@list.List(top), values_ty())
    guard (Some(@drule.term_match(@list.List([]), pat, actual)) catch {
        _ => None
      })
      is Some(i) else {
      continue
    }
    let th = @drule.instantiate_rule(i, th)
    let th = match frame {
      Some(rv) => @kernel.inst_rule(@list.List([(r, rv)]), th)
      None => th
    }
    // the spec's function must be the call's
    let rule = rule_of(goal, rule_name)
    guard (Some(@drule.match_mp(rule)(th)) catch { _ => None }) is Some(_) else {
      continue
    }
    return (k, th)
  }
  raise Failure(
    "certimoon/logic: sym: no spec for " + show(instr) + " from " + show(p),
  )
}

///|
/// Whether `t` has an ∃ among its conjuncts.
fn has_exists(t : @kernel.Term) -> Bool {
  if @basics.is_exists(t) {
    return true
  }
  if @basics.is_conj(t) {
    let (a, b) = @basics.dest_conj(t) catch { _ => return false }
    return has_exists(a) || has_exists(b)
  }
  false
}

///|
/// One step towards an exact state, for a precondition λ vs lc gs ms h.
/// body whose conjuncts say vs == v, lc == l, facts (about neither), and
/// the rest (about gs, ms and h): pulls the ∃s to the front, takes them as
/// variables (sl_ex_l), writes the conjuncts as facts && st(v, l, R), and
/// takes the facts as assumptions (sl_pure_l).
pub fn intro_tac() -> @tactics.Tactic {
  g => {
    let (p, bs, q, ls) = triple_l_terms(g.1)
    let (bvs, body) = @basics.strip_abs(p)
    guard bvs.to_array() is [vs, lc, gs, ms, h] else {
      raise Failure(
        "certimoon/logic: sym: the precondition is not an assertion: " + show(p),
      )
    }
    fn has_disjunction(t : @kernel.Term) -> Bool raise {
      if @basics.is_disj(t) {
        return true
      }
      if @basics.is_conj(t) {
        let (a, b) = @basics.dest_conj(t)
        return has_disjunction(a) || has_disjunction(b)
      }
      false
    }
    if is_g(g.1) && has_disjunction(body) {
      return seq([
        @tactics.conv_tac(
          pre_conv(
            @simp.pure_rewrite_conv(
              ths([@theorems.thm("LEFT_OR_DISTRIB"), @theorems.thm("RIGHT_OR_DISTRIB")]),
            ),
          ),
        ),
        @tactics.match_mp_tac(thm("sl_or_g")),
        @tactics.conj_tac,
      ])(g)
    }
    if @basics.is_exists(body) {
      let (x, b) = @basics.dest_exists(body)
      let pp = @basics.list_mk_abs(bvs.prepend(x), b)
      let th = @equal.beta_rule(
        @bool.ispecl(@list.List([pp, bs, q, ls]), rule_of(g.1, "sl_ex_l")),
      )
      return seq([@tactics.match_mp_tac(th), @tactics.gen_tac])(g)
    }
    if has_exists(body) {
      let rw = @simp.pure_rewrite_conv(
        ths([@theorems.thm("LEFT_AND_EXISTS_THM"), @theorems.thm("RIGHT_AND_EXISTS_THM")]),
      )
      return @tactics.conv_tac(pre_conv(rw))(g)
    }
    let mentions = (t : @kernel.Term, v : @kernel.Term) => @basics.free_in(v, t)
    let pure = (t : @kernel.Term) => {
      ![vs, lc, gs, ms, h].iter().any(v => mentions(t, v))
    }
    // facts && st(v, l, R)(vs, lc, gs, ms, h): the facts become assumptions
    if @basics.is_conj(body) {
      let (c, rest) = @basics.dest_conj(body)
      if pure(c) &&
        args_of(rest, "st", 8) is Some(args) &&
        args[3:].to_owned() == bvs.to_array() {
        let facts = if is_g(g.1) {
          subst_facts_tac()
        } else {
          @tactics.disch_then(th => @tactics.strip_assume_tac(th))
        }
        return seq([@tactics.match_mp_tac(rule_of(g.1, "sl_pure_l")), facts])(g)
      }
    }
    let conjs = @basics.conjuncts(body).to_array()
    let mut stack : @kernel.Term? = None
    let mut locals : @kernel.Term? = None
    let facts = []
    let rest = []
    for c in conjs {
      if args_of(c, "=", 2) is Some([a, b]) && a == vs && !mentions(b, vs) {
        stack = Some(b)
      } else if args_of(c, "=", 2) is Some([a, b]) &&
        a == lc &&
        !mentions(b, lc) {
        locals = Some(b)
      }
    }
    for c in conjs {
      if args_of(c, "=", 2) is Some([a, b]) && a == vs && !mentions(b, vs) {
        stack = Some(b)
      } else if args_of(c, "=", 2) is Some([a, b]) &&
        a == lc &&
        !mentions(b, lc) {
        locals = Some(b)
      } else if pure(c) {
        facts.push(c)
      } else if !mentions(c, vs) && !mentions(c, lc) {
        rest.push(c)
      } else {
        let subs = []
        if stack is Some(s) {
          subs.push((s, vs))
        }
        if locals is Some(l) {
          subs.push((l, lc))
        }
        let resolved = @kernel.vsubst(@list.List(subs), c)
        if !mentions(resolved, vs) && !mentions(resolved, lc) {
          rest.push(resolved)
        } else {
          raise Failure(
            "certimoon/logic: sym: cannot fix state arguments in " + show(c),
          )
        }
      }
    }
    guard stack is Some(s) && locals is Some(l) else {
      raise Failure(
        "certimoon/logic: sym: the precondition does not fix the stack and locals: " +
        show(p),
      )
    }
    let rbody = if rest.is_empty() {
      tm("T")
    } else {
      @bool.list_mk_conj(@list.List(rest))
    }
    let r = @basics.list_mk_abs(@list.List([gs, ms, h]), rbody)
    let r = @equal.rhs(@kernel.concl(norm_conv()(r)))
    let state = @basics.list_mk_comb(tm("st"), @list.List([s, l, r]))
    let p2 = if facts.is_empty() {
      state
    } else {
      let applied = @basics.list_mk_comb(state, bvs)
      @basics.list_mk_abs(
        bvs,
        @bool.mk_conj(@bool.list_mk_conj(@list.List(facts)), applied),
      )
    }
    @tactics.thenl(
      seq([
        @tactics.match_mp_tac(rule_of(g.1, "sl_pre_l")),
        @tactics.exists_tac(p2),
        @tactics.conj_tac,
      ]),
      @list.List([
        // the same conjuncts, rearranged
        seq([
          @tactics.repeat_tac(@tactics.gen_tac),
          @simp.rewrite_tac(ths([thm("st")])),
          @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
          subst_vars(),
          @simp.asm_rewrite_tac(ths([])),
          // the state's R is written out: so are the facts it came from
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths(norm_thms()))),
          @simp.asm_rewrite_tac(ths([])),
          g => {
            raise Failure(
              "certimoon/logic: sym: cannot rearrange the precondition: " +
              show(g.1),
            )
          },
        ]),
        @tactics.all_tac,
      ]),
    )(g)
  }
}

///|
/// Takes the facts as assumptions, and substitutes those that say a
/// variable is a term (a function's arguments).
fn subst_facts_tac() -> @tactics.Tactic {
  @tactics.disch_then(th => {
    g => {
      let parts = @bool.conjuncts_rule(th).to_array()
      let tacs = parts.map(c => {
        let t = @kernel.concl(c)
        if args_of(t, "=", 2) is Some([Var(_, _) as v, b]) &&
          !@basics.free_in(v, b) {
          @tactics.subst_var_tac(c)
        } else {
          @tactics.strip_assume_tac(c)
        }
      })
      seq(tacs)(g)
    }
  })
}

///|
/// Collect annotations in source order. A chunk consumes a nonempty
/// prefix of *this list*, including its controls and their subtrees.
/// Symbolic execution still checks the precondition and control context.
fn structure_of(
  code : @kernel.Term,
  chunks : Array[@kernel.Thm],
  general : Bool,
) -> (Array[String], Array[String]) raise {
  let patterns = []
  let avoid = if chunks.is_empty() { @list.List([]) } else { @kernel.frees(code) }
  // Use the same priority as chunk_step: general before ordinary.
  for g in [true, false] {
    if g && !general {
      continue
    }
    for th in chunks {
      if chunk_terms(th, avoid, g) is Some((_, args)) {
        let bs = args[if g { 6 } else { 1 }]
        let count = @basics.dest_list(bs).length()
        if count > 0 {
          patterns.push((bs, count))
        }
      }
    }
  }
  let loops = []
  let afters = []
  fn walk(t : @kernel.Term, start : SymPos) -> Unit raise {
    if !@basics.is_list(t) {
      return
    }
    let instrs = @basics.dest_list(t).to_array()
    for k = 0; k < instrs.length(); {
      let i = instrs[k]
      let mut skip = 0
      for (bs, count) in patterns {
        guard chunk_prefix(instrs, k, count) is Some(prefix) else { continue }
        if (try {
            ignore(@drule.term_match(@list.List([]), bs, prefix))
            true
          } catch {
            _ => false
          }) {
          skip = count
          break
        }
      }
      if skip > 0 {
        continue k + skip
      }
      let pos = start.advance(k)
      let name = head_name(i)
      if k + 1 < instrs.length() &&
        (name == "Block" || name == "If" || name == "Loop") {
        afters.push(pos.key())
      }
      match name {
        "Loop" => {
          loops.push(pos.key())
          walk(@kernel.rand(i), pos.child("loop"))
        }
        "Block" => walk(@kernel.rand(i), pos.child("block"))
        "If" => {
          walk(@kernel.rand(@kernel.rator(i)), pos.child("then"))
          walk(@kernel.rand(i), pos.child("else"))
        }
        _ => ()
      }
      continue k + 1
    }
  }
  walk(code, sym_root)
  (loops, afters)
}

///|
fn annotations(
  paths : Array[String],
  terms : Array[String],
) -> Map[String, @kernel.Term] raise {
  let result = Map([])
  for k, path in paths {
    result[path] = tm(terms[k])
  }
  result
}

///|
/// Proves `stmt` by running its code (sym_tac), and records it as `name`.
///
/// `stmt` is `∀ xs. hyps → sl_triple(p, code, q)` (code without calls),
/// or `∀ xs. hyps → sl_triple_g(G, fs, tabs, inst, rp, p, code, q, ls)` (a
/// function's body, or any code with calls and returns). The code may be
/// a program's name (`program`): its definition is unfolded first.
///
/// - `invs`: the invariants of code's loops, in order (outermost and first
///   first), each `λ lc gs ms h. ...` (for the locals, globals, memory
///   length and heap at the loop's start and at each `br` to it);
/// - `vcs`: one tactic for each condition sym_tac leaves, in order (with
///   the wrong number, the error lists the conditions and what each
///   tactic leaves);
/// - `afters`: the state after each block, if or loop that has more code
///   after it, in the same order as `invs`, each `λ vs lc gs ms h. ...`;
/// - `rules`: the st_ rules for straight-line instructions, tried in order;
/// - `rws`: more rewrites for the conditions (before they are left);
/// - `specs`: for calls, theorems `∀ xs. G(a, P, Q)`; a call uses the first
///   whose P (of the form `args == [...] && R(gs, ms, h)`) matches the
///   stack, with R the state's;
/// - `calls`: for each call in order, if given, a spec (its index in
///   `specs`) and the terms for its ∀s: the call then leaves "P of its
///   arguments" to prove, and the code after it starts from Q;
/// - `chunks`: ordinary or general triples for contiguous fragments. Omit
///   loop and join annotations covered by their code (legacy full lists
///   also work). Preconditions and context must match, and their premises
///   become verification conditions;
/// - `kind`: how load()'s listing shows it ("example" or "lemma").
#callsite(autofill(loc))
pub fn sym_prove(
  name : String,
  stmt : String,
  invs : Array[String],
  vcs : Array[@tactics.Tactic],
  afters~ : Array[String] = [],
  rules~ : Array[String] = step_rules,
  chunks~ : Array[@kernel.Thm] = [],
  rws~ : Array[@kernel.Thm] = [],
  specs~ : Array[@kernel.Thm] = [],
  calls~ : Array[(Int32, Array[String])] = [],
  kind~ : String = "example",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> @kernel.Thm raise {
  let goal = tm(stmt)
  sym_prove_term(
    name,
    goal,
    invs,
    vcs,
    afters~,
    rules~,
    chunks~,
    rws~,
    specs~,
    calls~,
    kind~,
    doc~,
    loc~,
  )
}

///|
/// Symbolic execution with an already parsed goal, returning the kernel theorem
/// without recording it in the package's theorem registry or listing.
pub fn sym_prove_local(
  name : String,
  goal : @kernel.Term,
  invs : Array[String],
  vcs : Array[@tactics.Tactic],
  afters~ : Array[String] = [],
  rules~ : Array[String] = step_rules,
  chunks~ : Array[@kernel.Thm] = [],
  rws~ : Array[@kernel.Thm] = [],
  specs~ : Array[@kernel.Thm] = [],
  calls~ : Array[(Int32, Array[String])] = [],
) -> @kernel.Thm raise {
  let (_, body) = @basics.strip_forall(goal)
  let triple = if @basics.is_imp(body) {
    @basics.dest_imp(body).1
  } else {
    body
  }
  let (code, g) = match
    (args_of(triple, "sl_triple", 3), args_of(triple, "sl_triple_g", 9)) {
    (Some([_, code, _]), _) => (code, false)
    (_, Some(args)) => (args[6], true)
    _ =>
      raise Failure("certimoon/logic: sym_prove: not a triple: " + show(triple))
  }
  // a program's name: run its code
  let (code, unfold) = match program_def(code) {
    Some(d) =>
      (
        @kernel.dest_eq(@kernel.concl(@simp.pure_rewrite_conv(ths([d]))(code))).1,
        [d],
      )
    None => (code, [])
  }
  let (loops, after) = structure_of(code, chunks, g)
  // Older callers annotated even the insides of chunks (often with
  // false for unreachable paths). Keep their original source positions.
  let (loops, after) = if !chunks.is_empty() &&
    (loops.length() != invs.length() || after.length() != afters.length()) {
    let (all_loops, all_after) = structure_of(code, [], g)
    if all_loops.length() == invs.length() &&
      all_after.length() == afters.length() {
      (all_loops, all_after)
    } else {
      (loops, after)
    }
  } else {
    (loops, after)
  }
  if loops.length() != invs.length() || after.length() != afters.length() {
    raise Failure(
      "certimoon/logic: sym_prove " +
      name +
      ": " +
      loops.length().to_string() +
      " loops, " +
      invs.length().to_string() +
      " invariants, " +
      after.length().to_string() +
      " blocks with code after them, " +
      afters.length().to_string() +
      " states after",
    )
  }
  let sym = {
    loops: annotations(loops, invs),
    afters: annotations(after, afters),
    rules,
    chunks,
    rws,
    specs,
    calls,
    next_call: Ref::{ val: 0, },
  }
  let run = seq([
    g => {
      // the calls' specs are taken in order from the start
      sym.next_call.val = 0
      @tactics.all_tac(g)
    },
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.try_tac(@tactics.disch_then(th => @tactics.strip_assume_tac(th))),
    @simp.pure_rewrite_tac(ths(unfold)),
    if g {
      beta_goal()
    } else {
      @tactics.match_mp_tac(thm("sl_triple_of_l"))
    },
    sym_tac(sym, sym_root),
  ])
  @tactics.prove(goal, @tactics.thenl(run, @list.List(vcs))) catch {
    e => {
      // say what is left
      let left = (run((@list.List([]), goal)) catch { _ => raise e }).1
      let msg = StringBuilder()
      msg.write_string(
        "certimoon/logic: sym_prove " + name + ": " + e.to_string() + "; ",
      )
      msg.write_string(
        left.length().to_string() +
        " goals left (" +
        vcs.length().to_string() +
        " tactics):",
      )
      let goal_text = (gl : @tactics.Goal) => {
        let b = StringBuilder()
        for a in gl.0 {
          b.write_string("\n  [" + a.0 + "] " + show(@kernel.concl(a.1)))
        }
        b.write_string("\n  ⊢ " + show(gl.1))
        b.to_string()
      }
      let gls = left.to_array()
      for k, gl in gls {
        // with as many tactics as goals, say which tactic fails
        let verdict = if gls.length() != vcs.length() {
          ""
        } else {
          let result : Result[@list.List[@tactics.Goal], Error] = Ok(
            vcs[k](gl).1,
          ) catch {
            e => Err(e)
          }
          match result {
            Ok(after) if after.is_empty() => " (its tactic proves it)"
            Ok(after) =>
              " (its tactic leaves:" +
              after.to_array().map(goal_text).join("") +
              "\n  )"
            Err(e) => " (its tactic fails: " + e.to_string() + ")"
          }
        }
        msg.write_string(
          "\n-- " + (k + 1).to_string() + verdict + goal_text(gl),
        )
      }
      raise Failure(msg.to_string())
    }
  }
}

///|
/// Symbolic execution with an already parsed goal, recording the theorem in the
/// package's listing.
#callsite(autofill(loc))
pub fn sym_prove_term(
  name : String,
  goal : @kernel.Term,
  invs : Array[String],
  vcs : Array[@tactics.Tactic],
  afters~ : Array[String] = [],
  rules~ : Array[String] = step_rules,
  chunks~ : Array[@kernel.Thm] = [],
  rws~ : Array[@kernel.Thm] = [],
  specs~ : Array[@kernel.Thm] = [],
  calls~ : Array[(Int32, Array[String])] = [],
  kind~ : String = "example",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> @kernel.Thm raise {
  let th = sym_prove_local(
    name,
    goal,
    invs,
    vcs,
    afters~,
    rules~,
    chunks~,
    rws~,
    specs~,
    calls~,
  )
  record(name, th, kind~, doc~, loc~)
  th
}
