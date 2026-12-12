// CompCert's common/Errors.v (v3.18): error messages and the error monad.
// It is in common/ in CompCert, but the plan puts it with lib/ (phase 1)
// because every compiler pass uses it.
//
// Differences from Coq:
// - Coq's `string` is HOL's `List[Char]`, and a string literal is the list
//   of its characters, written by `coq_string` below (HOL's ASCII
//   constructor, most significant bit first).
// - res's constructors keep their names (OK, Error); bind2 takes the pair
//   apart with FST and SND.
// - Coq's `do` notations are written out as bind and bind2, and
//   `assertion A; B` as (if A { B } else { assertion_failed }).
// - The monadInv tactic waits for the first pass that uses the error
//   monad (see compcert/PLAN.md, Deferred).

///|
/// The HOL term for the string `s` (ASCII only), as Coq writes a string
/// literal.
pub fn coq_string(s : String) -> String {
  let buf = StringBuilder()
  let mut close = 0
  for c in s {
    let code = c.to_int()
    let bits = []
    for i = 7; i >= 0; i = i - 1 {
      bits.push(if ((code >> i) & 1) == 1 { "T" } else { "F" })
    }
    buf.write_string("CONS(ASCII(" + bits.join(", ") + "), ")
    close = close + 1
  }
  buf.write_string("(NIL : List[Char])")
  for _ in 0..<close {
    buf.write_string(")")
  }
  buf.to_string()
}

///|
fn define_errors() -> Unit raise {
  let _ = datatype("errcode", "enum Errcode { MSG(List[Char]); CTX(Positive); POS(Positive) }")
  let _ = def("msg", "∀ s : List[Char], msg(s) == CONS(MSG(s), NIL)")
  let _ = datatype("res", "enum Res { OK(A); Error(List[Errcode]) }")
  let _ = def(
    "bind",
    "(bind : (Res[A], (A) -> Res[B]) -> Res[B])(OK(x), g) == g(x) && bind(Error(m), g) == Error(m)",
  )
  let _ = def(
    "bind2",
    "(bind2 : (Res[(A, B)], (A, B) -> Res[C]) -> Res[C])(OK(p), g) == g(FST(p), SND(p)) && bind2(Error(m), g) == Error(m)",
  )
  let _ = def(
    "assertion_failed",
    "(assertion_failed : Res[A]) == Error(msg(\{coq_string("Assertion failed")}))",
  )
  // `define` rejects the recursive call under bind's lambda; the
  // definition is primitive recursion over the list
  let mmap_th = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm(
      "(mmap : ((A) -> Res[B], List[A]) -> Res[List[B]])(f, NIL) == OK(NIL) && mmap(f, CONS(h, t)) == bind(f(h), (h1 : B) => bind(mmap(f, t), (t1 : List[B]) => OK(CONS(h1, t1))))",
    ),
  ) catch {
    e => raise Failure("compcert/lib: defining mmap: " + e.to_string())
  }
  record("mmap", mmap_th, kind="definition")
}

///|
fn prove_errors() -> Unit raise {
  let res_cases = @ind_types.cases("res")
  let distinct = @ind_types.distinctness("res")
  let inj = @ind_types.injectivity("res")
  let bind = thm("bind")
  let bind_inversion = lemma(
    "bind_inversion",
    "∀ f : Res[A], ∀ g : (A) -> Res[B], ∀ y : B, bind(f, g) == OK(y) → (∃ x : A, f == OK(x) && g(x) == OK(y))",
    seq([
      @tactics.gen_tac,
      @tactics.struct_cases_tac(@bool.ispec(tm("(f : Res[A])"), res_cases)),
      rw([bind, distinct, inj]),
      meson([]),
    ]),
  )
  let _ = lemma(
    "bind2_inversion",
    "∀ f : Res[(A, B)], ∀ g : (A, B) -> Res[C], ∀ z : C, bind2(f, g) == OK(z) → (∃ x : A, ∃ y : B, f == OK((x, y)) && g(x, y) == OK(z))",
    seq([
      @tactics.gen_tac,
      @tactics.struct_cases_tac(@bool.ispec(tm("(f : Res[(A, B)])"), res_cases)),
      rw([thm("bind2"), distinct, inj]),
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.try_tac(@tactics.struct_cases_tac(@bool.ispec(tm("(a : (A, B))"), @pair.thm("PAIR_SURJECTIVE")))),
      rw([@pair.thm("FST"), @pair.thm("SND")]),
      meson([]),
    ]),
  )
  let mmap = thm("mmap")
  let f2_rules = thm("list_forall2_rules")
  let beta_asm = @tactics.rule_assum_tac(th => @simp.rewrite_rule(ths([inj]))(th))
  let subst_last = @tactics.first_x_assum(th => @tactics.subst_all_tac(@equal.sym(th)))
  let invert = seq([
    @tactics.first_x_assum(th => @tactics.mp_tac(@drule.match_mp(bind_inversion)(th))),
    strip(),
    beta_asm,
  ])
  let nil_case = seq([rw([mmap, inj]), strip(), subst_last, rw([f2_rules])])
  let cons_case = seq([
    rw([mmap]),
    strip(),
    invert,
    invert,
    subst_last,
    @tactics.match_mp_tac(@bool.conjunct2(f2_rules)),
    rw([]),
    meson([]),
  ])
  let _ = lemma(
    "mmap_inversion",
    "∀ f : (A) -> Res[B], ∀ l : List[A], ∀ l2 : List[B], mmap(f, l) == OK(l2) → list_forall2((x : A) => (y : B) => f(x) == OK(y), l, l2)",
    seq([
      @tactics.gen_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([nil_case, cons_case])),
    ]),
  )
}
