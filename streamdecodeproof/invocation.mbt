// Link a further contract for a native already present in the table.
// Its body may use the validated table, but cannot assume the new
// contract. This avoids circularity for the additional successful calls.

///|
fn invocation_rule() -> Unit raise {
  let g = "(G : " + @logic.specs_ty + ")"
  let bind = "∀ G : " + @logic.specs_ty + ", " + mod_vars
  let ty = @logic.sassn
  let fp = @logic.fprop
  let valid = (g : String) => {
    "(∀ n : Num, specs_ok(n," + g + ",fs,tabs,inst))"
  }
  let transfer = lemma(
    "sd_closed_safety",
    bind +
    "∀ H : " +
    @logic.specs_ty +
    ", ∀ rp : " +
    ty +
    ", ∀ p : " +
    ty +
    ", " +
    "∀ ops : List[B_e], ∀ q : " +
    ty +
    ", ∀ labs : List[" +
    ty +
    "], " +
    valid("G") +
    " && " +
    "sl_triple_g(G,fs,tabs,inst,rp,p,ops,q,labs) → sl_triple_g(H,fs,tabs,inst,rp,p,ops,q,labs)",
    seq([
      rw([thm("sl_triple_g")]),
      strip,
      @tactics.first_assum(@tactics.match_mp_tac),
      @tactics.conj_tac,
      @tactics.first_assum(t => @tactics.match_accept_tac(t)),
    ]),
  )
  let prop = "(P : " + fp + ")"
  let out = "(Q : " + fp + ")"
  let j = "(j : Num)"
  let spec = "(a : Num) => (p : " +
    fp +
    ") => (q : " +
    fp +
    ") => a == sfunc_ind(" +
    inst +
    "," +
    j +
    ") && p == " +
    prop +
    " && q == " +
    out
  let b = "(b : Num)"
  let args = "(args : List[Value])"
  let es = "(es : List[B_e])"
  let zs = "(zs : List[Value])"
  let ts = [
    "(in_ty : List[Valtype])", "(out_ty : List[Valtype])", "(ts : List[Valtype])",
  ]
  let post = @logic.body_post("Q")
  let pre = @logic.body_pre("P", "args", "zs")
  let native = "EL(sfunc_ind(inst,j),fs) == Func_native(inst,Tf(in_ty,out_ty),ts,es)"
  let arity = (p : String, k : String) => {
    "(∀ vs : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : " +
    heap +
    ", " +
    p +
    "(vs,gs,ms,h) → LENGTH(vs) == LENGTH(" +
    k +
    "))"
  }
  let t = "sl_total_g(G,fs,tabs,inst," +
    post +
    "," +
    pre +
    ",es," +
    post +
    ",[" +
    post +
    "],b)"
  let goal = bind +
    "∀ j : Num, ∀ P : " +
    fp +
    ", ∀ Q : " +
    fp +
    ", ∀ in_ty : List[Valtype], ∀ out_ty : List[Valtype], " +
    "∀ ts : List[Valtype], ∀ es : List[B_e], ∀ zs : List[Value], ∀ b : Num, " +
    valid("G") +
    " && " +
    native +
    " && n_zeros(ts) == SOME(zs) && " +
    arity("P", "in_ty") +
    " && " +
    arity("Q", "out_ty") +
    " && (∀ args : List[Value], " +
    t +
    ") → (∀ rp : " +
    ty +
    ", ∀ labs : List[" +
    ty +
    "], ∀ vs0 : List[Value], ∀ lc0 : List[Value], " +
    "sl_total_g(G,fs,tabs,inst,rp," +
    @logic.call_pre("P", "vs0", "lc0") +
    ",[Call(j)]," +
    @logic.call_post("Q", "vs0", "lc0") +
    ",labs,4+b))"
  let _ = lemma(
    "sd_invoke_total",
    goal,
    seq([
      gen,
      @tactics.disch_then(h => {
        let xs = sd_fields(h)
        let core = mod_args.map(tm)
        let one = tm(spec)
        let env = [one] + core
        let body = @bool.spec(tm(args), xs[5])
        let (safe, term) = @bool.conj_pair(
          @simp.pure_rewrite_rule(ths([thm("sl_total_g")]))(body),
        )
        let lift = (s : @kernel.Thm, ok : @kernel.Thm, h : @kernel.Term) => {
          let a = parts(@kernel.concl(s))
          let rw = @bool.ispecl(
            @list.List(a[:4].to_owned() + [h] + a[4:].to_owned()),
            transfer,
          )
          @bool.mp(rw, @bool.conj(ok, s))
        }
        let proof = lift(safe, xs[0], one)
        let bind = @bool.ispecl(@list.List(env), thm("sl_funs_g"))
        let slot = @basics.list_mk_icomb(
          "sfunc_ind",
          @list.List([tm(inst), tm(j)]),
        )
        let apply = (f : @kernel.Term, vs : Array[@kernel.Term]) => {
          vs.fold(init=f, (x, y) => @kernel.mk_comb(x, y))
        }
        let premise = apply(one, [slot, tm(prop), tm(out)])
        let has = @tactics.prove(premise, seq([@logic.beta_goal(), rw([])]))
        let req = @basics.dest_imp(@kernel.concl(bind)).0
        let fill = seq([
          @logic.beta_goal(),
          strip,
          @logic.subst_vars(),
          sd_witness(ts + [es, zs]),
          @tactics.thenl(
            @tactics.repeat_tac(@tactics.conj_tac),
            @list.List(
              [xs[1], xs[2], xs[3], xs[4], @bool.gen(tm(args), proof)].map(
                @tactics.accept_tac,
              ),
            ),
          ),
        ])
        let ok = @tactics.subgoal_then(req, complete => {
          let linked = @bool.mp(bind, complete)
          let stack = ["(vs0 : List[Value])", "(lc0 : List[Value])"]
          let call = @bool.ispecl(
            @list.List(
              env +
              (["(rp : " + ty + ")", j, prop, out] +
              stack +
              ["(labs : List[" + ty + "])"]).map(tm),
            ),
            thm("sl_call_g"),
          )
          let safe = lift(@bool.mp(call, has), linked, tm(g))
          let rule = @bool.ispecl(
            @list.List(
              env + ([j, prop, out] + stack + ts + [es, zs, b]).map(tm),
            ),
            thm("sl_call_term"),
          )
          let invoke = sd_accept(rule, [
            linked,
            has,
            xs[1],
            xs[2],
            xs[3],
            @bool.gen(tm(args), @logic.total_g(proof, term)),
          ])
          seq([gen, @tactics.accept_tac(@logic.total_g(safe, invoke))])
        })
        @tactics.thenl(ok, @list.List([fill]))
      }),
    ]),
    kind="theorem",
  )
}

///|
let mod_vars = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
let mod_args : Array[String] = [
  "(fs : List[Cl])", "(tabs : List[(Tab_t,List[V_ref])])", "(inst : Inst)",
]

///|
let inst = "(inst : Inst)"

///|
fn sd_pack(ts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let last = ts.length() - 1
  ts[:last].to_owned().rev_fold(init=ts[last], (acc, t) => @bool.conj(t, acc))
}

///|
fn sd_fields(t : @kernel.Thm) -> Array[@kernel.Thm] raise {
  @bool.conjuncts_rule(t).to_array()
}

///|
fn sd_accept(t : @kernel.Thm, inputs : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let facts = sd_pack(inputs)
  guard @basics.aconv(
    @basics.dest_imp(@kernel.concl(t)).0,
    @kernel.concl(facts),
  ) else {
    raise Failure(
      "unexpected call premise " +
      @logic.show(@basics.dest_imp(@kernel.concl(t)).0) +
      " given " +
      @logic.show(@kernel.concl(facts)),
    )
  }
  @bool.mp(t, facts)
}

///|
fn parts(t : @kernel.Term) -> Array[@kernel.Term] {
  @basics.strip_comb(t).1.to_array()
}

///|
fn sd_witness(names : Array[String]) -> @tactics.Tactic raise {
  seq(names.map(v => @tactics.exists_tac(tm(v))))
}

///|
fn values(items : Array[String]) -> String {
  if items.is_empty() {
    "NIL"
  } else {
    "[" + items.map(x => "V_num(ConstInt32((\{x} : Word[32])))").join(",") + "]"
  }
}

///|
fn region(parts : Array[String]) -> String {
  let mem = parts.rev_fold(init="(fp : \{rty})(gs,ms)", (r, p) => {
    "star(\{p},\{r})"
  })
  "(gs : List[Value]) => (ms : Num) => \{mem}"
}
