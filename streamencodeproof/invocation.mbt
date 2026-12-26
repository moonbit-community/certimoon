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
    "se_closed_safety",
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
    "se_invoke_total",
    goal,
    seq([
      gen,
      @tactics.disch_then(h => {
        let xs = se_fields(h)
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
          se_witness(ts + [es, zs]),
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
          let invoke = se_accept(rule, [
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
let se_table_ok : String = "(∀ n : Num, specs_ok(n,G,fs,tabs,inst))"

///|
let se_ret_arity : String = "(∀ vs : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : " +
  heap +
  ", Q(vs,gs,ms,h) → LENGTH(vs) == LENGTH([T_num(T_i32)]))"

///|
fn se_native_total(
  p : String,
  q : String,
  b : String,
  g~ : String = "G",
) -> String {
  let start = @logic.body_pre(p, "args", values(Array::make(17, z)))
  let end = @logic.body_post(q)
  "(∀ args : List[Value], sl_total_g(" +
  g +
  ",fs,tabs,inst," +
  end +
  "," +
  start +
  ",se_step_entry_code," +
  end +
  ",[" +
  end +
  "]," +
  b +
  "))"
}

///|
let se_fpre : String = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : " +
  heap +
  ") => "

///|
fn se_forward_total() -> Unit raise {
  let vars = "∀ G : " +
    @logic.specs_ty +
    ", " +
    mod_vars +
    step_regs.map(v => "∀ " + v + " : Word[32], ").join("") +
    "∀ fp : " +
    rty +
    ", ∀ Q : " +
    @logic.fprop +
    ", "
  let reg = values(step_regs)
  let p = "(" + se_fpre + "args == " + reg + " && (fp : " + rty + ")(gs,ms,h))"
  let q = "(Q : " + @logic.fprop + ")"
  let g = "(G : " + @logic.specs_ty + ")"
  let end = @logic.body_post("Q")
  let pre = @logic.body_pre(p, "args", "NIL")
  let from = @logic.call_pre(p, "NIL", reg)
  let until = @logic.call_post("Q", "NIL", reg)
  let skeleton = vars +
    "∀ args : List[Value], sl_triple_g(G,fs,tabs,inst," +
    end +
    ","
  let finish = ",[" + end + "])"
  let list = @lists.mk_list(
    @list.List(ops(as_export(validation_contract()))[:9].to_owned()),
    @kernel.type_of(tm("Drop")),
  )
  let raw = tm(skeleton + pre + ",(loads : List[B_e])," + from + finish)
  let load = @kernel.vsubst(
    @list.List([(list, tm("(loads : List[B_e])"))]),
    raw,
  )
  let first = @logic.sym_prove_term("se_export_load", load, [], [])
  let last = @logic.sym_prove(
    "se_export_return",
    skeleton + until + ",NIL," + end + finish,
    [],
    [],
  )
  let goal = vars +
    "∀ b : Num, " +
    se_table_ok +
    " && se_natives(inst,fs) && " +
    se_ret_arity +
    " && " +
    se_native_total(p, q, "b") +
    " → (∀ rp : " +
    @logic.sassn +
    ", ∀ labs : List[" +
    @logic.sassn +
    "], ∀ vs0 : List[Value], ∀ lc0 : List[Value], " +
    "sl_total_g(G,fs,tabs,inst,rp," +
    @logic.call_pre(p, "vs0", "lc0") +
    ",[Call(24)]," +
    @logic.call_post("Q", "vs0", "lc0") +
    ",labs,4+(9+(4+b))))"
  let _ = lemma(
    "se_forward_total",
    goal,
    seq([
      gen,
      @tactics.disch_then(h => {
        let xs = se_fields(h)
        let rows = se_fields(
          @simp.pure_rewrite_rule(ths([thm("se_natives")]))(xs[1]),
        )
        let invoke = (index : Int32, proof : @kernel.Thm) => {
          let row = rows[index]
          let rhs = parts(@equal.rhs(@kernel.concl(row)))
          let ts = parts(rhs[1]) + [rhs[2], rhs[3]]
          let cost = @kernel.rand(@basics.dest_forall(@kernel.concl(proof)).1)
          let zeros = if index == 26 {
            validation_contract().zeros()
          } else {
            "NIL"
          }
          let params = ([g] + mod_args + [index.to_string(), p, q]).map(tm) +
            ts +
            [tm("(" + zeros + " : List[Value])"), cost]
          let apply = @bool.ispecl(@list.List(params), thm("se_invoke_total"))
          let extract = @bool.conjuncts_rule(
            @kernel.assume_rule(@basics.dest_imp(@kernel.concl(apply)).0),
          ).to_array()
          let zero = @tactics.prove(@kernel.concl(extract[2]), zeros_tac())
          let arity = @tactics.prove(
            @kernel.concl(extract[3]),
            seq([@logic.beta_goal(), arity_tac()]),
          )
          se_accept(normal(apply), [
            xs[0],
            row,
            zero,
            normal(arity),
            xs[2],
            normal(proof),
          ])
        }
        let call = normal(
          se_spec_at(invoke(26, xs[3]), [
            end.replace_all(old="Q(", new=q + "("),
            "[" + end.replace_all(old="Q(", new=q + "(") + "]",
            "(NIL : List[Value])",
            reg,
          ]),
        )
        let (safe, term) = @bool.conj_pair(
          @simp.pure_rewrite_rule(ths([thm("sl_total_g")]))(call),
        )
        let elem = (t : @kernel.Thm) => {
          let a = normal(@bool.spec_all(t))
          Piece::{ safe: a, term: @logic.term_of_bound(xs[0], a), }
        }
        let run = elem(first).join_with(
          Piece::{ safe, term, }.join_with(elem(last), xs[0]),
          xs[0],
        )
        let total = @logic.total_g(run.safe, run.term)
        let body = @simp.pure_rewrite_rule(
          ths([@equal.sym(thm("se_step_code"))]),
        )(total)
        let proof = @bool.gen(tm("(args : List[Value])"), body)
        let conv = @equal.conv_rule(se_beta(), invoke(24, proof))
        seq([
          @logic.beta_goal(),
          @tactics.accept_tac(
            @simp.pure_rewrite_rule(ths([arith("∀ b : Num, b+0 == b")]))(conv),
          ),
        ])
      }),
    ]),
    kind="theorem",
    doc="Transport any total step_entry contract with the expected arity through the nine argument loads and two direct calls. The overhead is seventeen reductions.",
  )
}
