///|
fn zeros_tac() -> @tactics.Tactic raise {
  let zeros = ths([
    @wasm.thm("n_zeros"),
    @lists.thm("MAP"),
    @wasm.thm("bitzero"),
    @wasm.thm("bitzero_num"),
    @wasm.thm("bitzero_vec"),
    @wasm.thm("zero_v128"),
    @wasm.thm("those"),
    @wasm.thm("map_option"),
  ])

  seq([
    @simp.rewrite_tac(zeros),
    @tactics.repeat_tac(
      seq([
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
fn arity_tac() -> @tactics.Tactic raise {
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(ths([])),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.asm_rewrite_tac(ths([@lists.thm("LENGTH")])),
  ])
}

///|
fn sd_beta() -> @equal.Conv {
  @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
}

///|
priv struct Piece {
  safe : @kernel.Thm
  term : @kernel.Thm
}

///|
fn normal(proof : @kernel.Thm) -> @kernel.Thm raise {
  @equal.conv_rule(sd_beta(), proof)
}

///|
fn Piece::join_with(a : Piece, b : Piece, ok : @kernel.Thm) -> Piece raise {
  let raw = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a.safe, b.safe))
  let app = @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))
  let safe = @equal.conv_rule(
    @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(app))),
    raw,
  )
  { safe, term: @logic.term_seq(ok, a.safe, a.term, b.term), }
}

///|
fn sd_spec_at(t : @kernel.Thm, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), t)
}

///|
let sd_table_ok : String = "(∀ n : Num, specs_ok(n,G,fs,tabs,inst))"

///|
let sd_ret_arity : String = "(∀ vs : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : " +
  heap +
  ", Q(vs,gs,ms,h) → LENGTH(vs) == LENGTH([T_num(T_i32)]))"

///|
fn sd_native_total(p : String, q : String, b : String, index : Int32) -> String {
  let start = @logic.body_pre(
    p,
    "args",
    values(
      Array::make(decoder_manifest.functions[index].locals.length(), "word(0)"),
    ),
  )
  let end = @logic.body_post(q)
  "(∀ args : List[Value], sl_total_g(" +
  "G" +
  ",fs,tabs,inst," +
  end +
  "," +
  start +
  "," +
  code(roles[index]) +
  "," +
  end +
  ",[" +
  end +
  "]," +
  b +
  "))"
}

///|
let sd_fpre : String = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : " +
  heap +
  ") => "

///|
fn forward_total(
  entry : Int32,
  target : Int32,
  regs : Array[String],
  args : Array[String],
) -> Unit raise {
  let name = "sd_" + roles[entry]
  let count = args.length()
  let vars = "∀ G : " +
    @logic.specs_ty +
    ", " +
    mod_vars +
    regs.map(v => "∀ " + v + " : Word[32], ").join("") +
    "∀ fp : " +
    rty +
    ", ∀ Q : " +
    @logic.fprop +
    ", "
  let reg = values(regs)
  let p = "(" + sd_fpre + "args == " + reg + " && (fp : " + rty + ")(gs,ms,h))"
  let inner = "(" +
    sd_fpre +
    "args == " +
    values(args) +
    " && (fp : " +
    rty +
    ")(gs,ms,h))"
  let q = "(Q : " + @logic.fprop + ")"
  let g = "(G : " + @logic.specs_ty + ")"
  let end = @logic.body_post("Q")
  let pre = @logic.body_pre(p, "args", "NIL")
  let from = @logic.call_pre(inner, "NIL", reg)
  let until = @logic.call_post("Q", "NIL", reg)
  let skeleton = vars +
    "∀ args : List[Value], sl_triple_g(G,fs,tabs,inst," +
    end +
    ","
  let finish = ",[" + end + "])"
  let list = @lists.mk_list(
    @list.List(
      @basics.dest_list(@equal.rhs(@kernel.concl(thm(code(roles[entry]))))).to_array()[:count].to_owned(),
    ),
    @kernel.type_of(tm("Drop")),
  )
  let raw = tm(skeleton + pre + ",(loads : List[B_e])," + from + finish)
  let load = @kernel.vsubst(
    @list.List([(list, tm("(loads : List[B_e])"))]),
    raw,
  )
  let first = @logic.sym_prove_term(name + "_load", load, [], [])
  let last = @logic.sym_prove(
    name + "_return",
    skeleton + until + ",NIL," + end + finish,
    [],
    [],
  )
  let goal = vars +
    "∀ b : Num, " +
    sd_table_ok +
    " && sd_natives(inst,fs) && " +
    sd_ret_arity +
    " && " +
    sd_native_total(inner, q, "b", target) +
    " → (∀ rp : " +
    @logic.sassn +
    ", ∀ labs : List[" +
    @logic.sassn +
    "], ∀ vs0 : List[Value], ∀ lc0 : List[Value], " +
    "sl_total_g(G,fs,tabs,inst,rp," +
    @logic.call_pre(p, "vs0", "lc0") +
    ",[Call(" +
    entry.to_string() +
    ")]," +
    @logic.call_post("Q", "vs0", "lc0") +
    ",labs,4+(" +
    count.to_string() +
    "+(4+b))))"
  let _ = lemma(
    name + "_forward_total",
    goal,
    seq([
      gen,
      @tactics.disch_then(h => {
        let xs = sd_fields(h)
        let rows = sd_fields(
          @simp.pure_rewrite_rule(ths([thm("sd_natives")]))(xs[1]),
        )
        let invoke = (index : Int32, proof : @kernel.Thm) => {
          let row = rows[index]
          let rhs = parts(@equal.rhs(@kernel.concl(row)))
          let ts = parts(rhs[1]) + [rhs[2], rhs[3]]
          let cost = @kernel.rand(@basics.dest_forall(@kernel.concl(proof)).1)
          let zeros = if index == target {
            values(
              Array::make(
                decoder_manifest.functions[index].locals.length(),
                "word(0)",
              ),
            )
          } else {
            "NIL"
          }
          let params = ([g] +
            mod_args +
            [index.to_string(), if index == target { inner } else { p }, q]).map(
              tm,
            ) +
            ts +
            [tm("(" + zeros + " : List[Value])"), cost]
          let apply = @bool.ispecl(@list.List(params), thm("sd_invoke_total"))
          let extract = @bool.conjuncts_rule(
            @kernel.assume_rule(@basics.dest_imp(@kernel.concl(apply)).0),
          ).to_array()
          let zero = @tactics.prove(@kernel.concl(extract[2]), zeros_tac())
          let arity = @tactics.prove(
            @kernel.concl(extract[3]),
            seq([@logic.beta_goal(), arity_tac()]),
          )
          sd_accept(normal(apply), [
            xs[0],
            row,
            zero,
            normal(arity),
            xs[2],
            normal(proof),
          ])
        }
        let call = normal(
          sd_spec_at(invoke(target, xs[3]), [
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
          ths([@equal.sym(thm(code(roles[entry])))]),
        )(total)
        let proof = @bool.gen(tm("(args : List[Value])"), body)
        let conv = @equal.conv_rule(sd_beta(), invoke(entry, proof))
        seq([
          @logic.beta_goal(),
          @tactics.accept_tac(
            @simp.pure_rewrite_rule(ths([arith("∀ b : Num, b+0 == b")]))(conv),
          ),
        ])
      }),
    ]),
    kind="theorem",
    doc="Lift a total native body contract through the extracted argument loads and both direct calls.",
  )
}
