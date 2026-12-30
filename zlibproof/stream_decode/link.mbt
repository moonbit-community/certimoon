// Function contracts are indexed by the original Wasm slots. The two
// predicates in each row quantify over the same ghost arguments. A row
// becomes usable at all step indices only after proving its native body.

///|
priv struct Contract {
  name : String
  index : Int32
  vars : Array[String]
  pre : String
  post : String
}

///|
fn Contract::bind(f : Contract) -> String {
  f.vars.map(v => "∀ \{v}, ").join("")
}

///|
fn Contract::terms(f : Contract) -> Array[String] {
  f.vars.map(v => "(\{v})")
}

///|
fn Contract::zeros(f : Contract) -> String {
  let locals = decoder_manifest.functions[f.index].locals
  if locals.is_empty() {
    return "NIL"
  }
  let items = locals.map(t => {
    if t == "i32" {
      "V_num(ConstInt32((word(0) : Word[32])))"
    } else {
      "V_vec(ConstVec128(mk_v128((word(0) : Word[128]))))"
    }
  })
  "[" + items.join(",") + "]"
}

///|
fn Contract::goal(f : Contract) -> String {
  let pre = @logic.body_pre("(\{f.pre})", "args", f.zeros())
  let post = @logic.body_post("(\{f.post})")
  mod_vars +
  f.bind() +
  "∀ args : List[Value], sl_triple_g(sd_spec(inst),fs,tabs,inst,\{post},\{pre}," +
  code(roles[f.index]) +
  ",\{post},[\{post}])"
}

///|
fn exact_contract(
  index : Int32,
  words : Array[String],
  extra : Array[String],
  params : Array[String],
  ret : Array[String],
  pre : String,
  post : String,
  req~ : String = "true",
  ensures~ : String = "true",
  name~ : String = roles[index],
) -> Contract {
  let assertion = (args : Array[String], fact : String, mem : String) => {
    "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "args == \{values(args)} && (\{fact}) && (\{mem})(gs,ms,h)"
  }
  let vars = words.map(v => v + " : Word[32]") + extra + ["fp : " + rty]
  {
    name,
    index,
    vars,
    pre: assertion(params, req, pre),
    post: assertion(ret, ensures, post),
  }
}

///|
fn Contract::abbrev(f : Contract, which : String) -> String {
  "sd_" + f.name + "_" + which + "(" + f.terms().join(",") + ")"
}

///|
fn Contract::open_(f : Contract) -> Array[@kernel.Thm] {
  [thm("sd_" + f.name + "_pre"), thm("sd_" + f.name + "_post")]
}

///|
fn define_table(fs : Array[Contract]) -> Map[String, @kernel.Thm] raise {
  let props = "(inst : Inst),(a : Num),(P : \{@logic.fprop}),(Q : \{@logic.fprop})"
  let clauses = fs.map(f => {
    def("sd_" + f.name + "_pre", f.abbrev("pre") + " == (" + f.pre + ")")
    def("sd_" + f.name + "_post", f.abbrev("post") + " == (" + f.post + ")")
    let vars = f.vars.map(v => "∃ \{v}, ").join("")
    "(a == sfunc_ind(inst,\{f.index}) && (\{vars}P == \{f.abbrev("pre")} && Q == \{f.abbrev("post")}))"
  })
  def("sd_spec", "sd_spec(\{props}) == (" + clauses.join(" || ") + ")")
  let specs = Map([])
  for k, f in fs {
    let vars = f.vars.map(v => tm("(arg_" + v + ")"))
    let goal = "∀ inst : Inst, " +
      f.bind() +
      "sd_spec(inst,sfunc_ind(inst,\{f.index}),\{f.abbrev("pre")},\{f.abbrev("post")})"
    let named = lemma(
      "sd_" + f.name + "_member",
      goal,
      seq(
        [@tactics.gen_tac] +
        vars.map(v => @tactics.x_gen_tac(v)) +
        [@tactics.conv_tac(@simp.rewr_conv(thm("sd_spec")))] +
        Array::make(k, @tactics.disj2_tac) +
        (if k + 1 == fs.length() { [] } else { [@tactics.disj1_tac] }) +
        [
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([@tactics.refl_tac, @tactics.all_tac]),
          ),
        ] +
        vars.map(@tactics.exists_tac) +
        [@tactics.conj_tac, @tactics.refl_tac],
      ),
    )
    specs[f.name] = @simp.pure_rewrite_rule(ths(f.open_()))(named)
  }
  specs
}

///|
fn native_proof(f : Contract, body : @kernel.Thm) -> @tactics.Tactic raise {
  let args = "(args : List[Value])"
  let actual = @bool.ispecl(
    @list.List((mod_args + f.terms() + [args]).map(tm)),
    body,
  )
  let native = decoder_manifest.functions[f.index]
  let types = (ts : Array[String]) => {
    if ts.is_empty() {
      "(NIL : List[Valtype])"
    } else {
      "[" +
      ts
      .map(t => if t == "i32" { "T_num(T_i32)" } else { "T_vec(T_v128)" })
      .join(",") +
      "]"
    }
  }
  let witnesses = [
    types(native.params),
    types(native.results),
    types(native.locals),
    code(roles[f.index]),
    "(\{f.zeros()} : List[Value])",
  ]
  seq(
    [@logic.subst_vars(), @simp.pure_rewrite_tac(ths(f.open_()))] +
    witnesses.map(s => @tactics.exists_tac(tm(s))) +
    [
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
          @logic.solve(
            seq([
              @tactics.x_gen_tac(tm(args)),
              @logic.beta_goal(),
              @tactics.accept_tac(normal(actual)),
            ]),
          ),
          @logic.solve(zeros_tac()),
          @logic.solve(arity_tac()),
        ]),
      ),
    ],
  )
}

///|
fn link_table(
  fs : Array[Contract],
  bodies : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  assert_eq(fs.length(), bodies.length())
  // Initialization, both export forwarders, step_body, and raw_body are proved
  // at the outer layer (or via sd_module_specs).
  for i, native in decoder_manifest.functions {
    let linked = fs.iter().any(f => f.index == i)
    assert_eq(linked, i != 13 && i != 16 && i != 17 && i != 18 && i != 19, msg=roles[i])
    if linked {
      for j in native.callees {
        assert_true(fs.iter().any(f => f.index == j), msg=roles[j])
      }
    }
  }
  lemma(
    "sd_module_specs",
    mod_vars +
    "sd_natives(inst,fs) → (∀ n : Num, specs_ok(n,sd_spec(inst),fs,tabs,inst))",
    seq([
      gen,
      @tactics.disch_then(t => {
        @tactics.strip_assume_tac(
          @simp.pure_rewrite_rule(ths([thm("sd_natives")]))(t),
        )
      }),
      @tactics.match_mp_tac(thm("sl_funs_g")),
      gen,
      @simp.pure_rewrite_tac(ths([thm("sd_spec")])),
      @tactics.thenl(
        strip,
        @list.List(fs.mapi((k, f) => native_proof(f, bodies[k]))),
      ),
    ]),
    kind="theorem",
  )
}
