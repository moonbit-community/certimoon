// The exported malloc is the shipped two-instruction delegation to full_malloc.

///|
fn public_malloc_native() -> String {
  "EL(sfunc_ind((inst : Inst),(malloc_idx : Num)),(fs : List[Cl])) == Func_native((inst : Inst),Tf([T_num(T_i32)],[T_num(T_i32)]),NIL,tlsf_public_malloc_code((full_idx : Num)))"
}

///|
fn malloc_api_run(name : String, vars : Array[(String, String)]) -> Unit raise {
  let source = inst(
    thm(name + "_all"),
    vars.map(x => "(" + x.0 + " : " + x.1 + ")"),
  )
  let (needs, triple) = @basics.dest_imp(@kernel.concl(source))
  let a = args_of(triple, "sl_abort_m", 7).unwrap()
  let runvars = [
    ("fr", hprop),
    ("s", "Wstore"),
    ("f", "Wframe"),
    ("vs", "List[Value]"),
    ("s2", "Wstore"),
    ("f2", "Wframe"),
    ("es2", "List[Einstr]"),
  ]
  let adequate = @bool.ispecl(
    @list.List(a + runvars.map(x => tm("(" + x.0 + " : " + x.1 + ")"))),
    thm("sl_abort_m_adequate"),
  )
  let (need, result) = @basics.dest_imp(@kernel.concl(adequate))
  let prem = ([needs] + @basics.conjuncts(need).to_array()[1:].to_owned())
    .map(x => "(" + show(x) + ")")
    .join(" && ")
  let _ = startup_lemma(
    name + "_run",
    page_quantify(vars + runvars) + prem + " → " + show(result),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(adequate),
      @simp.asm_rewrite_tac(ths([])),
      free_apply(source),
    ]),
  )
}

///|
fn prove_tlsf_public_malloc() -> Unit raise {
  let _ = program(
    "tlsf_public_malloc_code",
    "[Local_get(0),Call((full_idx : Num))]",
    params=["(full_idx : Num)"],
  )
  let n = "(n : \{w32})"
  let caller = "(caller : List[Value])"
  let locals = "[" + malloc_i(n) + "]"
  let vars = malloc_start_vars() + [("full_idx", "Num")]
  let code = "tlsf_public_malloc_code((full_idx : Num))"
  let bound = "val(" + n + ") <= 4160749568"
  let cond = bound + " && " + malloc_api_natives(true)
  let post = body_post(malloc_api_post(true))
  let delegate = startup_lemma(
    "tlsf_public_malloc_delegate",
    page_quantify(vars + [("caller", "List[Value]")]) +
    cond +
    " → sl_abort_m(" +
    startup_env() +
    ",st(" +
    locals +
    "," +
    caller +
    "," +
    malloc_api_heap() +
    "),[Call((full_idx : Num))]," +
    post +
    "," +
    malloc_api_abort() +
    ")",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      initialize_abort_conseq(
        inst(
          thm("tlsf_full_malloc_api_all"),
          (vars + [("caller", "List[Value]")]).map(x => {
            "(" + x.0 + " : " + x.1 + ")"
          }),
        ),
        startup_vc(extra=[thm("tlsf_malloc_api_pre")]),
        malloc_api_vc(),
      ),
    ]),
  )
  let _ = startup_lemma(
    "tlsf_public_malloc_body",
    page_quantify(vars) +
    cond +
    " → sl_abort_m(" +
    startup_env() +
    ",st(NIL," +
    locals +
    "," +
    malloc_api_heap() +
    ")," +
    code +
    "," +
    post +
    "," +
    malloc_api_abort() +
    ")",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @logic.abort_sym_tac(
        [
          inst(
            delegate,
            vars.map(x => "(" + x.0 + " : " + x.1 + ")") + [locals],
          ),
        ],
        malloc_api_vc(),
      ),
    ]),
  )
  let allvars = vars + [("malloc_idx", "Num"), ("caller", "List[Value]")]
  let bounded = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    bound +
    " && " +
    malloc_api_heap() +
    "(gs,ms,h)"
  let abort_r = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    malloc_api_abort() +
    "(NIL,NIL,gs,ms,h)"
  let rule = inst(thm("sl_abort_call_value_m"), [
    "(fs : List[Cl])",
    "(tabs : List[(Tab_t,List[V_ref])])",
    "(inst : Inst)",
    malloc_i(n),
    "(malloc_idx : Num)",
    "(NIL : List[Valtype])",
    code,
    "(NIL : List[Value])",
    caller,
    bounded,
    malloc_api_post(true),
    abort_r,
  ])
  let normalize = [
    thm("tlsf_malloc_api_abort"),
    thm("tlsf_malloc_start_abort"),
    thm("tlsf_initialize_abort"),
    @class.thm("ETA_AX"),
  ]
  let _ = startup_lemma(
    "tlsf_public_malloc_all",
    page_quantify(allvars) +
    malloc_api_natives(true) +
    " && " +
    public_malloc_native() +
    " → sl_abort_m(" +
    startup_env() +
    "," +
    malloc_api_call_pre(caller) +
    ",[Call((malloc_idx : Num))]," +
    malloc_api_call_post(true, caller) +
    "," +
    malloc_api_abort() +
    ")",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_abort_pre_m")),
      @tactics.exists_tac(
        tm("st(" + locals + "," + caller + "," + bounded + ")"),
      ),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          startup_vc(extra=[thm("tlsf_malloc_api_pre")]),
          seq([
            @simp.pure_rewrite_tac(ths(normalize)),
            beta_goal(),
            @tactics.match_mp_tac(
              @equal.beta_rule(@simp.pure_rewrite_rule(ths(normalize))(rule)),
            ),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(@simp.asm_rewrite_tac(ths([]))),
                solve(
                  @simp.rewrite_tac(
                    ths([
                      @wasm.thm("n_zeros"),
                      @wasm.thm("map_option"),
                      @lists.thm("MAP"),
                      @wasm.thm("those"),
                    ]),
                  ),
                ),
                solve(
                  seq([
                    @tactics.match_mp_tac(thm("sl_abort_pre_m")),
                    @tactics.exists_tac(
                      tm(
                        "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
                        bound +
                        " && st(NIL," +
                        locals +
                        "," +
                        malloc_api_heap() +
                        ")(vs,lc,gs,ms,h)",
                      ),
                    ),
                    @tactics.thenl(
                      @tactics.conj_tac,
                      @list.List([
                        malloc_api_vc(),
                        seq([
                          @tactics.match_mp_tac(thm("sl_abort_pure_m")),
                          @tactics.disch_tac,
                          free_apply(
                            @equal.beta_rule(
                              @simp.pure_rewrite_rule(ths(normalize))(
                                thm("tlsf_public_malloc_body"),
                              ),
                            ),
                          ),
                        ]),
                      ]),
                    ),
                  ]),
                ),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  malloc_api_run("tlsf_public_malloc", allvars)
  for full in [false, true] {
    let name = if full { "full" } else { "try" }
    malloc_api_run(
      "tlsf_" + name + "_malloc_api",
      malloc_start_vars() + [(name + "_idx", "Num"), ("caller", "List[Value]")],
    )
  }
}
