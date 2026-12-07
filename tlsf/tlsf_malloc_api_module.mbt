// Discharge both phase-specific proofs behind a single, model-independent API.

///|
fn malloc_api_native(full : Bool) -> String {
  if full {
    return malloc_full_native()
  }
  "EL(sfunc_ind((inst : Inst),(try_idx : Num)),(fs : List[Cl])) == Func_native((inst : Inst),Tf([T_num(T_i32)],[T_num(T_i32)]),[" +
  Array::make(4, "T_num(T_i32)").join(",") +
  "],tlsf_try_malloc_code((d : \{w32}),(initialize_idx : Num),(page_idx : Num),(take_idx : Num)))"
}

///|
fn malloc_api_natives(full : Bool) -> String raise {
  "(" +
  (if full { malloc_full_natives() } else { malloc_helper_natives() }) +
  ") && " +
  malloc_api_native(full) +
  " && " +
  malloc_start_initialize_native()
}

///|
fn malloc_api_post_ent(full : Bool, cold : Bool) -> @tactics.Tactic raise {
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    beta_goal(),
    @decl.rewrite_tac(ths([@lists.thm("APPEND")])),
    @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
    subst_vars(),
    @decl.asm_rewrite_tac(ths([])),
    g => {
      let name = "tlsf_" +
        (if full { "full" } else { "try" }) +
        "_malloc_api_post"
      guard args_of(g.1, name, 9) is Some(args) else {
        return @tactics.no_tac(g)
      }
      let sourceargs = (if cold {
          [
            "(d : \{w32})",
            "(lim : Num)",
            "(n : \{w32})",
            "(before : \{heap})",
            "(fp : \{rty})",
          ]
        } else {
          block_model_args() +
          ["(n : \{w32})", "(before : \{heap})", "(fp : \{rty})"]
        }) +
        args[5:].to_owned().map(show)
      free_apply(
        inst(
          thm(
            "tlsf_" +
            (if full { "full" } else { "try" }) +
            "_malloc_api_" +
            (if cold { "startup" } else { "ready" }) +
            "_post",
          ),
          sourceargs,
        ),
      )(g)
    },
  ])
}

///|
fn malloc_api_vc() -> @tactics.Tactic raise {
  startup_vc(extra=[
    thm("tlsf_malloc_api_abort"),
    thm("tlsf_malloc_start_abort"),
  ])
}

///|
fn prove_tlsf_malloc_api_modules() -> Unit raise {
  let a = block_model_args()
  let n = "(n : \{w32})"
  let caller = "(caller : List[Value])"
  let r = "tlsf_malloc_ro(" +
    (a + ["(before : \{heap})", "(fp : \{rty})"]).join(",") +
    ")"
  for full in [false, true] {
    let name = if full { "full" } else { "try" }
    let idx = "(" + name + "_idx : Num)"
    let vars = malloc_start_vars() +
      [(name + "_idx", "Num"), ("caller", "List[Value]")]
    let modelvars = vars + page_model_variables()[2:].to_owned()
    let oldreadyvars = if full {
      malloc_entry_variables() +
      [("full_idx", "Num")] +
      page_model_variables() +
      [("n", w32), ("before", heap), ("fp", rty), ("caller", "List[Value]")]
    } else {
      malloc_entry_variables() +
      [("d", w32), ("try_idx", "Num")] +
      page_model_variables().filter(x => x.0 != "d") +
      [
        ("n", w32),
        ("before", heap),
        ("fp", rty),
        ("vs0", "List[Value]"),
        ("lc0", "List[Value]"),
      ]
    }
    let ready = inst(
      thm("tlsf_" + name + "_malloc_all"),
      oldreadyvars.map(x => {
        if x.0 == "vs0" {
          "(NIL : List[Value])"
        } else if x.0 == "lc0" {
          caller
        } else {
          "(" + x.0 + " : " + x.1 + ")"
        }
      }),
    )
    let cold = inst(
      thm("tlsf_" + name + "_malloc_start_all"),
      vars.map(x => "(" + x.0 + " : " + x.1 + ")"),
    )
    for startup in [false, true] {
      let source = if startup { cold } else { ready }
      let _ = startup_lemma(
        "tlsf_" +
        name +
        "_malloc_api_" +
        (if startup { "startup" } else { "ready" }) +
        "_call",
        page_quantify(if startup { vars } else { modelvars }) +
        "val(" +
        n +
        ") <= 4160749568 && " +
        (if startup {
          "tlsf_initialize_valid((d : \{w32}),(lim : Num)) && "
        } else {
          ""
        }) +
        malloc_api_natives(full) +
        " → sl_abort_m(" +
        startup_env() +
        ",st([" +
        malloc_i(n) +
        "]," +
        caller +
        "," +
        (if startup { malloc_start_saved() } else { r }) +
        "),[Call(" +
        idx +
        ")]," +
        malloc_api_call_post(full, caller) +
        "," +
        malloc_api_abort() +
        ")",
        seq([
          @tactics.repeat_tac(@tactics.gen_tac),
          @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
          initialize_abort_conseq(
            source,
            if startup {
              same_tac()
            } else {
              ent_tac(
                [
                  thm("tlsf_try_malloc_pre"),
                  thm("tlsf_malloc_ro"),
                  @lists.thm("APPEND"),
                ],
                [],
              )
            },
            malloc_api_post_ent(full, startup),
            on_abort=malloc_api_vc(),
          ),
        ]),
      )
    }
    let _ = startup_lemma(
      "tlsf_" + name + "_malloc_api_all",
      page_quantify(vars) +
      malloc_api_natives(full) +
      " → sl_abort_m(" +
      startup_env() +
      "," +
      malloc_api_call_pre(caller) +
      ",[Call(" +
      idx +
      ")]," +
      malloc_api_call_post(full, caller) +
      "," +
      malloc_api_abort() +
      ")",
      seq([
        @tactics.repeat_tac(@tactics.gen_tac),
        @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
        @decl.pure_rewrite_tac(
          ths([
            thm("tlsf_malloc_api_pre"),
            thm("tlsf_malloc_api_heap"),
            thm("tlsf_malloc_api_ready"),
          ]),
        ),
        @logic.abort_sym_tac(
          [
            @decl.rewrite_rule(ths([thm("tlsf_malloc_ro")]))(
              thm("tlsf_" + name + "_malloc_api_ready_call"),
            ),
            thm("tlsf_" + name + "_malloc_api_startup_call"),
          ],
          malloc_api_vc(),
        ),
      ]),
    )
  }
}
