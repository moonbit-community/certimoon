///|
fn malloc_api_when_assumed(
  name : String,
  tac : @tactics.Tactic,
) -> @tactics.Tactic {
  g => {
    if g.0.to_array().any(x => head_name(@kernel.concl(x.1)) == name) {
      tac(g)
    } else {
      @tactics.all_tac(g)
    }
  }
}

// The same visible outcomes apply regardless of whether the call initialized
// metadata. A try failure is a consistent ready allocator; zero changes nothing.

///|
fn prove_tlsf_malloc_api_outcomes() -> Unit raise {
  let a = block_model_args()
  let point = [
    ("vs", "List[Value]"),
    ("gs", "List[Value]"),
    ("ms", "Num"),
    ("h", heap),
  ]
  let tail = [
    "(before : \{heap})",
    "(fp : \{rty})",
    "(gs : List[Value])",
    "(ms : Num)",
    "(h : \{heap})",
  ]
  for full in [false, true] {
    let name = if full { "full" } else { "try" }
    for cold in [false, true] {
      let vars = (if cold {
          [("d", w32), ("lim", "Num")]
        } else {
          page_model_variables()
        }) +
        [("n", w32), ("before", heap), ("fp", rty)] +
        point
      let oldname = "tlsf_" +
        name +
        "_malloc_" +
        (if cold { "start_post" } else { "post" })
      let oldargs = if cold {
        malloc_api_args()
      } else {
        a + ["(n : \{w32})", "(before : \{heap})", "(fp : \{rty})"]
      }
      let _ = startup_lemma(
        "tlsf_" +
        name +
        "_malloc_api_" +
        (if cold { "startup" } else { "ready" }) +
        "_post",
        page_quantify(vars) +
        (if cold {
          "tlsf_initialize_valid((d : \{w32}),(lim : Num)) && "
        } else {
          ""
        }) +
        oldname +
        "(" +
        oldargs.join(",") +
        ")(vs,gs,ms,h) → " +
        malloc_api_post(full) +
        "(vs,gs,ms,h)",
        seq([
          @tactics.repeat_tac(@tactics.gen_tac),
          @decl.rewrite_tac(ths([thm(oldname)])),
          @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
          if cold {
            malloc_api_when_assumed(
              "tlsf_initialize_post",
              free_have(
                "tlsf_malloc_state((d : \{w32}),(lim : Num),(fp : \{rty}),(gs : List[Value]),(ms : Num),(h : \{heap}))",
                free_apply(thm("tlsf_malloc_api_initialize_state")),
              ),
            )
          } else {
            malloc_api_when_assumed(
              "star",
              seq([
                @tactics.try_tac(
                  free_have(
                    "tlsf_malloc_api_ready((d : \{w32}),(lim : Num),(before : \{heap}),(fp : \{rty}),(gs : List[Value]),(ms : Num),(h : \{heap}))",
                    seq([
                      free_apply(
                        inst(thm("tlsf_malloc_api_ready_model"), a + tail),
                      ),
                      @decl.rewrite_tac(ths([thm("tlsf_malloc_ro")])),
                      subst_vars(),
                      @decl.asm_rewrite_tac(ths([])),
                    ]),
                  ),
                ),
                @tactics.try_tac(
                  free_have(
                    "tlsf_malloc_state((d : \{w32}),(lim : Num),(fp : \{rty}),(gs : List[Value]),(ms : Num),(h : \{heap}))",
                    seq([
                      free_apply(
                        inst(
                          thm("tlsf_malloc_frame_state"),
                          a +
                          [
                            "(lim : Num)",
                            "(fp : \{rty})",
                            "(gs : List[Value])",
                            "(ms : Num)",
                            "(h : \{heap})",
                          ],
                        ),
                      ),
                      subst_vars(),
                      @decl.asm_rewrite_tac(ths([@arith.thm("LE_REFL")])),
                    ]),
                  ),
                ),
              ]),
            )
          },
          subst_vars(),
          @decl.asm_rewrite_tac(
            ths([
              thm("tlsf_" + name + "_malloc_api_post"),
              thm("tlsf_malloc_api_heap"),
            ]),
          ),
          @tactics.try_tac(startup_meson(ths([]))),
        ]),
      )
    }
  }
}
