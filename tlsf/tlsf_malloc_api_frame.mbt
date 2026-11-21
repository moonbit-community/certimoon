// Extract byte preservation from the arbitrary original client frame, including
// growth and both kinds of abort. The frame is evaluated at the old limit.

///|
fn malloc_api_frame_close() -> @tactics.Tactic {
  g => {
    guard args_of(g.1, "tlsf_malloc_api_frame", 4) is Some([lim, fp, gs, h]) else {
      return @tactics.no_tac(g)
    }
    let client = @basics.list_mk_comb(fp, @list.List([gs, lim]))
    for (_, th) in g.0 {
      if args_of(@kernel.concl(th), "star", 3) is Some([a, b, hh]) && hh == h {
        let factors = malloc_star_factors(a) + malloc_star_factors(b)
        if !factors.contains(client) {
          continue
        }
        let rest = small_star(factors.filter(x => x != client).map(show))
        return seq([
          @simp.rewrite_tac(ths([thm("tlsf_malloc_api_frame")])),
          @tactics.exists_tac(tm(rest)),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths(malloc_ac()))),
          @simp.asm_rewrite_tac(ths(malloc_ac())),
        ])(g)
      }
    }
    @tactics.no_tac(g)
  }
}

///|
fn prove_tlsf_malloc_api_frame() -> Unit raise {
  let hp = "(lim : Num),(fp : \{rty}),(gs : List[Value]),(h : \{heap})"
  let frame = "tlsf_malloc_api_frame(" + hp + ")"
  def(
    "tlsf_malloc_api_frame",
    frame + " == (∃ rest : \{hprop}, star(rest,fp(gs,lim),h))",
  )
  let point = [("gs", "List[Value]"), ("ms", "Num"), ("h", heap)]
  let vars = [
      ("d", w32),
      ("n", w32),
      ("lim", "Num"),
      ("before", heap),
      ("fp", rty),
    ] +
    point
  for
    (name, source, defs) in [
      (
        "heap",
        malloc_api_heap() + "(gs,ms,h)",
        [
          "tlsf_malloc_api_heap", "tlsf_malloc_api_ready", "tlsf_initialize_saved",
        ],
      ),
      (
        "result",
        "tlsf_malloc_result((d : \{w32}),(n : \{w32}),(lim : Num),(fp : \{rty}),(ptr : \{w32}),gs,ms,h)",
        ["tlsf_malloc_result"],
      ),
      (
        "state",
        "tlsf_malloc_state((d : \{w32}),(lim : Num),(fp : \{rty}),gs,ms,h)",
        ["tlsf_malloc_state"],
      ),
      (
        "abort",
        malloc_api_abort() + "((vs : List[Value]),(lc : List[Value]),gs,ms,h)",
        [
          "tlsf_malloc_api_abort", "tlsf_malloc_start_abort", "tlsf_initialize_abort",
          "tlsf_malloc_state",
        ],
      ),
    ] {
    let extra = if name == "result" {
      [("ptr", w32)]
    } else if name == "abort" {
      [("vs", "List[Value]"), ("lc", "List[Value]")]
    } else {
      []
    }
    let _ = startup_lemma(
      "tlsf_malloc_api_" + name + "_frame",
      page_quantify(vars + extra) + source + " → " + frame,
      seq([
        @tactics.repeat_tac(@tactics.gen_tac),
        @simp.rewrite_tac(ths(defs.map(thm))),
        @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
        subst_vars(),
        free_at(
          "API " + name + " client frame",
          solve(malloc_api_frame_close()),
        ),
      ]),
    )
  }
  for full in [false, true] {
    let name = "tlsf_" +
      (if full { "full" } else { "try" }) +
      "_malloc_api_post"
    let _ = startup_lemma(
      name + "_frame",
      page_quantify(vars + [("vs", "List[Value]")]) +
      malloc_api_post(full) +
      "(vs,gs,ms,h) → " +
      frame,
      seq([
        @tactics.repeat_tac(@tactics.gen_tac),
        @simp.rewrite_tac(ths([thm(name)])),
        @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
        @tactics.first_assum(th => {
          let head = head_name(@kernel.concl(th))
          let source = if head == "tlsf_malloc_api_heap" {
            "heap"
          } else if head == "tlsf_malloc_result" {
            "result"
          } else if head == "tlsf_malloc_state" {
            "state"
          } else {
            return @tactics.no_tac
          }
          @tactics.accept_tac(
            @drule.match_mp(
              @bool.spec_all(thm("tlsf_malloc_api_" + source + "_frame")),
            )(th),
          )
        }),
      ]),
    )
  }
  let client = "(gs0 : List[Value]) => (ms0 : Num) => star(pts((a : Num),(bs : List[Word[8]])),(client : \{rty})(gs0,ms0))"
  let _ = startup_lemma(
    "tlsf_malloc_api_client_byte",
    page_quantify([
      ("lim", "Num"),
      ("client", rty),
      ("gs", "List[Value]"),
      ("h", heap),
      ("a", "Num"),
      ("bs", "List[Word[8]]"),
      ("x", "Num"),
    ]) +
    "tlsf_malloc_api_frame((lim : Num)," +
    client +
    ",(gs : List[Value]),(h : \{heap})) && a <= (x : Num) && x < a + LENGTH(bs) → h(x) == SOME(EL(x-a,bs))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("tlsf_malloc_api_frame")])),
      beta_goal(),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      free_apply(
        inst(thm("pts_at"), [
          "(a : Num)",
          "(bs : List[Word[8]])",
          "star((rest : \{hprop}),(client : \{rty})((gs : List[Value]),(lim : Num)))",
          "(h : \{heap})",
          "(x : Num)",
        ]),
      ),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths(malloc_ac()))),
      @simp.asm_rewrite_tac(ths(malloc_ac())),
    ]),
  )
}

///|
fn prove_tlsf_malloc_api_bytes() -> Unit raise {
  let client = "(gs0 : List[Value]) => (ms0 : Num) => star(pts((a : Num),(bs : List[Word[8]])),(client : \{rty})(gs0,ms0))"
  let vars = [
    ("d", w32),
    ("n", w32),
    ("lim", "Num"),
    ("before", heap),
    ("client", rty),
    ("vs", "List[Value]"),
    ("lc", "List[Value]"),
    ("gs", "List[Value]"),
    ("ms", "Num"),
    ("h", heap),
    ("a", "Num"),
    ("bs", "List[Word[8]]"),
    ("x", "Num"),
  ]
  let args = [
    "(d : \{w32})",
    "(n : \{w32})",
    "(lim : Num)",
    "(before : \{heap})",
    client,
  ].join(",")
  let abortargs = ["(d : \{w32})", "(lim : Num)", "(before : \{heap})", client].join(
    ",",
  )
  let _ = startup_lemma(
    "tlsf_malloc_api_preserves_client_byte",
    page_quantify(vars) +
    "(tlsf_try_malloc_api_post(" +
    args +
    ")(vs,gs,ms,h) || tlsf_full_malloc_api_post(" +
    args +
    ")(vs,gs,ms,h) || tlsf_malloc_api_abort(" +
    abortargs +
    ")(vs,lc,gs,ms,h)) && a <= x && x < a + LENGTH(bs) → h(x) == SOME(EL(x-a,bs))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.first_assum(th => {
        let head = head_name(@kernel.concl(th))
        let name = if head == "tlsf_try_malloc_api_post" ||
          head == "tlsf_full_malloc_api_post" {
          head + "_frame"
        } else if head == "tlsf_malloc_api_abort" {
          "tlsf_malloc_api_abort_frame"
        } else {
          return @tactics.no_tac
        }
        @tactics.assume_tac(@drule.match_mp(@bool.spec_all(thm(name)))(th))
      }),
      free_apply(
        inst(thm("tlsf_malloc_api_client_byte"), [
          "(lim : Num)",
          "(client : \{rty})",
          "(gs : List[Value])",
          "(h : \{heap})",
          "(a : Num)",
          "(bs : List[Word[8]])",
          "(x : Num)",
        ]),
      ),
    ]),
  )
}
