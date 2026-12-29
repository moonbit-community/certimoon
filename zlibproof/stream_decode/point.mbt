// An iteration has its own phase register, saved state image and current
// output prefix. The original allocation lengths and all framed buffers
// remain fixed throughout the call. Only the runtime state and destination
// payloads change. History before this call is existentially quantified.

///|
fn sd_point_rules() -> Unit raise {
  let state = sd_state
  let view = "(view : \{bs})"
  let chunk = "(chunk : \{bs})"
  let v = "(v : StreamDecState)"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let t = "(t : StreamDecState)"
  let n = word("n")
  let cap = word("cap")
  let eof = word("eof")
  let rank = "(rank : Num)"
  let args = [state, v, view, chunk, n, cap, eof]
  let at_ = (k : Int32) => "sd_at(\{view},\{k})"
  let ph = at_(12)
  let work = "sd_work(val(\{n}),val(\{cap}),\{at_(0)},\{at_(4)},\{at_(52)},\{ph},\{at_(108)})"
  let hist = "∃ seed : \{bs}, ∃ base : \{bs}, ∃ out : \{bs}, sd_account(view,v,x,y,t,seed,APPEND(base,x),out)"
  let active = "sd_running(view) && (\{hist})"
  let status = "if \{ph} == 10 { word(0) } else { word(4294967295) }"
  let terminal = "sd_valid(sd_write(view,32,\{status})) && dec_update(v,x,y,t) && dec_hold(t) == sd_at(view,48) && dec_width(t) == sd_at(view,52) && " +
    "((\{ph} == 10 && dec_complete(t)) || (\{ph} == 11 && (∀ z : \{bs}, dec_reject(t,z))))"
  def(
    "sd_point",
    "sd_point(\{(args+[x,y,t,rank]).join(",")}) == (" +
    "LENGTH(view) == LENGTH(state) && drop(40960,view) == drop(40960,state) && sd_at(view,20) == val(eof) && " +
    "sd_at(view,0) == LENGTH(x) && sd_at(view,4) == LENGTH(y) && LENGTH(x) <= val(n) && x == take(LENGTH(x),chunk) && LENGTH(y) <= val(cap) && " +
    "sd_at(view,40) == MOD(sd_at(state,40)+LENGTH(y),4294967296) && rank == \{work} && ((\{active}) || (\{terminal})) && sd_frame_same(state,view))",
  )
  let nil = "(NIL : \{bs})"
  let vars = "∀ state : \{bs}, ∀ v : StreamDecState, ∀ view : \{bs}, ∀ chunk : \{bs}, ∀ n : Word[32], ∀ cap : Word[32], ∀ eof : Word[32], "
  let point = "sd_point(\{(args+[nil,nil,v,work]).join(",")})"
  let started = "sd_started(\{state},\{v},\{view},\{eof})"
  let _ = lemma(
    "sd_started_point",
    vars + started + " → \{point} && \{work} <= 3*(8*val(n)+7+val(cap))+2",
    seq([
      rw([thm("sd_started")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "\{at_(0)} == 0 && \{at_(4)} == 0 && \{at_(52)} < 8",
        seq([
          @tactics.undisch_tac(
            tm(
              "sd_account(\{view},\{v},NIL,NIL,v,(seed : \{bs}),(c : \{bs}),(out : \{bs}))",
            ),
          ),
          rw([
            thm("sd_account"),
            thm("sd_residual"),
            thm("dec_exact"),
            @lists.thm("LENGTH"),
          ]),
          @tactics.disch_tac,
          @logic.split_conjs(),
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.mp_tac(at("sd_at_bound", [state, "40"])),
            @tactics.disch_tac,
            @simp.asm_simp_tac(
              ths([
                thm("sd_point"),
                @lists.thm("LENGTH"),
                @wasm.thm("take"),
                @arith.thm("ADD_CLAUSES"),
                @arith.thm("LE_0"),
                @arith.thm("MOD_LT"),
              ]),
            ),
            @tactics.disj1_tac,
            sd_witness(["(seed : \{bs})", "(c : \{bs})", "(out : \{bs})"]),
            arw([@lists.thm("APPEND_NIL")]),
          ]),
          seq([
            @tactics.match_mp_tac(thm("sd_step_rank_bound")),
            arw([@arith.thm("LE_0")]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn sd_family_params() -> Array[String] {
  [sd_state, "(v : StreamDecState)", "(chunk : \{bs})"] +
  sd_raw_regs.map(word) +
  ["(input : \{bs})", "(dst0 : \{bs})", "(ms0 : Num)", "(fp : \{rty})"]
}

///|
fn sd_family_rules() -> Unit raise {
  let regs = sd_dispatch_regs()
  let locals = sd_dispatch_locals()
  let view = "sd_write(\{sd_xs},12,\{regs[8]})"
  let rank = "(rank : Num)"
  let intro = ["xs", "x", "y"].map(x => "∃ \{x} : \{bs}, ").join("") +
    "∃ t : StreamDecState, " +
    locals.map(x => "∃ \{x} : Word[32], ").join("")
  let storage = sd_raw_cells(sd_xs, "(NIL : \{bs})")
  let original = region(storage).replace_all(
    old="(fp : \{rty})",
    new="(" + sd_raw_frame + ")",
  )
  let live_mem = region(sd_raw_cells(sd_xs, "(y : \{bs})")).replace_all(
    old="(fp : \{rty})",
    new="(" + sd_raw_frame + ")",
  )
  let point = "sd_point(state,v,\{view},chunk,n,cap,eof,x,y,t,rank)"
  let frame = "st(NIL,\{values(regs)},\{live_mem},vs,lc,gs,ms,h)"
  let params = sd_family_params()
  let family = "sd_family(\{params.join(",")})"
  def(
    "sd_family",
    "sd_family(\{(params+[rank]).join(",")}) == (\{state_lambda}(\{intro}\{point} && \{frame}))",
  )
  let limit = "3*(8*val(\{word("n")})+7+val(\{word("cap")}))+2"
  let lower = "sd_lower(\{family},(\{limit})+1)"
  let args = [
    sd_state,
    "(v : StreamDecState)",
    view,
    "(chunk : \{bs})",
    word("n"),
    word("cap"),
    word("eof"),
  ]
  let work = "sd_work(val(\{word("n")}),val(\{word("cap")}),sd_at(\{view},0),sd_at(\{view},4),sd_at(\{view},52),sd_at(\{view},12),sd_at(\{view},108))"
  let nil = "(NIL : \{bs})"
  let claim = tm(
    "sd_started(\{sd_state},(v : StreamDecState),\{view},\{word("eof")}) → sd_entails(st(NIL,\{values(regs)},\{original}),\{lower})",
  )
  let _ = @logic.lemma_term(
    "sd_entry_rank",
    @bool.list_mk_forall(@kernel.frees(claim), claim),
    seq([
      gen,
      @tactics.disch_tac,
      sd_fact("sd_started_point", args, arw([])),
      rw([thm("sd_entails"), thm("sd_lower"), thm("st")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          arw([]),
          seq([
            sd_witness([work]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([
                  rw([thm("sd_family")]),
                  sd_witness(
                    [sd_xs, nil, nil, "(v : StreamDecState)"] + locals.map(word),
                  ),
                  @tactics.rule_assum_tac(
                    @simp.rewrite_rule(
                      ths([
                        @lists.thm("LENGTH"),
                        @lists.thm("APPEND"),
                        @arith.thm("ADD_CLAUSES"),
                        thm("bulk_join"),
                      ]),
                    ),
                  ),
                  arw([
                    thm("st"),
                    @lists.thm("LENGTH"),
                    @lists.thm("APPEND"),
                    @arith.thm("ADD_CLAUSES"),
                    thm("bulk_join"),
                  ]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
/// Reassemble the machine assertion at a back edge. The old and new
/// points share the same original state, input slice and capacity.
/// The only zero-work continuations must lower the phase priority.
fn sd_point_backedge() -> Unit raise {
  let xs = sd_xs
  let regs = sd_dispatch_regs()
  let view = "(view : \{bs})"
  let next = "sd_write(\{xs},12,\{regs[8]})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let a = "(a : \{bs})"
  let b = "(b : \{bs})"
  let t = "(t : StreamDecState)"
  let u = "(u : StreamDecState)"
  let r = "(rank : Num)"
  let k = "(k : Num)"
  let n = word("n")
  let cap = word("cap")
  let at_ = (s : String, i : Int32) => "sd_at(\{s},\{i})"
  let point = (s : String, args : Array[String]) => {
    "sd_point(\{sd_state},(v : StreamDecState),\{s},(chunk : \{bs}),\{n},\{cap},\{word("eof")},\{args.join(",")})"
  }
  let old = point(view, [x, y, t, r])
  let fresh = point(next, [a, b, u, k])
  let before = "8*LENGTH(\{x})+\{at_(next,52)}"
  let after = "8*LENGTH(\{a})+\{at_(view,52)}"
  let priority = (s : String) => "sd_priority(\{at_(s,12)},\{at_(s,108)})"
  let progress = "LENGTH(\{x}) <= LENGTH(\{a}) && LENGTH(\{y}) <= LENGTH(\{b}) && \{before} <= \{after} && " +
    "(\{before} < \{after} || LENGTH(\{y}) < LENGTH(\{b}) || \{priority(next)} < \{priority(view)})"
  let guard_ = tm("\{old} && \{fresh} && \{progress}")
  let rank_goal = @bool.mk_imp(guard_, tm("\{k} < \{r}"))
  let points = sd_fields(@kernel.assume_rule(guard_))
  let data = points[:2]
    .to_owned()
    .map(hyp => {
      sd_fields(@simp.pure_once_rewrite_rule(ths([thm("sd_point")]))(hyp))
    })
  let info = [
    data[0][3],
    data[0][4],
    data[0][5],
    data[0][7],
    data[0][9],
    data[1][3],
    data[1][4],
    data[1][5],
    data[1][7],
    data[1][9],
  ]
  let _ = @logic.lemma_term(
    "sd_point_decreases",
    @bool.list_mk_forall(@kernel.frees(rank_goal), rank_goal),
    seq([
      gen,
      @tactics.disch_tac,
      seq(info.map(fact => @tactics.assume_tac(fact))),
      seq(points[2:].to_owned().map(fact => @tactics.assume_tac(fact))),
      arw([]),
      @tactics.match_mp_tac(thm("sd_step_rank_decreases")),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let family = "sd_family(\{sd_family_params().join(",")})"
  let frame = region(sd_raw_cells(xs, b)).replace_all(
    old="(fp : \{rty})",
    new="(" + sd_raw_frame + ")",
  )
  let entail = tm(
    "sd_entails(st(NIL,\{values(regs)},\{frame}),sd_lower(\{family},\{r}))",
  )
  let target = @bool.mk_imp(guard_, entail)
  let _ = @logic.lemma_term(
    "sd_point_backedge",
    @bool.list_mk_forall(@kernel.frees(target), target),
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.first_assum(hyp => {
        @tactics.assume_tac(@drule.match_mp(thm("sd_point_decreases"))(hyp))
      }),
      @logic.split_conjs(),
      rw([thm("sd_entails"), thm("st"), thm("sd_lower")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          arw([]),
          seq([
            sd_witness([k]),
            rw([thm("sd_family")]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                arw([]),
                seq([
                  sd_witness([xs, a, b, u] + sd_dispatch_locals().map(word)),
                  arw([thm("st")]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}
