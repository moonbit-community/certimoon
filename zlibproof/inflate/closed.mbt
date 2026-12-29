///|
/// Specialize whole-store adequacy to the actual export. Every reachable
/// configuration is either the specified final result or can step again.
/// Combine that progress theorem with the independently derived bound.
pub(all) struct Observation {
  scan : String
  result : String
  written : Array[String]
  observation : String
}

///|
pub fn prove_closed(
  view : Observation,
  funcs : Array[FunctionSpec],
  call_th : @kernel.Thm,
  any_layout~ : Bool = false,
  dict~ : Bool = false,
) -> Unit raise {
  let scope = funcs[0].scope
  let name = if dict { "inflate_dict" } else { "inflate" }
  let role = pick(funcs,name)
  let abi_all = role.vars.map(v => "∀ \{typed(v)}, ").join("")
  let root = scope+"_"+name
  let family = if dict {scope+"_dict"} else {scope}
  let layout = thm(if dict { "zdict_mem_placement" } else if any_layout { "zlib_mem_placement" } else { "zlib_mem_layout" })
  let framed = if dict {
    let pure = "(h1 : \{heap}) => (c : Bool) && (fr : \{hprop})(h1)"
    let view = (tail : String) => stars(["(a : \{hprop})","(b : \{hprop})","(m : \{hprop})","(headers : \{hprop})","(data : \{hprop})","(extra : \{hprop})"],tail)
    lemma(scope+"_dict_frame",
      "∀ a : \{hprop}, ∀ b : \{hprop}, ∀ m : \{hprop}, ∀ headers : \{hprop}, ∀ data : \{hprop}, ∀ extra : \{hprop}, ∀ c : Bool, ∀ fr : \{hprop}, ∀ h : \{heap}, \{view(pure)}(h) == (c && \{view("fr")}(h))",
      seq([gen(),rw([@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")])]))
  } else { thm("zlib_frame") }
  let {scan: res, result, written, observation} = view
  let suffix = if any_layout && !dict && scope == "zlib" { "_any_layout" } else { "" }
  let fr = if any_layout { outside_frame } else { gap_frame() }
  let image = if dict { dict_placed } else if any_layout { placed } else { image_matches }
  let bind = if any_layout { "∀ outside : \{heap}, " } else { gap_vars() }
  let geometry_pre = if any_layout { "" } else { geometry() + " && " }
  let m0 = "EL((j : Num), s_mems((s : Wstore)))"
  let fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (gs == gvals((s : Wstore),(f : Wframe)) && ms == mem_length(\{m0})) && \{fr}(h)"
  let env = ["(fs : List[Cl])", "s_tabs((s : Wstore))", "(inst : Inst)"]
  let beta = @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
  let call_args = env +
    role.vars.map(v => "(" + typed(v) + ")") +
    [fp, "(vs0 : List[Value])", "f_locs((f : Wframe))"]
  let call = @equal.conv_rule(beta, specialize(call_th, call_args))
  let a = @basics.strip_comb(@basics.dest_imp(@kernel.concl(call)).1).1.to_array()
  let args = values(role.params)
  let stack = "APPEND((vs0 : List[Value]),\{args})"
  let adequate = @equal.conv_rule(
    beta,
    @bool.ispecl(
      @list.List(
        env.map(tm) +
        [a[3], a[4], a[5]] +
        [
          "(j : Num)", "(s : Wstore)", "(f : Wframe)", stack, "(s2 : Wstore)", "(f2 : Wframe)",
          "(es2 : List[Einstr])",
        ].map(tm),
      ),
      thm("sl_triple_m_adequate_whole"),
    ),
  )
  let mem_eq = (words : Array[String]) => {
    have(
      "∀ m : \{mem_type}, \{memory(words,if dict { dict_frame(fr) } else { fr })}(heap_of(m)) == \{image(words,"m")}",
      seq([
        @tactics.gen_tac,
        @tactics.match_mp_tac(if words.length() == 4 { thm("zlib_dict_mem_placement") } else { layout }),
        @simp.asm_rewrite_tac(ths([])),
      ]),
    )
  }
  let pre = seq([
    @tactics.exists_tac(tm(args)),
    @simp.rewrite_tac(ths([framed, @class.thm("ETA_AX")])),
    @simp.asm_rewrite_tac(ths([])),
  ])
  let done = seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(ths([framed, @class.thm("ETA_AX")])),
    ),
    @logic.split_conjs(),
    @tactics.disj1_tac,
    have(
      "LENGTH(\{written[0]}) == LENGTH((buf : \{bs}))",
      seq([
        @tactics.match_mp_tac(
          at("\{scope}_output_size", [
            "(input : \{bs})",
            "(buf : \{bs})",
            "(nw : Word[32])",
            res,
          ]),
        ),
        arw([]),
      ]),
    ),
    mem_eq(written),
    have(
      observation,
      seq([@tactics.match_mp_tac(thm("\{family}_refinement")), arw([])]),
    ),
    @tactics.first_x_assum(th => {
      if @logic.head_name(@kernel.concl(th)) == "star" {
        @tactics.mp_tac(th)
      } else {
        @tactics.no_tac
      }
    }),
    @simp.asm_rewrite_tac(ths([])),
  ])
  let step = seq([
    @tactics.disj2_tac,
    @tactics.exists_tac(tm("(s3 : Wstore)")),
    @tactics.exists_tac(tm("(f3 : Wframe)")),
    @tactics.exists_tac(tm("(es3 : List[Einstr])")),
    @tactics.first_assum(th => @tactics.accept_tac(th)),
  ])
  let initial = "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, \{abi_all}\{bind}∀ vs0 : List[Value], "
  let vars = initial +
    "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], "
  let store = "s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f)"
  let start = "(s,f,APPEND(MAP(v_to_e,\{stack}),[Basic(Call(\{role.index}))]))"
  let stop = "es2 == MAP(v_to_e,APPEND(vs0,[\{i32(result)}])) && s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst && f_locs(f2) == f_locs(f) && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) && gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(\{m0}) && \{image(written,"EL(j,s_mems(s2))")} && (\{observation})"
  let more = "∃ s3 : Wstore, ∃ f3 : Wframe, ∃ es3 : List[Einstr], reduce(s2,f2,es2,s3,f3,es3)"
  let assumptions = "\{natives(funcs)} && \{store} && (\{if dict {dict_limits} else {limits}}) && \{geometry_pre}\{image(original,m0)}"
  let closed = lemma(
    "\{root}_closed" + suffix,
    "\{vars}\{assumptions} && reduce_trans(\{start},(s2,f2,es2)) → (\{stop}) || (\{more})",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      mem_eq(original),
      @tactics.mp_tac(call),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@simp.asm_rewrite_tac(ths([])), @tactics.disch_tac]),
      ),
      @tactics.mp_tac(adequate),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(@simp.asm_rewrite_tac(ths([@lists.thm("MAP")]))),
                solve(pre),
              ]),
            ),
          ]),
          @tactics.thenl(
            @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
            @list.List([done, step]),
          ),
        ]),
      ),
    ]),
    kind="theorem",
    doc="Every reachable state can step or has the specified result and exact whole memory. Each stored block, literal or match commits atomically.",
  )
  // The kernel derives a closed arithmetic expression in n and cap from
  // the actual instructions, including the maximum of the branch costs.
  let call_bound = @equal.conv_rule(
    beta,
    specialize(thm("\{root}_call_term"), call_args),
  )
  let cost = @kernel.rand(@basics.dest_imp(@kernel.concl(call_bound)).1)
  let length = tm("LENGTH((input : \{bs}))")
  let capacity = tm("LENGTH((buf : \{bs}))")
  let changes = [(tm("(n : Num)"),length),(tm("(cap : Num)"),capacity)]
  let hashed = dict && scope == "zlib"
  if hashed { changes.push((tm("(nd : Num)"),tm("LENGTH((seed : \{bs}))"))) }
  let formula = @basics.subst(@list.List(changes),cost)
  if dict || !any_layout || scope == "flate" {
    def(
      "\{family}_step_bound",
      "\{family}_step_bound((n : Num),(cap : Num)\{if hashed { ",(nd : Num)" } else { "" }}) == \{@logic.show(formula)}",
      doc="A concrete finite reduction budget from the closure, with one command per input bit plus the final attempt. Bulk copies and fills are charged their worst i32 costs.",
    )
  }
  let budget = tm("\{family}_step_bound(LENGTH((input : \{bs})),LENGTH((buf : \{bs}))\{if hashed { ",LENGTH((seed : "+bs+"))" } else { "" }})")
  let normalized = @tactics.prove(
    @basics.mk_eq(cost, budget),
    rw([thm("\{family}_step_bound")]),
  )
  let call_bound = @simp.pure_rewrite_rule(ths([normalized]))(call_bound)
  let term = @basics.strip_comb(@basics.dest_imp(@kernel.concl(call_bound)).1).1.to_array()
  let b = @logic.show(term[5])
  let init = ["(j : Num)", "(s : Wstore)", "(f : Wframe)", stack]
  let whole = @equal.conv_rule(
    beta,
    @bool.ispecl(@list.List(term + init.map(tm)), thm("sl_term_whole")),
  )
  let bound = lemma(
    "\{root}_bound" + suffix,
    "\{initial}\{assumptions} → bounded(\{b},\{start})",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      mem_eq(original),
      @tactics.mp_tac(call_bound),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@simp.asm_rewrite_tac(ths([])), @tactics.disch_tac]),
      ),
      @tactics.match_mp_tac(
        @simp.pure_rewrite_rule(ths([@lists.thm("MAP")]))(whole),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([solve(@simp.asm_rewrite_tac(ths([]))), solve(pre)]),
      ),
    ]),
  )
  let ok = "(s2 : Wstore) => (f2 : Wframe) => (es2 : List[Einstr]) => \{stop}"
  let start_tm = @kernel.rand(
    @basics.dest_imp(@kernel.concl(@bool.spec_all(bound))).1,
  )
  let progress = @equal.conv_rule(
    beta,
    @bool.ispecl(
      @list.List([term[5], start_tm, tm(ok)]),
      thm("bounded_progress"),
    ),
  )
  let ends = "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], "
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let _ = lemma(
    "\{root}_total" + suffix,
    "\{initial}\{assumptions} → (∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) → k <= \{b}) && (∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{stop})) && (\{ends}\{reached} && irreducible((s2,f2,es2)) → (\{stop}))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      @tactics.match_mp_tac(progress),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.match_mp_tac(@bool.spec_all(bound)),
            @tactics.first_assum(th => @tactics.accept_tac(th)),
          ]),
          seq([
            @tactics.repeat_tac(@tactics.gen_tac),
            @tactics.disch_tac,
            @tactics.match_mp_tac(@bool.spec_all(closed)),
            @logic.split_conjs(),
            @simp.asm_rewrite_tac(ths([])),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
    doc="Every execution of the extracted export is bounded by \{family}_step_bound. A final state exists. Every reachable irreducible state satisfies the whole-memory postcondition and reports the public decoder result for every input with at least 4096 workspace bytes. A short workspace returns -4 without writing.",
  )
}
