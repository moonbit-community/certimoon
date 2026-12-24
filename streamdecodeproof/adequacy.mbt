// This is the last, semantic part of the linker. It isolates both proof
// obligations (module triple and reduction budget) from whole-memory
// adequacy. In particular a body theorem alone cannot close a call.

///|
let regions : String = "List[(Num,\{bs})]"

///|
let vals = "List[Value]"

///|
fn adequacy() -> Unit raise {
  let mem = "(Limit_t,\{bs})"
  let cls = "List[Cl]"
  let rel = "(Word[32],\{regions}) -> Bool"
  let reg = "(Num,\{bs})"
  def(
    "sd_image",
    "sd_image((rs : \{regions}),(outside : \{heap}),(h : \{heap})) == " +
    "(PAIRWISE((a : \{reg}) => (b : \{reg}) => hdisj(region_bytes(a),region_bytes(b)),rs) && " +
    "ALL((a : \{reg}) => hdisj(region_bytes(a),outside),rs) && h == region_heap(rs,outside))",
  )
  let image = lemma(
    "sd_image_iff",
    "∀ rs : \{regions}, ∀ outside : \{heap}, ∀ m : \{mem}, " +
    "sd_image(rs,outside,heap_of(m)) == region_image(rs,outside,m)",
    rw([thm("region_image"), thm("sd_image")]),
  )
  let context = "((s : Wstore),(f : Wframe),(j : Num),(outside : \{heap}),(vs0 : \{vals})"
  let args = "(vs : \{vals}),(lc : \{vals}),(gs : \{vals}),(ms : Num),(h : \{heap}))"
  let unchanged = "lc == f_locs(f) && gs == gvals(s,f) && ms == mem_length(EL(j,s_mems(s)))"
  def(
    "sd_before",
    "sd_before\{context},(args : \{vals}),(initial : \{regions}),\{args} == " +
    "(vs == APPEND(vs0,args) && \{unchanged} && sd_image(initial,outside,h))",
  )
  def(
    "sd_after",
    "sd_after\{context},(result : \{rel}),\{args} == " +
    "(\{unchanged} && (∃ status : Word[32], ∃ output_rs : \{regions}, " +
    "vs == APPEND(vs0,[V_num(ConstInt32(status))]) && result(status,output_rs) && sd_image(output_rs,outside,h)))",
  )
  let env = ["(fs : \{cls})", "s_tabs((s : Wstore))", "(inst : Inst)"]
  let pre = "sd_before\{context},(args : \{vals}),(initial : \{regions}))"
  let post = "sd_after\{context},(result : \{rel}))"
  let stack = "APPEND((vs0 : \{vals}),(args : \{vals}))"
  let start = "((s : Wstore),(f : Wframe),APPEND(MAP(v_to_e,\{stack}),[Basic(Call((index : Num)))]))"
  let call = "[Call((index : Num))]"
  let a = env + [pre, call]
  let b = "(budget : Num)"
  let init = ["(j : Num)", "(s : Wstore)", "(f : Wframe)", stack]
  let finals = ["(s2 : Wstore)", "(f2 : Wframe)", "(es2 : List[Einstr])"]
  let run = "reduce_trans(\{start},(s2,f2,es2))"
  let accept = "(∃ vs2 : \{vals}, es2 == MAP(v_to_e,vs2) && s_funcs(s2) == (fs : \{cls}) && " +
    "s_tabs(s2) == s_tabs(s) && f_inst(f2) == (inst : Inst) && (j : Num) < LENGTH(s_mems(s2)) && " +
    "globs_ok(s2,f2) && f_locs(f2) == f_locs(f) && gvals(s2,f2) == gvals(s,f) && " +
    "mem_length(EL(j,s_mems(s2))) == mem_length(EL(j,s_mems(s))) && " +
    "(∃ status : Word[32], ∃ output_rs : \{regions}, vs2 == APPEND(vs0,[V_num(ConstInt32(status))]) && " +
    "(result : \{rel})(status,output_rs) && region_image(output_rs,(outside : \{heap}),EL(j,s_mems(s2)))))"
  let ok = "(s2 : Wstore) => (f2 : Wframe) => (es2 : List[Einstr]) => \{accept}"
  let progress = @equal.beta_rule(at("bounded_progress", [b, start, ok]))
  let reduce = @simp.pure_rewrite_rule(
    ths([@lists.thm("MAP"), thm("sd_after"), image]),
  )
  let bounded = reduce(at("sl_term_whole", a + [b] + init))
  let adequate = reduce(
    at("sl_triple_m_adequate_whole", a + [post] + init + finals),
  )
  let check = seq([
    @tactics.repeat_tac(@tactics.conj_tac),
    arw([thm("sd_before"), image]),
  ])
  let vars = "∀ index : Num, ∀ fs : \{cls}, ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, " +
    "∀ outside : \{heap}, ∀ vs0 : \{vals}, ∀ args : \{vals}, ∀ initial : \{regions}, " +
    "∀ result : \{rel}, ∀ budget : Num, "
  let premise = "sl_triple_m(\{a.join(",")},\{post},NIL) && sl_term(\{a.join(",")},\{b}) && " +
    "s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && " +
    "globs_ok(s,f) && region_image(initial,outside,EL(j,s_mems(s)))"
  let total = "(∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) → k <= budget) && " +
    "(∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{run} && \{accept}) && " +
    "(∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], \{run} && irreducible((s2,f2,es2)) → \{accept})"
  def(
    "sd_execution",
    "sd_execution((index : Num),(fs : List[Cl]),(inst : Inst)," +
    "(s : Wstore),(f : Wframe),(j : Num),(outside : \{heap}),(vs0 : \{vals}),(args : \{vals})," +
    "(result : \{rel}),(budget : Num)) == (" +
    total +
    ")",
  )
  let _ = lemma(
    "sd_call_adequacy",
    vars + premise + " → " + total,
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.match_mp_tac(progress),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.match_mp_tac(bounded), check]),
          seq([gen, @tactics.disch_tac, @tactics.match_mp_tac(adequate), check]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}
