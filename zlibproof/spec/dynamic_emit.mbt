// The two payload trees stay fixed until EOB. A subsequent header can
// select any kind of block at the resulting bit offset.

///|
fn dynamic_emit_rules() -> Unit raise {
  let l = @lists.thm
  let x = "(xs : \{bs})"
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let d = "(d : Num)"
  let last = "(last : Bool)"
  let ll = "(ll : \{ns})"
  let dl = "(dl : \{ns})"
  let span = "match_span(APPEND(seed,REVERSE(h)),xs,d)"
  let fields = "dynamic_match_fields(input,p,LENGTH(xs),d,ll,dl)"
  let pos = "dynamic_match_end(p,LENGTH(xs),d,ll,dl)"
  let _ = lemma("dynamic_span_inverse",dynamic_env+"∀ xs : \{bs}, ∀ d : Num, "+dynamic_trees_ok+
    "3 <= LENGTH(xs) && LENGTH(xs) <= 258 && \{span} && \{fields} → "+
    "\{dynamic_cmd} == (false,ZState(\{pos},APPEND(REVERSE(xs),h),\{dynamic_phase}))",
    seq([gz_strip,fixed_fact("match_span_seed_copy",[seed,h,x,d],arw([])),
      have("1 <= \{d} && d <= 32768 && d <= LENGTH(\{h})+LENGTH(\{seed})",seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("match_span"),l("LENGTH_APPEND"),l("LENGTH_REVERSE")]))),
        @logic.split_conjs(),@int.asm_arith_tac])),
      @logic.split_conjs(),fixed_fact("dynamic_match_inverse",[ip,p,seed,h,last,ll,dl,"LENGTH(\{x})",d],arw([])),
      arw([])]),kind="theorem")
  let mid = "s == ZState(p,h,\{dynamic_phase})"
  let clauses = [
    "∃ n : Num, ∃ cl : \{ns}, ∃ q : Num, s == ZState(p,h,Header) && in_bits(input,p,3) && "+
      "((stream_bit(input,p) == 1) == last) && le_bits(input,p+1,2) == 2 && "+
      "dynamic_header_fields(input,p+3,n,cl,ll,dl,q) && stop == false && t == ZState(q,h,\{dynamic_phase})",
    "∃ b : Word[8], \{mid} && dynamic_symbol(input,p,ll,val(b)) && stop == false && t == ZState(p+EL(val(b),ll),CONS(b,h),\{dynamic_phase})",
    "∃ xs : \{bs}, ∃ d : Num, \{mid} && 3 <= LENGTH(xs) && LENGTH(xs) <= 258 && \{span} && "+
      "\{fields} && stop == false && t == ZState(\{pos},APPEND(REVERSE(xs),h),\{dynamic_phase})",
    "\{mid} && dynamic_symbol(input,p,ll,256) && stop == last && t == ZState(p+EL(256,ll),h,Header)",
  ]
  def("dynamic_emit","dynamic_emit(input,seed,s,stop,t) == (∃ p : Num, ∃ h : \{bs}, ∃ last : Bool, "+
    "∃ ll : \{ns}, ∃ dl : \{ns}, "+dynamic_trees_ok+"(("+clauses.join(") || (")+")))")
  let vars = "∀ input : \{bs}, ∀ seed : \{bs}, ∀ s : ZState, ∀ stop : Bool, ∀ t : ZState, "
  let _ = lemma("dynamic_emit_inverse",vars+"dynamic_emit(input,seed,s,stop,t) → seed_command(seed,32768,input,s) == (stop,t)",
    seq([rw([thm("dynamic_emit")]),gz_strip,@logic.subst_vars(),
      rw(["seed_command","cursor","history","zphase"].map(thm)),
      store_simp(["dynamic_literal_inverse","dynamic_span_inverse","dynamic_eob_inverse"].map(thm)),
      arw([thm("phase_command"),thm("block_command"),arith("!(2 == 0) && !(2 == 1)")]),
      have("in_bits(\{ip},\{p}+3,14)",seq([rw([thm("in_bits")]),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("dynamic_header_fields"),thm("in_bits")]))),
        @logic.split_conjs(),@int.asm_arith_tac])),
      fixed_fact("dynamic_command_inverse",[ip,"\{p}+3","(n : Num)","(cl : \{ns})",ll,dl,"(q : Num)","stream_bit(\{ip},\{p}) == 1",h],arw([])),arw([])]),kind="theorem")
  def("standard_emit","standard_emit(input,seed,s,stop,t) == (fast_emit(input,seed,s,stop,t) || dynamic_emit(input,seed,s,stop,t))")
  let _ = lemma("standard_emit_inverse",vars+"standard_emit(input,seed,s,stop,t) → seed_command(seed,32768,input,s) == (stop,t)",
    seq([rw([thm("standard_emit")]),gz_strip,store_simp([thm("fast_emit_inverse"),thm("dynamic_emit_inverse")])]))
}
