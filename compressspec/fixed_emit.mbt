// A forward relation on fields, bit positions and source bytes. No
// decoder result is part of the encoding relation. The five cases allow
// fixed blocks interleaved with byte-aligned stored payloads.

///|
fn fixed_emit_rules() -> Unit raise {
  let l = @lists.thm
  let x = "(xs : \{bs})"
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let d = "(d : Num)"
  let last = "(last : Bool)"
  let span = "match_span(APPEND(seed,REVERSE(h)),xs,d)"
  let _ = lemma("fixed_span_inverse",fixed_env+"∀ xs : \{bs}, ∀ d : Num, "+
    "3 <= LENGTH(xs) && LENGTH(xs) <= 258 && \{span} && fixed_match_fields(input,p,LENGTH(xs),d) → "+
    "\{fixed_cmd} == (false,ZState(fixed_match_end(p,LENGTH(xs),d),APPEND(REVERSE(xs),h),\{fixed_phase}))",
    seq([gz_strip,
      fixed_fact("match_span_seed_copy",[seed,h,x,d],arw([])),
      have("1 <= \{d} && d <= 32768 && d <= LENGTH(\{h})+LENGTH(\{seed})",seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("match_span"),l("LENGTH_APPEND"),l("LENGTH_REVERSE")]))),
        @logic.split_conjs(),@int.asm_arith_tac])),
      @logic.split_conjs(),fixed_fact("fixed_match_inverse",[ip,p,seed,h,last,"LENGTH(\{x})",d],arw([])),
      arw([])]),kind="theorem")
  let q = "align_byte(p+3)"
  let offset = "DIV(\{q},8)+4"
  def("fast_stored_fields","fast_stored_fields(input,p,\{x}) == ("+
    "in_bits(input,\{q},32) && in_bits(input,\{q},32+8*LENGTH(xs)) && "+
    "le_bits(input,\{q},16) == LENGTH(xs) && LENGTH(xs)+le_bits(input,\{q}+16,16) == 65535 && "+
    "\{offset}+LENGTH(xs) <= LENGTH(input) && take(LENGTH(xs),drop(\{offset},input)) == xs)")
  let _ = lemma("fast_stored_inverse",fixed_env+"∀ xs : \{bs}, "+
    "in_bits(input,p,3) && (stream_bit(input,p) == 1) == last && le_bits(input,p+1,2) == 0 && fast_stored_fields(input,p,xs) → "+
    "phase_command(Header,seed,32768,input,p,h) == (last,ZState(\{q}+32+8*LENGTH(xs),APPEND(REVERSE(xs),h),Header))",
    seq([rw([thm("fast_stored_fields")]),gz_strip,
      @tactics.mp_tac(at("store_bytes_slice",["LENGTH(\{x})",ip,"DIV(align_byte(\{p}+3),8)+4",h])),
      arw([]),@tactics.disch_then(t=>@tactics.mp_tac(@equal.ap_term(tm("(REVERSE : (\{bs}) -> \{bs})"),@bool.conjunct1(t)))),
      rw([l("REVERSE_REVERSE"),l("REVERSE_APPEND")]),@tactics.disch_tac,
      arw(["phase_command","block_command","stored_command"].map(thm))]))
  let start = "s == ZState(p,h,Header)"
  let mid = "s == ZState(p,h,\{fixed_phase})"
  let tag = "in_bits(input,p,3) && ((stream_bit(input,p) == 1) == last) && "
  let clauses = [
    "\{start} && \{tag}le_bits(input,p+1,2) == 1 && stop == false && t == ZState(p+3,h,\{fixed_phase})",
    "∃ b : Word[8], \{mid} && fixed_symbol_field(input,p,val(b)) && stop == false && t == ZState(p+fixed_width(val(b)),CONS(b,h),\{fixed_phase})",
    "∃ xs : \{bs}, ∃ d : Num, \{mid} && 3 <= LENGTH(xs) && LENGTH(xs) <= 258 && \{span} && "+
      "fixed_match_fields(input,p,LENGTH(xs),d) && stop == false && t == ZState(fixed_match_end(p,LENGTH(xs),d),APPEND(REVERSE(xs),h),\{fixed_phase})",
    "\{mid} && fixed_symbol_field(input,p,256) && stop == last && t == ZState(p+7,h,Header)",
    "∃ xs : \{bs}, \{start} && \{tag}le_bits(input,p+1,2) == 0 && fast_stored_fields(input,p,xs) && "+
      "stop == last && t == ZState(\{q}+32+8*LENGTH(xs),APPEND(REVERSE(xs),h),Header)",
  ]
  def("fast_emit","fast_emit(input,seed,s,stop,t) == (∃ p : Num, ∃ h : \{bs}, ∃ last : Bool, (("+
    clauses.join(") || (")+")))")
  let _ = lemma("fast_emit_inverse","∀ input : \{bs}, ∀ seed : \{bs}, ∀ s : ZState, ∀ stop : Bool, ∀ t : ZState, "+
    "fast_emit(input,seed,s,stop,t) → seed_command(seed,32768,input,s) == (stop,t)",
    seq([rw([thm("fast_emit")]),gz_strip,@logic.subst_vars(),
      rw(["seed_command","cursor","history","zphase"].map(thm)),
      store_simp(["fixed_literal_inverse","fixed_span_inverse","fixed_eob_inverse","fast_stored_inverse"].map(thm)),
      @tactics.try_tac(seq([@tactics.match_mp_tac(thm("fast_stored_inverse")),arw([])])),
      arw([thm("phase_command"),thm("block_command"),arith("!(1 == 0)")])]),kind="theorem")
}
