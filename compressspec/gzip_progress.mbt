///|
let gz_gen : @tactics.Tactic = @tactics.repeat_tac(@tactics.gen_tac)

///|
let gz_strip : @tactics.Tactic = @tactics.repeat_tac(@tactics.strip_tac)

///|
let gz_vars = "∀ input : \{bs}, ∀ p : Num, "

///|
fn gz_split(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @tactics.repeat_tac(seq([@class.cond_cases_tac,arw(ts)]))
}

///|
fn gz_case(name : String) -> @tactics.Tactic raise {
  @tactics.struct_cases_tac(
    @bool.spec(tm("(\{name} : DecodeResult)"), @ind_types.cases("decodeResult")))
}

///|
fn gzip_progress() -> Unit raise {
  let rr = result_rules()
  let _ = lemma("gzip_nul_bounds",
    "∀ n : Num, ∀ input : \{bs}, ∀ i : Num, !(gzip_nul(n,input,i) == 0) → i < gzip_nul(n,input,i) && gzip_nul(n,input,i) <= i+n",
    seq([@nums.induct_tac,rw([thm("gzip_nul")]),gz_gen,@class.cond_cases_tac,
      arw([]),gz_strip,@tactics.try_tac(seq([
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([tm("(input : \{bs})"),tm("(i : Num)+1")]),t))),
        arw([]),gz_strip,
      ])),@int.asm_arith_tac]))
  let bounds = (i : String) => "(\{i} == 0 || p+10 <= \{i} && \{i} <= LENGTH(input))"
  let _ = lemma("gzip_fixed_bounds",gz_vars+bounds("gzip_fixed(input,p)"),
    seq([gz_gen,rw([thm("gzip_fixed")]),gz_split([]),@int.asm_arith_tac]))
  let _ = lemma("gzip_string_bounds",
    gz_vars+"∀ i : Num, ∀ mask : Num, \{bounds("i")} → \{bounds("gzip_string(input,p,i,mask)")}",
    seq([gz_gen,@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),arw([thm("gzip_string")]),
      have("!((i : Num) == 0)",@int.asm_arith_tac),arw([]),@class.cond_cases_tac,arw([]),
      @tactics.mp_tac(at("gzip_nul_bounds",["LENGTH((input : \{bs}))-(i : Num)","(input : \{bs})","(i : Num)"])),
      @int.asm_arith_tac]))
  let _ = lemma("gzip_comment_bounds",gz_vars+bounds("gzip_comment(input,p)"),
    seq([gz_gen,rw([thm("gzip_comment"),thm("gzip_name")]),
      @tactics.match_mp_tac(thm("gzip_string_bounds")),@tactics.match_mp_tac(thm("gzip_string_bounds")),
      @tactics.match_accept_tac(thm("gzip_fixed_bounds"))]))
  let header = "gzip_parse_header(input,p)"
  let _ = lemma("gzip_header_cases",gz_vars+
    "\{header} == Invalid || \{header} == ChecksumMismatch || (∃ h : Num, \{header} == Ok(NIL,h) && p+10 <= h && h <= LENGTH(input))",
    seq([gz_gen,@tactics.mp_tac(at("gzip_comment_bounds",["(input : \{bs})","(p : Num)"])),
      rw([thm("gzip_parse_header"),thm("gzip_checked")]),gz_split(rr),
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),@int.asm_arith_tac]))
  let _ = lemma("gzip_walk_progress",
    "∀ n : Num, "+state_args+"∀ out : \{bs}, ∀ k : Num, walk(n,limit,window,input,s) == Ok(out,k) → cursor(s) < k",
    seq([@nums.induct_tac,rw([thm("walk")]+rr),gz_gen,command_cases(),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("advances")]))),@logic.split_conjs(),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.try_tac(@tactics.first_x_assum(ih=>@tactics.first_assum(h=>@tactics.mp_tac(@drule.match_mp(ih)(h))))),
      @int.asm_arith_tac]))
  let _ = lemma("gzip_raw_progress",
    "∀ limit : Option[Num], "+gz_vars+"∀ out : \{bs}, ∀ i : Num, finish_flate(inflate_raw(limit,32768,input,8*p)) == Ok(out,i) → p < i",
    seq([gz_gen,
      have("∀ r : DecodeResult, finish_flate(r) == Ok((out : \{bs}),(i : Num)) → (∃ k : Num, r == Ok(out,k) && i == DIV(k+7,8))",
        seq([gz_gen,gz_case("r"),rw([thm("finish_flate")]+rr),@meson.meson_tac(ths([]))])),
      rw([thm("inflate_raw")]),@tactics.disch_then(t=>@tactics.first_assum(h=>@tactics.strip_assume_tac(@drule.match_mp(h)(t)))),
      @tactics.first_assum(t=>@tactics.mp_tac(@drule.match_mp(thm("gzip_walk_progress"))(t))),
      rw([thm("initial_state"),thm("cursor")]),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(k : Num)+7"),tm("8")]),@arith.thm("DIVISION"))),
      @tactics.conv_tac(@calc_num.num_reduce_conv),rw([]),@int.asm_arith_tac]))
  let _ = lemma("gzip_finish_success",
    "∀ r : DecodeResult, ∀ input : \{bs}, ∀ out : \{bs}, ∀ k : Num, gzip_finish(r,input) == Ok(out,k) → (∃ i : Num, r == Ok(out,i) && k == i+8 && k <= LENGTH(input))",
    seq([gz_gen,gz_case("r"),rw([thm("gzip_finish"),thm("gzip_trailer")]+rr),gz_split(rr),
      gz_strip,@logic.subst_vars(),arw(rr),@tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),arw([])]))
  let _ = lemma("gzip_member_progress",
    "∀ limit : Option[Num], "+gz_vars+"∀ out : \{bs}, ∀ k : Num, gzip_member_at(limit,input,p) == Ok(out,k) → p+19 <= k && k <= LENGTH(input)",
    seq([gz_gen,@tactics.mp_tac(at("gzip_header_cases",["(input : \{bs})","(p : Num)"])),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),arw([thm("gzip_member_at"),thm("gzip_body")]+rr),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(@drule.match_mp(thm("gzip_finish_success"))(t))),
      @tactics.first_assum(t=>@tactics.mp_tac(@drule.match_mp(thm("gzip_raw_progress"))(t))),
      @int.asm_arith_tac]))
  let _ = lemma("gzip_member_min_length",
    "∀ input : \{bs}, ∀ cap : Num, ∀ out : \{bs}, ∀ k : Num, spec_gzip_member_into(input,cap) == Ok(out,k) → 19 <= k && k <= LENGTH(input)",
    seq([rw([thm("spec_gzip_member_into")]),gz_gen,
      @tactics.disch_then(t=>@tactics.mp_tac(@drule.match_mp(thm("gzip_member_progress"))(t))),@int.arith_tac]),
    kind="theorem")
}
