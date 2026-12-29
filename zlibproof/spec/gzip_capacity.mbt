///|
fn gzip_capacity() -> Unit raise {
  let check = thm("capacity_agrees")
  let rr = result_rules()
  let full = lemma("gzip_finish_full",
    "∀ r : DecodeResult, ∀ input : \{bs}, (gzip_finish(r,input) == OutputFull) == (r == OutputFull)",
    seq([gz_gen,gz_case("r"),rw([thm("gzip_finish"),thm("gzip_trailer")]+rr),gz_split(rr)]))
  let _ = lemma("gzip_finish_capacity",
    "∀ cap : Num, ∀ witness : Bool, ∀ a : DecodeResult, ∀ b : DecodeResult, ∀ input : \{bs}, capacity_agrees(cap,witness,a,b) → capacity_agrees(cap,witness,gzip_finish(a,input),gzip_finish(b,input))",
    seq([gz_gen,rw([check,full]),@class.cond_cases_tac,arw([]),gz_strip,
      @logic.subst_vars(),arw([]),@meson.asm_meson_tac(ths([thm("gzip_finish_success")]))]))
  def("gzip_member_witness",
    "gzip_member_witness(input,p,cap) == (∃ h : Num, gzip_parse_header(input,p) == Ok(NIL,h) && overflow_witness(32768,input,8*h,cap))")
  let vars = gz_vars+"∀ cap : Num, "
  let success = vars+"∀ out : \{bs}, ∀ k : Num, "
  let ins = "(input : \{bs})"
  let pos = "(p : Num)"
  let cap = "(cap : Num)"
  let a = "gzip_member_at(NONE,input,p)"
  let b = "gzip_member_at(SOME(cap),input,p)"
  let w = "gzip_member_witness(input,p,cap)"
  let _ = lemma("gzip_member_agrees",vars+"capacity_agrees(cap,\{w},\{a},\{b})",
    seq([gz_gen,@tactics.mp_tac(at("gzip_header_cases",[ins,pos])),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      arw([thm("gzip_member_at"),thm("gzip_body"),thm("gzip_member_witness")]+rr),
      @tactics.first(@list.List([
        @logic.solve(rw([check]+rr)),
        seq([@tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
          @tactics.match_mp_tac(thm("gzip_finish_capacity")),
          @tactics.match_mp_tac(thm("flate_finish_capacity")),
          @tactics.match_accept_tac(thm("inflate_capacity"))]),
      ]))]))
  let intro = seq([gz_gen,@tactics.disch_tac,@tactics.mp_tac(at("gzip_member_agrees",[ins,pos,cap]))])
  let ok = "Ok(out,k)"
  let exact = "if LENGTH(out) <= cap { \{ok} } else { OutputFull }"
  let _ = lemma("gzip_at_capacity",success+"\{a} == \{ok} → \{b} == (\{exact})",
    seq([intro,rw([check]),@class.cond_cases_tac,arw([]),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @class.asm_cases_tac(tm("LENGTH((out : \{bs})) <= \{cap}")),arw([]),
      @meson.asm_meson_tac(ths([@arith.thm("NOT_LE")]))]))
  let _ = lemma("gzip_at_success",success+"\{b} == \{ok} → \{a} == \{ok} && LENGTH(out) <= cap",
    seq([intro,arw([check]+rr),@meson.meson_tac(ths([]))]))
  let _ = lemma("gzip_at_full",vars+"\{b} == OutputFull → \{w}",
    seq([intro,arw([check]),@meson.meson_tac(ths([]))]))
  let top = "∀ input : \{bs}, ∀ cap : Num, "
  let _ = lemma("gzip_member_capacity",
    top+"∀ out : \{bs}, ∀ k : Num, spec_gzip_member(input) == \{ok} → spec_gzip_member_into(input,cap) == (\{exact})",
    seq([rw([thm("spec_gzip_member"),thm("spec_gzip_member_into")]),gz_gen,
      @tactics.match_accept_tac(thm("gzip_at_capacity"))]),kind="theorem")
  let _ = lemma("gzip_member_overflow_witness",
    top+"spec_gzip_member_into(input,cap) == OutputFull → gzip_member_witness(input,0,cap)",
    seq([rw([thm("spec_gzip_member_into")]),gz_gen,@tactics.match_accept_tac(thm("gzip_at_full"))]),kind="theorem")
  gzip_concat_capacity()
}
