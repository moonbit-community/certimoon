// Independent statements for the release audit. This file does not
// inspect proof conclusions, specialize theorems or call the proof's
// statement builders.

///|
fn expected_zlib_source_contract(
  native_q : @quote.Quote,
  code_q : @quote.Quote,
  param_count : Int,
  domain_vars : Array[@kernel.Term],
  pre_body_q : @quote.Quote,
  post_body_q : @quote.Quote,
  bound_q : @quote.Quote,
) -> @kernel.Term raise {
  let i32_ty = @quote.elab_term(@quote.q("T_num(T_i32)"))
  let valtype_ty = @kernel.type_of(i32_ty)
  let sig_params = @lists.mk_list(
    @list.List(Array::make(param_count, i32_ty)),
    valtype_ty,
  )
  let sig_results = @lists.mk_list(@list.List([i32_ty]), valtype_ty)
  let ts = @lists.mk_list(@list.List([i32_ty]), valtype_ty)
  let zeros = @proofutil.value_list([
    @quote.elab_term(@quote.q("V_num(ConstInt32(word(0)))")),
  ])
  let fs = @kernel.mk_var("fs", @quote.elab_type(@quote.qty("List[Cl]")))
  let tabs = @kernel.mk_var(
    "tabs",
    @quote.elab_type(@quote.qty("List[(Tab_t,List[V_ref])]")),
  )
  let inst = @kernel.mk_var("inst", @quote.elab_type(@quote.qty("Inst")))
  let args = @kernel.mk_var("args", @quote.elab_type(@quote.qty("List[Value]")))
  let vars = [fs, tabs, inst] + domain_vars + [args]
  let state_vars = [
    @kernel.mk_var("vs", @quote.elab_type(@quote.qty("List[Value]"))),
    @kernel.mk_var("lc", @quote.elab_type(@quote.qty("List[Value]"))),
    @kernel.mk_var("gs", @quote.elab_type(@quote.qty("List[Value]"))),
    @kernel.mk_var("ms", @quote.elab_type(@quote.qty("Num"))),
    @kernel.mk_var(
      "h",
      @quote.elab_type(@quote.qty("(Num) -> Option[Word[8]]")),
    ),
  ]
  let zs = @kernel.mk_var("zs", @kernel.type_of(zeros))
  let pre0 = @basics.list_mk_abs(
    @list.List(state_vars),
    @quote.elab_term(pre_body_q, ctx=vars + state_vars + [zs]),
  )
  let pre = @kernel.vsubst(@list.List([(zeros, zs)]), pre0)
  let post = @basics.list_mk_abs(
    @list.List(state_vars),
    @quote.elab_term(post_body_q, ctx=vars + state_vars),
  )
  let bound = @quote.elab_term(bound_q, ctx=vars)
  let native_tm = @quote.elab_term(native_q, ctx=[inst])
  let code_tm = @quote.elab_term(code_q)

  let nat_v = @kernel.mk_var("nat_v", @kernel.type_of(native_tm))
  let sig_p_v = @kernel.mk_var("sig_p_v", @kernel.type_of(sig_params))
  let sig_r_v = @kernel.mk_var("sig_r_v", @kernel.type_of(sig_results))
  let types = @kernel.mk_var("types", @kernel.type_of(ts))
  let code_v = @kernel.mk_var("code_v", @kernel.type_of(code_tm))
  let pre_v = @kernel.mk_var("pre_v", @kernel.type_of(pre))
  let ret = @kernel.mk_var("ret", @kernel.type_of(post))
  let bnd_v = @kernel.mk_var("bnd_v", @kernel.type_of(bound))
  let contract = @quote.elab_term(
    @quote.q(
      (
        #|nat_v == Func_native(inst,Tf(sig_p_v,sig_r_v),types,code_v) &&
        #|n_zeros(types) == SOME(zs) &&
        #|sl_total_g(
        #|  (addr : Num) =>
        #|  (P : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) =>
        #|  (Q : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) => false,
        #|  fs,tabs,inst,ret,pre_v,code_v,ret,[ret],bnd_v)
      ),
    ),
    ctx=[
      fs, tabs, inst, nat_v, sig_p_v, sig_r_v, types, code_v, zs, pre_v, ret,
      bnd_v,
    ],
  )
  let expected = @kernel.vsubst(
    @list.List([
      (native_tm, nat_v),
      (sig_params, sig_p_v),
      (sig_results, sig_r_v),
      (ts, types),
      (code_tm, code_v),
      (zeros, zs),
      (pre, pre_v),
      (post, ret),
      (bound, bnd_v),
    ]),
    contract,
  )
  @bool.list_mk_forall(@list.List(vars), expected)
}

///|
fn expected_header_source_total() -> @kernel.Term raise {
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let bs_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let fp_ty = @quote.elab_type(
    @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
  )
  expected_zlib_source_contract(
    @quote.q("zlib_header_source_native(inst)"),
    @quote.q("zlib_header_source_code"),
    3,
    [
      @kernel.mk_var("src", w32_ty),
      @kernel.mk_var("nw", w32_ty),
      @kernel.mk_var("input", bs_ty),
      @kernel.mk_var("fp", fp_ty),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [
        #|  V_num(ConstInt32(src)),
        #|  V_num(ConstInt32(word(LENGTH(input)))),
        #|  V_num(ConstInt32(nw))
        #|] &&
        #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296) &&
        #|star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(zhead(input,val(nw))))] &&
        #|star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    @quote.q("52"),
  )
}

///|
fn expected_check_dict_source_total() -> @kernel.Term raise {
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let bs_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let fp_ty = @quote.elab_type(
    @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
  )
  expected_zlib_source_contract(
    @quote.q("zlib_check_dict_source_native(inst)"),
    @quote.q("zlib_check_dict_source_code"),
    4,
    [
      @kernel.mk_var("src", w32_ty),
      @kernel.mk_var("work", w32_ty),
      @kernel.mk_var("has", w32_ty),
      @kernel.mk_var("m2", w32_ty),
      @kernel.mk_var("input", bs_ty),
      @kernel.mk_var("seed", bs_ty),
      @kernel.mk_var("fp", fp_ty),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [
        #|  V_num(ConstInt32(src)),
        #|  V_num(ConstInt32(work)),
        #|  V_num(ConstInt32(has)),
        #|  V_num(ConstInt32(if has == word(0) { word(0) } else { word(adler32(seed)) }))
        #|] &&
        #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
        #| zheader_valid(input) && has_dictionary(input) && !(LENGTH(input) < 6)) &&
        #|star(pts(val(src),input),
        #|  star(pts(val(work)+8,serialise_i32(m2)),fp(gs,ms)),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(zid_result(input,seed,has)))] &&
        #|star(pts(val(src),input),
        #|  star(
        #|    pts(val(work)+8,serialise_i32(
        #|      if zid_ok(input,seed,has) { m2 } else { word(adler_trailer(input,2)) })),
        #|    fp(gs,ms)),h)
      ),
    ),
    @quote.q("29"),
  )
}

///|
fn expected_trailer_source_total() -> @kernel.Term raise {
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let bs_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let fp_ty = @quote.elab_type(
    @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
  )
  expected_zlib_source_contract(
    @quote.q("zlib_trailer_source_native(inst)"),
    @quote.q("zlib_trailer_source_code"),
    4,
    [
      @kernel.mk_var("src", w32_ty),
      @kernel.mk_var("work", w32_ty),
      @kernel.mk_var("n", w32_ty),
      @kernel.mk_var("m0", w32_ty),
      @kernel.mk_var("m1", w32_ty),
      @kernel.mk_var("input", bs_ty),
      @kernel.mk_var("pos", num_ty),
      @kernel.mk_var("fp", fp_ty),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [
        #|  V_num(ConstInt32(src)),
        #|  V_num(ConstInt32(word(LENGTH(input)))),
        #|  V_num(ConstInt32(work)),
        #|  V_num(ConstInt32(n))
        #|] &&
        #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
        #| pos <= LENGTH(input)) &&
        #|star(pts(val(src),input),
        #|  star(pts(val(work),serialise_i32(m0)),
        #|    star(pts(val(work)+4,serialise_i32(m1)),
        #|      star(pts(val(work)+4092,serialise_i32(word(pos))),fp(gs,ms)))),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(if pos+4 <= LENGTH(input) { n } else { word(4294967295) }))] &&
        #|star(pts(val(src),input),
        #|  star(
        #|    pts(val(work),serialise_i32(
        #|      if pos+4 <= LENGTH(input) { word(pos+4) } else { m0 })),
        #|    star(
        #|      pts(val(work)+4,serialise_i32(
        #|        if pos+4 <= LENGTH(input) { word(adler_trailer(input,pos)) } else { m1 })),
        #|      star(pts(val(work)+4092,serialise_i32(word(pos))),fp(gs,ms)))),h)
      ),
    ),
    @quote.q("38"),
  )
}

///|
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  let hdr_code = @quote.elab_term(@quote.q("zlib_header_source_code"))
  let chk_code = @quote.elab_term(@quote.q("zlib_check_dict_source_code"))
  let trl_code = @quote.elab_term(@quote.q("zlib_trailer_source_code"))
  {
    "zlib_header_source_code": @basics.mk_eq(hdr_code, header_func.code_term()),
    "zlib_header_source_total": expected_header_source_total(),
    "zlib_check_dict_source_code": @basics.mk_eq(
      chk_code,
      check_dict_func.code_term(),
    ),
    "zlib_check_dict_source_total": expected_check_dict_source_total(),
    "zlib_trailer_source_code": @basics.mk_eq(
      trl_code,
      trailer_func.code_term(),
    ),
    "zlib_trailer_source_total": expected_trailer_source_total(),
  }
}
