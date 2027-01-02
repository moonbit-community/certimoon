// Independent statements for the release audit. This file does not
// inspect proof conclusions, specialize theorems or call the proof's
// statement builders. All 14 `#hol.wat` source inline-WAT roots are
// built directly via `@quote` and `@wasm.WasmFunc::code_term()`.

///|
fn rel_w32(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("Word[32]")))
}

///|
fn rel_bytes(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Word[8]]")))
}

///|
fn rel_num(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("Num")))
}

///|
fn rel_frame() -> @kernel.Term raise {
  @kernel.mk_var(
    "fp",
    @quote.elab_type(
      @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
    ),
  )
}

///|
fn expected_gzip_source_contract(
  native_q : @quote.Quote,
  code_q : @quote.Quote,
  param_count : Int,
  local_count : Int,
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
  let ts = @lists.mk_list(
    @list.List(Array::make(local_count, i32_ty)),
    valtype_ty,
  )
  let zeros = @proofutil.value_list(
    Array::make(
      local_count,
      @quote.elab_term(@quote.q("V_num(ConstInt32(word(0)))")),
    ),
  )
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
fn expected_preflight_source_total() -> @kernel.Term raise {
  expected_gzip_source_contract(
    @quote.q("gzip_preflight_source_native(inst)"),
    @quote.q("gzip_preflight_source_code"),
    2,
    0,
    [rel_w32("nw"), rel_w32("nt"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(nw)),V_num(ConstInt32(nt))] &&
        #|fp(gs,ms,h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(ggate(nw,nt)))] &&
        #|fp(gs,ms,h)
      ),
    ),
    @quote.q("6"),
  )
}

///|
fn expected_fixed_source_total() -> @kernel.Term raise {
  expected_gzip_source_contract(
    @quote.q("gzip_fixed_source_native(inst)"),
    @quote.q("gzip_fixed_source_code"),
    3,
    1,
    [rel_w32("src"), rel_bytes("input"), rel_num("origin"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [
        #|  V_num(ConstInt32(src)),
        #|  V_num(ConstInt32(word(LENGTH(input)))),
        #|  V_num(ConstInt32(word(origin)))
        #|] &&
        #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
        #| origin <= LENGTH(input)) &&
        #|star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(gindex(gzip_fixed(input,origin))))] &&
        #|star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    @quote.q("73"),
  )
}

///|
fn expected_terminated_source_total() -> @kernel.Term raise {
  expected_gzip_source_contract(
    @quote.q("gzip_terminated_source_native(inst)"),
    @quote.q("gzip_terminated_source_code"),
    5,
    0,
    [
      rel_w32("src"),
      rel_bytes("input"),
      rel_num("origin"),
      rel_num("pos"),
      rel_num("mask"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [
        #|  V_num(ConstInt32(src)),
        #|  V_num(ConstInt32(word(LENGTH(input)))),
        #|  V_num(ConstInt32(word(origin))),
        #|  V_num(ConstInt32(word(pos))),
        #|  V_num(ConstInt32(word(mask)))
        #|] &&
        #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
        #| origin+10 <= pos && pos <= LENGTH(input)) &&
        #|star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(gindex(gzip_string(input,origin,pos,mask))))] &&
        #|star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    @quote.q("28 + 17 * LENGTH(input)"),
  )
}

///|
fn expected_header_count_source_total() -> @kernel.Term raise {
  expected_gzip_source_contract(
    @quote.q("gzip_header_count_source_native(inst)"),
    @quote.q("gzip_header_count_source_code"),
    3,
    0,
    [
      rel_w32("src"),
      rel_bytes("input"),
      rel_num("origin"),
      rel_num("pos"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [
        #|  V_num(ConstInt32(src)),
        #|  V_num(ConstInt32(word(origin))),
        #|  V_num(ConstInt32(word(pos)))
        #|] &&
        #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
        #| origin+10 <= pos && pos <= LENGTH(input)) &&
        #|star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(gzip_count(input,origin,pos))))] &&
        #|star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    @quote.q("9"),
  )
}

///|
fn expected_header_end_source_total() -> @kernel.Term raise {
  expected_gzip_source_contract(
    @quote.q("gzip_header_end_source_native(inst)"),
    @quote.q("gzip_header_end_source_code"),
    5,
    0,
    [
      rel_w32("src"),
      rel_bytes("input"),
      rel_num("origin"),
      rel_num("pos"),
      rel_num("nhead"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [
        #|  V_num(ConstInt32(src)),
        #|  V_num(ConstInt32(word(LENGTH(input)))),
        #|  V_num(ConstInt32(word(pos))),
        #|  V_num(ConstInt32(word(nhead))),
        #|  V_num(ConstInt32(crc32(take(nhead,drop(origin,input)))))
        #|] &&
        #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
        #| origin+10 <= pos && pos <= LENGTH(input) && nhead <= LENGTH(input)) &&
        #|star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(gheader(gzip_checked(input,origin,pos,nhead))))] &&
        #|star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    @quote.q("28"),
  )
}

///|
fn expected_trailer_source_total() -> @kernel.Term raise {
  expected_gzip_source_contract(
    @quote.q("gzip_trailer_source_native(inst)"),
    @quote.q("gzip_trailer_source_code"),
    6,
    3,
    [
      rel_w32("src"),
      rel_w32("work"),
      rel_bytes("input"),
      rel_bytes("out"),
      rel_num("endpos"),
      rel_num("pos"),
      rel_w32("x"),
      rel_w32("y"),
      rel_w32("u"),
      rel_w32("v"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [
        #|  V_num(ConstInt32(src)),
        #|  V_num(ConstInt32(word(LENGTH(input)))),
        #|  V_num(ConstInt32(work)),
        #|  V_num(ConstInt32(word(pos))),
        #|  V_num(ConstInt32(word(LENGTH(out)))),
        #|  V_num(ConstInt32(crc32(out)))
        #|] &&
        #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
        #| endpos <= LENGTH(input)) &&
        #|star(pts(val(src),input),
        #|  star(pts(val(work),serialise_i32(x)),
        #|    star(pts(val(work)+4,serialise_i32(y)),
        #|      star(pts(val(work)+8,serialise_i32(u)),
        #|        star(pts(val(work)+12,serialise_i32(v)),
        #|          star(pts(val(work)+4092,serialise_i32(word(endpos))),
        #|            fp(gs,ms)))))),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(gret(gzip_trailer(input,out,endpos))))] &&
        #|(if endpos+8 <= LENGTH(input) {
        #|  star(pts(val(src),input),
        #|    star(pts(val(work),serialise_i32(word(endpos+8))),
        #|      star(pts(val(work)+4,serialise_i32(gzip_le32(input,endpos))),
        #|        star(pts(val(work)+8,serialise_i32(gzip_le32(input,endpos+4))),
        #|          star(pts(val(work)+12,serialise_i32(word(pos))),
        #|            star(pts(val(work)+4092,serialise_i32(word(endpos))),
        #|              fp(gs,ms)))))))
        #|} else {
        #|  star(pts(val(src),input),
        #|    star(pts(val(work),serialise_i32(x)),
        #|      star(pts(val(work)+4,serialise_i32(y)),
        #|        star(pts(val(work)+8,serialise_i32(u)),
        #|          star(pts(val(work)+12,serialise_i32(v)),
        #|            star(pts(val(work)+4092,serialise_i32(word(endpos))),
        #|              fp(gs,ms)))))))
        #|})(h)
      ),
    ),
    @quote.q("41"),
  )
}

///|
fn expected_consumed_source_total() -> @kernel.Term raise {
  expected_gzip_source_contract(
    @quote.q("gzip_consumed_source_native(inst)"),
    @quote.q("gzip_consumed_source_code"),
    1,
    0,
    [rel_w32("work"), rel_w32("n"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(work))] &&
        #|star(pts(val(work),serialise_i32(n)),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(n))] &&
        #|star(pts(val(work),serialise_i32(n)),fp(gs,ms),h)
      ),
    ),
    @quote.q("2"),
  )
}

///|
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  let code_eq = (q_name : @quote.Quote, func : @wasm.WasmFunc) => {
    @basics.mk_eq(@quote.elab_term(q_name), func.code_term())
  }
  {
    "gzip_preflight_source_code": code_eq(
      @quote.q("gzip_preflight_source_code"),
      preflight_func,
    ),
    "gzip_preflight_source_total": expected_preflight_source_total(),
    "gzip_fixed_source_code": code_eq(
      @quote.q("gzip_fixed_source_code"),
      fixed_func,
    ),
    "gzip_fixed_source_total": expected_fixed_source_total(),
    "gzip_terminated_source_code": code_eq(
      @quote.q("gzip_terminated_source_code"),
      terminated_func,
    ),
    "gzip_terminated_source_total": expected_terminated_source_total(),
    "gzip_header_count_source_code": code_eq(
      @quote.q("gzip_header_count_source_code"),
      header_count_func,
    ),
    "gzip_header_count_source_total": expected_header_count_source_total(),
    "gzip_header_end_source_code": code_eq(
      @quote.q("gzip_header_end_source_code"),
      header_end_func,
    ),
    "gzip_header_end_source_total": expected_header_end_source_total(),
    "gzip_trailer_source_code": code_eq(
      @quote.q("gzip_trailer_source_code"),
      trailer_func,
    ),
    "gzip_trailer_source_total": expected_trailer_source_total(),
    "gzip_consumed_source_code": code_eq(
      @quote.q("gzip_consumed_source_code"),
      consumed_func,
    ),
    "gzip_consumed_source_total": expected_consumed_source_total(),
  }
}
