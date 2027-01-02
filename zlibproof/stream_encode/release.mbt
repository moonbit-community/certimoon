// Independent release contracts for the 7 `#hol.wat` source inline-WAT
// memory kernels in `zlib.wasm/raw/stream_encode/memory.wasm.mbt`.
// None of these statements reads any proof conclusions.

///|
fn expected_source_contract(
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
  let ts = @lists.mk_list(@list.List([]), valtype_ty)
  let zeros = @proofutil.value_list([])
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
fn rel_w32(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("Word[32]")))
}

///|
fn rel_bytes(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Word[8]]")))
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
fn expected_address_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_address_source_native(inst)"),
    @quote.q("se_address_source_code"),
    1,
    [rel_w32("p"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p))] &&
        #|fp(gs,ms,h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(p))] &&
        #|fp(gs,ms,h)
      ),
    ),
    @quote.q("1"),
  )
}

///|
fn expected_read_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_read_source_native(inst)"),
    @quote.q("se_read_source_code"),
    2,
    [rel_w32("p"), rel_w32("j"), rel_w32("old"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j))] &&
        #|star(pts(val(word_add(p,j)),serialise_i32(old)),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(old))] &&
        #|star(pts(val(word_add(p,j)),serialise_i32(old)),fp(gs,ms),h)
      ),
    ),
    @quote.q("4"),
  )
}

///|
fn expected_write_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_write_source_native(inst)"),
    @quote.q("se_write_source_code"),
    3,
    [rel_w32("p"), rel_w32("j"), rel_w32("x"), rel_w32("old"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(x))] &&
        #|star(pts(val(word_add(p,j)),serialise_i32(old)),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(0)))] &&
        #|star(pts(val(word_add(p,j)),serialise_i32(x)),fp(gs,ms),h)
      ),
    ),
    @quote.q("5"),
  )
}

///|
fn expected_write_be_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_write_be_source_native(inst)"),
    @quote.q("se_write_be_source_code"),
    3,
    [rel_w32("p"), rel_w32("j"), rel_w32("x"), rel_bytes("old"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(x))] &&
        #|(val(word_add(p,j))+4 <= 4294967296 && LENGTH(old) == 4) &&
        #|star(pts(val(word_add(p,j)),old),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(0)))] &&
        #|star(pts(val(word_add(p,j)),store_be32(val(x))),fp(gs,ms),h)
      ),
    ),
    @quote.q("19"),
  )
}

///|
fn expected_clear_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_clear_source_native(inst)"),
    @quote.q("se_clear_source_code"),
    1,
    [rel_w32("p"), rel_bytes("header"), rel_bytes("work"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p))] &&
        #|(LENGTH(header) == 256 && LENGTH(work) == 24 &&
        #| val(p)+256 <= 4294967296 && val(word_add(p,word(98592)))+24 <= 4294967296) &&
        #|star(pts(val(p),header),star(pts(val(word_add(p,word(98592))),work),fp(gs,ms)),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(0)))] &&
        #|star(pts(val(p),REPLICATE(256,(word(0) : Word[8]))),
        #|  star(pts(val(word_add(p,word(98592))),REPLICATE(24,(word(0) : Word[8]))),fp(gs,ms)),h)
      ),
    ),
    @quote.q("17179869185"),
  )
}

///|
fn expected_copy_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_copy_source_native(inst)"),
    @quote.q("se_copy_source_code"),
    5,
    [
      rel_w32("p"),
      rel_w32("j"),
      rel_w32("src"),
      rel_w32("i"),
      rel_w32("k"),
      rel_bytes("old"),
      rel_bytes("data"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(src)),V_num(ConstInt32(i)),V_num(ConstInt32(k))] &&
        #|(LENGTH(old) == val(k) && LENGTH(data) == val(k) &&
        #| val(word_add(p,j))+val(k) <= 4294967296 && val(word_add(src,i))+val(k) <= 4294967296) &&
        #|((val(word_add(p,j))+val(k) <= ms && val(word_add(src,i))+val(k) <= ms) &&
        #| star(pts(val(word_add(p,j)),old),star(pts(val(word_add(src,i)),data),fp(gs,ms)),h))
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(0)))] &&
        #|star(pts(val(word_add(p,j)),data),star(pts(val(word_add(src,i)),data),fp(gs,ms)),h)
      ),
    ),
    @quote.q("12884901893"),
  )
}

///|
fn expected_write16_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_write16_source_native(inst)"),
    @quote.q("se_write16_source_code"),
    3,
    [rel_w32("p"), rel_w32("j"), rel_w32("x"), rel_bytes("old"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(x))] &&
        #|LENGTH(old) == 2 &&
        #|star(pts(val(word_add(p,j)),old),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(0)))] &&
        #|star(pts(val(word_add(p,j)),store_le16(val(x))),fp(gs,ms),h)
      ),
    ),
    @quote.q("5"),
  )
}

///|
/// The release checker compares these terms against closed kernel
/// theorems. None of these statements depends on proof conclusions.
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  {
    "se_address_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_address_source_code")),
      address_func.code_term(),
    ),
    "se_address_source_total": expected_address_source_total(),
    "se_read_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_read_source_code")),
      read_func.code_term(),
    ),
    "se_read_source_total": expected_read_source_total(),
    "se_write_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_write_source_code")),
      write_func.code_term(),
    ),
    "se_write_source_total": expected_write_source_total(),
    "se_write_be_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_write_be_source_code")),
      write_be_func.code_term(),
    ),
    "se_write_be_source_total": expected_write_be_source_total(),
    "se_clear_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_clear_source_code")),
      clear_func.code_term(),
    ),
    "se_clear_source_total": expected_clear_source_total(),
    "se_copy_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_copy_source_code")),
      copy_func.code_term(),
    ),
    "se_copy_source_total": expected_copy_source_total(),
    "se_write16_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_write16_source_code")),
      write16_func.code_term(),
    ),
    "se_write16_source_total": expected_write16_source_total(),
  }
}
