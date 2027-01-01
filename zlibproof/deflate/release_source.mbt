// Independent statements for the 23 `#hol.wat` inline-WAT DEFLATE source
// kernel theorems (`deflate_<fn>_source_code` and `deflate_<fn>_source_total`).
// Like `release.mbt`, this file does not inspect proof conclusions, specialize
// theorems, call proof statement builders, or use `parse_term` / `code_of_wat`.

///|
fn rel_stars(
  items : Array[@kernel.Term],
  fp : @kernel.Term,
  gs : @kernel.Term,
  ms : @kernel.Term,
  h : @kernel.Term,
) -> @kernel.Term raise {
  let star_op = @quote.elab_term(
    @quote.q(
      "(star : (((Num) -> Option[Word[8]]) -> Bool) -> (((Num) -> Option[Word[8]]) -> Bool) -> ((Num) -> Option[Word[8]]) -> Bool)",
    ),
  )
  let fp_gm = @basics.list_mk_comb(fp, @list.List([gs, ms]))
  let region = items.rev_fold(init=fp_gm, (acc, item) => {
    @basics.list_mk_comb(star_op, @list.List([item, acc]))
  })
  @kernel.mk_comb(region, h)
}

///|
fn mk_i32_source_contract(
  n_params : Int,
  n_locals : Int,
  inst : @kernel.Term,
  args : @kernel.Term,
  vs : @kernel.Term,
  lc : @kernel.Term,
  gs : @kernel.Term,
  ms : @kernel.Term,
  h : @kernel.Term,
  zs_var : @kernel.Term,
  domain_vars : Array[@kernel.Term],
  native_tm : @kernel.Term,
  code_tm : @kernel.Term,
  pre_body : @kernel.Term,
  post_body : @kernel.Term,
  step_bound : @kernel.Term,
) -> @kernel.Term raise {
  let i32_ty = @quote.elab_term(@quote.q("T_num(T_i32)"))
  let valty_ty = @kernel.type_of(i32_ty)
  let param_tys = @lists.mk_list(
    @list.List(Array::make(n_params, i32_ty)),
    valty_ty,
  )
  let res_tys = @lists.mk_list(@list.List([i32_ty]), valty_ty)
  let local_tys = @lists.mk_list(
    @list.List(Array::make(n_locals, i32_ty)),
    valty_ty,
  )
  let zero_val = @quote.elab_term(@quote.q("V_num(ConstInt32(word(0)))"))
  let zeros = @lists.mk_list(
    @list.List(Array::make(n_locals, zero_val)),
    @kernel.type_of(zero_val),
  )
  let fs = @kernel.mk_var("fs", @quote.elab_type(@quote.qty("List[Cl]")))
  let tabs = @kernel.mk_var(
    "tabs",
    @quote.elab_type(@quote.qty("List[(Tab_t,List[V_ref])]")),
  )
  let state_vars = @list.List([vs, lc, gs, ms, h])
  let pre = @basics.list_mk_abs(
    state_vars,
    @kernel.vsubst(@list.List([(zeros, zs_var)]), pre_body),
  )
  let post = @basics.list_mk_abs(state_vars, post_body)
  let p_tys_v = @kernel.mk_var("p_tys_v", @kernel.type_of(param_tys))
  let r_tys_v = @kernel.mk_var("r_tys_v", @kernel.type_of(res_tys))
  let l_tys_v = @kernel.mk_var("l_tys_v", @kernel.type_of(local_tys))
  let native_v = @kernel.mk_var("native_v", @kernel.type_of(native_tm))
  let code_v = @kernel.mk_var("code_v", @kernel.type_of(code_tm))
  let pre_v = @kernel.mk_var("pre_v", @kernel.type_of(pre))
  let post_v = @kernel.mk_var("post_v", @kernel.type_of(post))
  let step_v = @kernel.mk_var("step_v", @kernel.type_of(step_bound))
  let template = @quote.elab_term(
    @quote.q(
      (
        #|native_v == Func_native(inst,Tf(p_tys_v,r_tys_v),l_tys_v,code_v) &&
        #|n_zeros(l_tys_v) == SOME(zs) &&
        #|sl_total_g(
        #|  (addr : Num) =>
        #|  (P : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) =>
        #|  (Q : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) => false,
        #|  fs,tabs,inst,post_v,pre_v,code_v,post_v,[post_v],step_v)
      ),
    ),
    ctx=[
      fs, tabs, inst, zs_var, p_tys_v, r_tys_v, l_tys_v, native_v, code_v,
      pre_v, post_v, step_v,
    ],
  )
  let body = @kernel.vsubst(
    @list.List([
      (param_tys, p_tys_v),
      (res_tys, r_tys_v),
      (local_tys, l_tys_v),
      (zeros, zs_var),
      (native_tm, native_v),
      (code_tm, code_v),
      (pre, pre_v),
      (post, post_v),
      (step_bound, step_v),
    ]),
    template,
  )
  @bool.list_mk_forall(@list.List([fs, tabs, inst] + domain_vars + [args]), body)
}

///|
priv struct RelEnv {
  inst : @kernel.Term
  args : @kernel.Term
  vs : @kernel.Term
  lc : @kernel.Term
  gs : @kernel.Term
  ms : @kernel.Term
  h : @kernel.Term
  zs : @kernel.Term
  fp : @kernel.Term
}

///|
fn mk_rel_env() -> RelEnv raise {
  let val_list_ty = @quote.elab_type(@quote.qty("List[Value]"))
  {
    inst: @kernel.mk_var("inst", @quote.elab_type(@quote.qty("Inst"))),
    args: @kernel.mk_var("args", val_list_ty),
    vs: @kernel.mk_var("vs", val_list_ty),
    lc: @kernel.mk_var("lc", val_list_ty),
    gs: @kernel.mk_var("gs", val_list_ty),
    ms: @kernel.mk_var("ms", @quote.elab_type(@quote.qty("Num"))),
    h: @kernel.mk_var(
      "h",
      @quote.elab_type(@quote.qty("(Num) -> Option[Word[8]]")),
    ),
    zs: @kernel.mk_var("zs", val_list_ty),
    fp: @kernel.mk_var(
      "fp",
      @quote.elab_type(
        @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
      ),
    ),
  }
}

///|
fn RelEnv::base_ctx(self : RelEnv) -> Array[@kernel.Term] {
  [
    self.inst,
    self.args,
    self.vs,
    self.lc,
    self.gs,
    self.ms,
    self.h,
    self.zs,
    self.fp,
  ]
}

///|
fn expected_ptr_source_total(is_output : Bool) -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let p = @kernel.mk_var("p", w32_ty)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let domain_vars = [p, zfact, e.fp]
  let ctx = e.base_ctx() + [p, zfact]
  let native_tm = if is_output {
    @quote.elab_term(@quote.q("deflate_output_ptr_source_native(inst)"), ctx~)
  } else {
    @quote.elab_term(@quote.q("deflate_source_ptr_source_native(inst)"), ctx~)
  }
  let code_tm = if is_output {
    @quote.elab_term(@quote.q("deflate_output_ptr_source_code"))
  } else {
    @quote.elab_term(@quote.q("deflate_source_ptr_source_code"))
  }
  let pre_body = @quote.elab_term(
    @quote.q(
      "vs == NIL && lc == APPEND(args,zs) && args == [V_num(ConstInt32(p))] && zfact && fp(gs,ms,h)",
    ),
    ctx~,
  )
  let post_body = @quote.elab_term(
    @quote.q("vs == [V_num(ConstInt32(p))] && zfact && fp(gs,ms,h)"),
    ctx~,
  )
  mk_i32_source_contract(
    1,
    0,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    native_tm,
    code_tm,
    pre_body,
    post_body,
    @quote.elab_term(@quote.q("(1 : Num)")),
  )
}

///|
fn expected_end_view_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let view = @kernel.mk_var("view", w32_ty)
  let res = @kernel.mk_var("res", w32_ty)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let domain_vars = [view, res, zfact, e.fp]
  let ctx = e.base_ctx() + [view, res, zfact]
  mk_i32_source_contract(
    2,
    0,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_end_view_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_end_view_source_code")),
    @quote.elab_term(
      @quote.q(
        "vs == NIL && lc == APPEND(args,zs) && args == [V_num(ConstInt32(view)),V_num(ConstInt32(res))] && zfact && fp(gs,ms,h)",
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q("vs == [V_num(ConstInt32(res))] && zfact && fp(gs,ms,h)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(1 : Num)")),
  )
}

///|
fn expected_block_size_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let xs = @kernel.mk_var("xs", @quote.elab_type(@quote.qty("List[Word[8]]")))
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let domain_vars = [xs, zfact, e.fp]
  let ctx = e.base_ctx() + [xs, zfact]
  mk_i32_source_contract(
    1,
    0,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_block_size_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_block_size_source_code")),
    @quote.elab_term(
      @quote.q(
        "vs == NIL && lc == APPEND(args,zs) && args == [V_num(ConstInt32(word(LENGTH(xs))))] && (zfact && LENGTH(xs) < 2147483648) && fp(gs,ms,h)",
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        "vs == [V_num(ConstInt32(word(LENGTH(enc_part(xs)))))] && zfact && fp(gs,ms,h)",
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(4 : Num)")),
  )
}

///|
fn expected_history_size_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let hlen = @kernel.mk_var("hlen", num_ty)
  let idx = @kernel.mk_var("idx", num_ty)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let domain_vars = [hlen, idx, zfact, e.fp]
  let ctx = e.base_ctx() + [hlen, idx, zfact]
  mk_i32_source_contract(
    2,
    0,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_history_size_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_history_size_source_code")),
    @quote.elab_term(
      @quote.q(
        "vs == NIL && lc == APPEND(args,zs) && args == [V_num(ConstInt32(word(hlen))),V_num(ConstInt32(word(idx)))] && (zfact && hlen < 2147483648 && idx < 2147483648 && (!(idx == 0) → 32768 <= idx)) && fp(gs,ms,h)",
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        "vs == [V_num(ConstInt32(word(if idx == 0 && hlen < 32768 { hlen } else { 32768 })))] && zfact && fp(gs,ms,h)",
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(7 : Num)")),
  )
}

///|
fn expected_history_ptr_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let hp = @kernel.mk_var("hp", w32_ty)
  let hlen = @kernel.mk_var("hlen", num_ty)
  let src = @kernel.mk_var("src", w32_ty)
  let idx = @kernel.mk_var("idx", num_ty)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let domain_vars = [hp, hlen, src, idx, zfact, e.fp]
  let ctx = e.base_ctx() + [hp, hlen, src, idx, zfact]
  mk_i32_source_contract(
    4,
    0,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_history_ptr_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_history_ptr_source_code")),
    @quote.elab_term(
      @quote.q(
        "vs == NIL && lc == APPEND(args,zs) && args == [V_num(ConstInt32(hp)),V_num(ConstInt32(word(hlen))),V_num(ConstInt32(src)),V_num(ConstInt32(word(idx)))] && (zfact && hlen < 2147483648 && idx < 2147483648 && (!(idx == 0) → 32768 <= idx)) && fp(gs,ms,h)",
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        "vs == [V_num(ConstInt32(if idx == 0 { word_add(hp,word(hlen-32768)) } else { word_add(src,word(idx-32768)) }))] && zfact && fp(gs,ms,h)",
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(13 : Num)")),
  )
}

///|
fn expected_add_cl_leaf_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let queue = @kernel.mk_var("queue", w32_ty)
  let freq = @kernel.mk_var("freq", w32_ty)
  let leaf = @kernel.mk_var("leaf", w32_ty)
  let old = @kernel.mk_var("old", w32_ty)
  let domain_vars = [queue, freq, leaf, old, e.fp]
  let ctx = e.base_ctx() + [queue, freq, leaf, old]
  mk_i32_source_contract(
    2,
    1,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_add_cl_leaf_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_add_cl_leaf_source_code")),
    @quote.elab_term(
      @quote.q(
        "vs == NIL && lc == APPEND(args,zs) && args == [V_num(ConstInt32(queue)),V_num(ConstInt32(freq))] && star(pts(val(queue),serialise_i32(leaf)),star(pts(val(word_add(freq,word_jshl(wasm_bool(word_and(leaf,word(511)) == word(0)),word(2)))),serialise_i32(old)),fp(gs,ms)),h)",
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        "vs == [V_num(ConstInt32(word(1)))] && star(pts(val(queue),serialise_i32(leaf)),star(pts(val(word_add(freq,word_jshl(wasm_bool(word_and(leaf,word(511)) == word(0)),word(2)))),serialise_i32(word(1))),fp(gs,ms)),h)",
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(10 : Num)")),
  )
}

///|
fn expected_end_zlib_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let bytes_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let dst = @kernel.mk_var("dst", w32_ty)
  let buf = @kernel.mk_var("buf", bytes_ty)
  let prefix = @kernel.mk_var("prefix", bytes_ty)
  let work = @kernel.mk_var("work", w32_ty)
  let id = @kernel.mk_var("id", @quote.elab_type(@quote.qty("Num")))
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let domain_vars = [dst, buf, prefix, work, id, zfact, e.fp]
  let ctx = e.base_ctx() + [dst, buf, prefix, work, id, zfact]
  mk_i32_source_contract(
    5,
    0,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_end_zlib_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_end_zlib_source_code")),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(dst)),V_num(ConstInt32(word(LENGTH(prefix)))),V_num(ConstInt32(word(LENGTH(buf)))),V_num(ConstInt32(word(id))),V_num(ConstInt32(work))] &&
          #|(zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && LENGTH(prefix) <= LENGTH(buf) && id < 4294967296) &&
          #|star(enc_out(dst,buf,prefix),star(pts(val(work)+4,serialise_i32(word(LENGTH(prefix)))),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(if LENGTH(prefix)+4 <= LENGTH(buf) { word(LENGTH(prefix)+4) } else { word(4294967294) }))] &&
          #|zfact &&
          #|star(
          #|  enc_out(dst,buf,if LENGTH(prefix)+4 <= LENGTH(buf) { APPEND(prefix,store_be32(id)) } else { prefix }),
          #|  star(
          #|    pts(val(work)+4,serialise_i32(word(LENGTH(if LENGTH(prefix)+4 <= LENGTH(buf) { APPEND(prefix,store_be32(id)) } else { prefix })))),
          #|    fp(gs,ms)),
          #|  h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(35 : Num)")),
  )
}

///|
fn expected_end_gzip_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let bytes_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let dst = @kernel.mk_var("dst", w32_ty)
  let buf = @kernel.mk_var("buf", bytes_ty)
  let prefix = @kernel.mk_var("prefix", bytes_ty)
  let work = @kernel.mk_var("work", w32_ty)
  let crc = @kernel.mk_var("crc", w32_ty)
  let n = @kernel.mk_var("n", w32_ty)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let domain_vars = [dst, buf, prefix, work, crc, n, zfact, e.fp]
  let ctx = e.base_ctx() + [dst, buf, prefix, work, crc, n, zfact]
  mk_i32_source_contract(
    6,
    0,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_end_gzip_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_end_gzip_source_code")),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(dst)),V_num(ConstInt32(word(LENGTH(prefix)))),V_num(ConstInt32(word(LENGTH(buf)))),V_num(ConstInt32(crc)),V_num(ConstInt32(n)),V_num(ConstInt32(work))] &&
          #|(zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && LENGTH(prefix) <= LENGTH(buf)) &&
          #|star(enc_out(dst,buf,prefix),star(pts(val(work)+4,serialise_i32(word(LENGTH(prefix)))),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(if LENGTH(prefix)+8 <= LENGTH(buf) { word(LENGTH(prefix)+8) } else { word(4294967294) }))] &&
          #|zfact &&
          #|star(
          #|  enc_out(dst,buf,if LENGTH(prefix)+8 <= LENGTH(buf) { APPEND(prefix,APPEND(serialise_i32(crc),serialise_i32(n))) } else { prefix }),
          #|  star(
          #|    pts(val(work)+4,serialise_i32(word(LENGTH(if LENGTH(prefix)+8 <= LENGTH(buf) { APPEND(prefix,APPEND(serialise_i32(crc),serialise_i32(n))) } else { prefix })))),
          #|    fp(gs,ms)),
          #|  h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(58 : Num)")),
  )
}

///|
fn expected_begin_frame_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let dst = @kernel.mk_var("dst", w32_ty)
  let buf = @kernel.mk_var("buf", @quote.elab_type(@quote.qty("List[Word[8]]")))
  let size = @kernel.mk_var("size", num_ty)
  let id = @kernel.mk_var("id", num_ty)
  let work = @kernel.mk_var("work", w32_ty)
  let m0 = @kernel.mk_var("m0", w32_ty)
  let m1 = @kernel.mk_var("m1", w32_ty)
  let m2 = @kernel.mk_var("m2", w32_ty)
  let m3 = @kernel.mk_var("m3", w32_ty)
  let m4 = @kernel.mk_var("m4", w32_ty)
  let m5 = @kernel.mk_var("m5", w32_ty)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let domain_vars = [
    dst, buf, size, id, work, m0, m1, m2, m3, m4, m5, zfact, e.fp,
  ]
  let ctx = e.base_ctx() +
    [dst, buf, size, id, work, m0, m1, m2, m3, m4, m5, zfact]
  let pre_mem = rel_stars(
    [
      @quote.elab_term(@quote.q("enc_out(dst,buf,NIL)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(work),serialise_i32(m0))"), ctx~),
      @quote.elab_term(@quote.q("pts(val(work)+4,serialise_i32(m1))"), ctx~),
      @quote.elab_term(@quote.q("pts(val(work)+8,serialise_i32(m2))"), ctx~),
      @quote.elab_term(@quote.q("pts(val(work)+12,serialise_i32(m3))"), ctx~),
      @quote.elab_term(@quote.q("pts(val(work)+16,serialise_i32(m4))"), ctx~),
      @quote.elab_term(@quote.q("pts(val(work)+20,serialise_i32(m5))"), ctx~),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let post_mem = rel_stars(
    [
      @quote.elab_term(
        @quote.q(
          "enc_out(dst,buf,if LENGTH(buf) < size { NIL } else { enc_head(size,id) })",
        ),
        ctx~,
      ),
      @quote.elab_term(@quote.q("pts(val(work),serialise_i32(word(0)))"), ctx~),
      @quote.elab_term(
        @quote.q(
          "pts(val(work)+4,serialise_i32(word(if LENGTH(buf) < size { 0 } else { size })))",
        ),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("pts(val(work)+8,serialise_i32(word(0)))"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("pts(val(work)+12,serialise_i32(word(0)))"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("pts(val(work)+16,serialise_i32(word(0)))"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("pts(val(work)+20,serialise_i32(word(0)))"),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let mem_v = @kernel.mk_var("mem_v", @kernel.bool_ty)
  mk_i32_source_contract(
    5,
    0,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_begin_frame_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_begin_frame_source_code")),
    @kernel.vsubst(
      @list.List([(pre_mem, mem_v)]),
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,zs) &&
            #|args == [V_num(ConstInt32(dst)),V_num(ConstInt32(word(LENGTH(buf)))),V_num(ConstInt32(word(size))),V_num(ConstInt32(word(id))),V_num(ConstInt32(work))] &&
            #|(zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && id < 4294967296 && enc_size(size)) &&
            #|mem_v
          ),
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    @kernel.vsubst(
      @list.List([(post_mem, mem_v)]),
      @quote.elab_term(
        @quote.q(
          "vs == [V_num(ConstInt32(if LENGTH(buf) < size { word(4294967294) } else { word(size) }))] && zfact && mem_v",
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    @quote.elab_term(@quote.q("(79 : Num)")),
  )
}

///|
fn expected_trim_lengths_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let lens = @kernel.mk_var("lens", @quote.elab_type(@quote.qty("Word[32]")))
  let slots = @kernel.mk_var(
    "slots",
    @quote.elab_type(@quote.qty("List[Word[32]]")),
  )
  let lower = @kernel.mk_var("lower", @quote.elab_type(@quote.qty("Num")))
  let domain_vars = [lens, slots, lower, e.fp]
  let ctx = e.base_ctx() + [lens, slots, lower]
  mk_i32_source_contract(
    3,
    0,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_trim_lengths_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_trim_lengths_source_code")),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(lens)),V_num(ConstInt32(word(LENGTH(slots)))),V_num(ConstInt32(word(lower)))] &&
          #|(LENGTH(slots) <= 286 && lower <= LENGTH(slots) && val(lens)+4*LENGTH(slots) <= 4294967296) &&
          #|star(arr(val(lens),slots),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        (
          #|∃ i : Num,
          #|  vs == [V_num(ConstInt32(word(i)))] &&
          #|  (lower <= i && i <= LENGTH(slots)) &&
          #|  star(arr(val(lens),slots),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(4595 : Num)")),
  )
}

///|
fn expected_cl_order_size_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let base = @kernel.mk_var("base", @quote.elab_type(@quote.qty("Word[32]")))
  let scratch0 = @kernel.mk_var(
    "scratch0",
    @quote.elab_type(@quote.qty("List[Word[32]]")),
  )
  let domain_vars = [base, scratch0, e.fp]
  let ctx = e.base_ctx() + [base, scratch0]
  mk_i32_source_contract(
    1,
    2,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(
      @quote.q("deflate_cl_order_size_source_native(inst)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("deflate_cl_order_size_source_code")),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(base))] &&
          #|(val(base)+32768 <= 4294967296 && LENGTH(scratch0) == 8192) &&
          #|star(arr(val(base),scratch0),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        (
          #|∃ i : Num, ∃ scratch : List[Word[32]],
          #|  vs == [V_num(ConstInt32(word(i)))] &&
          #|  (4 <= i && i <= 19) &&
          #|  (LENGTH(scratch) == 8192 && HD(scratch) == HD(scratch0) && enc_cl_ordered(scratch)) &&
          #|  star(arr(val(base),scratch),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(394 : Num)")),
  )
}

///|
fn expected_count_symbols_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let ws_ty = @quote.elab_type(@quote.qty("List[Word[32]]"))
  let tp = @kernel.mk_var("tp", w32_ty)
  let size = @kernel.mk_var("size", @quote.elab_type(@quote.qty("Num")))
  let base = @kernel.mk_var("base", w32_ty)
  let tape = @kernel.mk_var("tape", ws_ty)
  let frontws = @kernel.mk_var("frontws", ws_ty)
  let bins = @kernel.mk_var("bins", ws_ty)
  let endws = @kernel.mk_var("endws", ws_ty)
  let domain_vars = [tp, size, base, tape, frontws, bins, endws, e.fp]
  let ctx = e.base_ctx() + [tp, size, base, tape, frontws, bins, endws]
  mk_i32_source_contract(
    3,
    4,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(
      @quote.q("deflate_count_symbols_source_native(inst)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("deflate_count_symbols_source_code")),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(tp)),V_num(ConstInt32(word(size))),V_num(ConstInt32(base))] &&
          #|((val(base)+32768 <= 4294967296 && LENGTH(tape) == 32768 && val(tp)+131072 <= 4294967296 && size <= 32768) &&
          #| LENGTH(frontws) == 16 && LENGTH(bins) == 340 && LENGTH(endws) == 7836) &&
          #|star(arr(val(base),APPEND(frontws,APPEND(bins,endws))),star(arr(val(tp),tape),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        (
          #|∃ flagw : Word[32], ∃ scratch : List[Word[32]],
          #|  vs == [V_num(ConstInt32(flagw))] &&
          #|  (LENGTH(scratch) == 8192 && HD(scratch) == HD(frontws)) &&
          #|  star(arr(val(base),scratch),star(arr(val(tp),tape),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q("8589934595 + (2 + (size + 1) * 57) + 7 + 0"),
      ctx~,
    ),
  )
}

///|
fn expected_sort_leaves_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let ws_ty = @quote.elab_type(@quote.qty("List[Word[32]]"))
  let freq = @kernel.mk_var("freq", w32_ty)
  let size = @kernel.mk_var("size", @quote.elab_type(@quote.qty("Num")))
  let queue = @kernel.mk_var("queue", w32_ty)
  let scale = @kernel.mk_var("scale", w32_ty)
  let weights0 = @kernel.mk_var("weights0", ws_ty)
  let heads0 = @kernel.mk_var("heads0", ws_ty)
  let domain_vars = [freq, size, queue, scale, weights0, heads0, e.fp]
  let ctx = e.base_ctx() + [freq, size, queue, scale, weights0, heads0]
  mk_i32_source_contract(
    4,
    5,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_sort_leaves_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_sort_leaves_source_code")),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(freq)),V_num(ConstInt32(word(size))),V_num(ConstInt32(queue)),V_num(ConstInt32(scale))] &&
          #|((0 < size && size <= 286 && val(freq)+4*size <= 4294967296 && val(queue)+1144 <= 4294967296) &&
          #| LENGTH(weights0) == size && LENGTH(heads0) == 286) &&
          #|star(arr(val(freq),weights0),star(arr(val(queue),heads0),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        (
          #|∃ e : Num, ∃ weights : List[Word[32]], ∃ slots : List[Word[32]],
          #|  vs == [V_num(ConstInt32(word(4*e)))] &&
          #|  (e <= size && LENGTH(weights) == size && LENGTH(slots) == 286) &&
          #|  star(arr(val(freq),weights),star(arr(val(queue),slots),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(size + 1) * 6648 + 1"), ctx~),
  )
}

///|
fn expected_rle_encode_lengths_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let base = @kernel.mk_var("base", @quote.elab_type(@quote.qty("Word[32]")))
  let nl = @kernel.mk_var("nl", num_ty)
  let nd = @kernel.mk_var("nd", num_ty)
  let scratch0 = @kernel.mk_var(
    "scratch0",
    @quote.elab_type(@quote.qty("List[Word[32]]")),
  )
  let domain_vars = [base, nl, nd, scratch0, e.fp]
  let ctx = e.base_ctx() + [base, nl, nd, scratch0]
  mk_i32_source_contract(
    3,
    9,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(
      @quote.q("deflate_rle_encode_lengths_source_native(inst)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("deflate_rle_encode_lengths_source_code")),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(base)),V_num(ConstInt32(word(nl))),V_num(ConstInt32(word(nd)))] &&
          #|(val(base)+32768 <= 4294967296 && LENGTH(scratch0) == 8192 && 257 <= nl && nl <= 286 && 1 <= nd && nd <= 30) &&
          #|star(arr(val(base),scratch0),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        (
          #|∃ c : Num, ∃ scratch : List[Word[32]],
          #|  vs == [V_num(ConstInt32(word(c)))] &&
          #|  c <= nl+nd &&
          #|  (LENGTH(scratch) == 8192 && HD(scratch) == HD(scratch0)) &&
          #|  star(arr(val(base),scratch),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(25772039912 : Num)")),
  )
}

///|
fn expected_merge_queues_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let ws_ty = @quote.elab_type(@quote.qty("List[Word[32]]"))
  let queue = @kernel.mk_var("queue", w32_ty)
  let leaves = @kernel.mk_var("leaves", num_ty)
  let lens = @kernel.mk_var("lens", w32_ty)
  let size = @kernel.mk_var("size", num_ty)
  let heads0 = @kernel.mk_var("heads0", ws_ty)
  let weights0 = @kernel.mk_var("weights0", ws_ty)
  let domain_vars = [queue, leaves, lens, size, heads0, weights0, e.fp]
  let ctx = e.base_ctx() + [queue, leaves, lens, size, heads0, weights0]
  mk_i32_source_contract(
    4,
    9,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(
      @quote.q("deflate_merge_queues_source_native(inst)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("deflate_merge_queues_source_code")),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(queue)),V_num(ConstInt32(word(4*leaves))),V_num(ConstInt32(lens)),V_num(ConstInt32(word(size)))] &&
          #|((1 <= leaves && leaves <= size && size <= 286 && val(queue)+4608 <= 4294967296 && val(lens)+4*size <= 4294967296) &&
          #| LENGTH(heads0) == 1152 && LENGTH(weights0) == size) &&
          #|star(arr(val(queue),heads0),star(arr(val(lens),weights0),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        (
          #|∃ outw : Word[32], ∃ slots : List[Word[32]], ∃ weights : List[Word[32]],
          #|  vs == [V_num(ConstInt32(outw))] &&
          #|  (LENGTH(slots) == 1152 && LENGTH(weights) == size) &&
          #|  star(arr(val(queue),slots),star(arr(val(lens),weights),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(8590084413 : Num)")),
  )
}

///|
fn expected_prepare_header_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let ws_ty = @quote.elab_type(@quote.qty("List[Word[32]]"))
  let base = @kernel.mk_var("base", @quote.elab_type(@quote.qty("Word[32]")))
  let nl = @kernel.mk_var("nl", num_ty)
  let nd = @kernel.mk_var("nd", num_ty)
  let nc = @kernel.mk_var("nc", num_ty)
  let frontws = @kernel.mk_var("frontws", ws_ty)
  let heads0 = @kernel.mk_var("heads0", ws_ty)
  let domain_vars = [base, nl, nd, nc, frontws, heads0, e.fp]
  let ctx = e.base_ctx() + [base, nl, nd, nc, frontws, heads0]
  mk_i32_source_contract(
    4,
    3,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(
      @quote.q("deflate_prepare_header_source_native(inst)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("deflate_prepare_header_source_code")),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(base)),V_num(ConstInt32(word(nl))),V_num(ConstInt32(word(nd))),V_num(ConstInt32(word(nc)))] &&
          #|(257 <= nl && nl <= 286 && 1 <= nd && nd <= 30 && 4 <= nc && nc <= 19 && val(base)+4688 <= 4294967296 && LENGTH(frontws) == 1152 && LENGTH(heads0) == 20) &&
          #|star(arr(val(base),APPEND(frontws,heads0)),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        (
          #|∃ rc : Word[32], ∃ slots : List[Word[32]],
          #|  vs == [V_num(ConstInt32(rc))] &&
          #|  LENGTH(slots) == 20 &&
          #|  star(arr(val(base),APPEND(frontws,slots)),fp(gs,ms),h) &&
          #|  (!(rc == word(0)) →
          #|     rc == word(1) &&
          #|     !((word_zx(EL(2560,words_bytes(frontws))) : Word[32]) == word(0)) &&
          #|     enc_cl_prefix(frontws,nc,word(14+256*((nl-257)+32*((nd-1)+32*(nc-4)))),19,slots))
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(680 : Num)")),
  )
}

///|
fn expected_price_dynamic_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let nums_ty = @quote.elab_type(@quote.qty("List[Num]"))
  let work = @kernel.mk_var("work", @quote.elab_type(@quote.qty("Word[32]")))
  let tape = @kernel.mk_var(
    "tape",
    @quote.elab_type(@quote.qty("List[Word[32]]")),
  )
  let ll = @kernel.mk_var("ll", nums_ty)
  let dl = @kernel.mk_var("dl", nums_ty)
  let size = @kernel.mk_var("size", num_ty)
  let inputsize = @kernel.mk_var("inputsize", num_ty)
  let headerbits = @kernel.mk_var("headerbits", num_ty)
  let stop = @kernel.mk_var("stop", @kernel.bool_ty)
  let fixedbits = @kernel.mk_var("fixedbits", num_ty)
  let rembits = @kernel.mk_var("rembits", num_ty)
  let domain_vars = [
    work, tape, ll, dl, size, inputsize, headerbits, stop, fixedbits, rembits, e.fp,
  ]
  let ctx = e.base_ctx() +
    [work, tape, ll, dl, size, inputsize, headerbits, stop, fixedbits, rembits]
  let mem = rel_stars(
    [
      @quote.elab_term(@quote.q("arr(val(work)+64,tape)"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+329280,enc_book(ll))"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+330432,enc_book(dl))"), ctx~),
      @quote.elab_term(
        @quote.q("pts(val(work)+327744,serialise_i32(word(fixedbits)))"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("pts(val(work)+12,serialise_i32(word(rembits)))"),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let mem_v = @kernel.mk_var("mem_v", @kernel.bool_ty)
  mk_i32_source_contract(
    7,
    5,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(
      @quote.q("deflate_price_dynamic_source_native(inst)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("deflate_price_dynamic_source_code")),
    @kernel.vsubst(
      @list.List([(mem, mem_v)]),
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,zs) &&
            #|args == [V_num(ConstInt32(work)),V_num(ConstInt32(word(size))),V_num(ConstInt32(word(inputsize))),V_num(ConstInt32(word(LENGTH(ll)))),V_num(ConstInt32(word(LENGTH(dl)))),V_num(ConstInt32(word(headerbits))),V_num(ConstInt32(wasm_bool(stop)))] &&
            #|(val(work)+360512 <= 4294967296 && LENGTH(tape) == 32768 &&
            #| 257 <= LENGTH(ll) && LENGTH(ll) <= 286 && 1 <= LENGTH(dl) && LENGTH(dl) <= 30 &&
            #| enc_shape(ll,15,false) && enc_coded(ll,LENGTH(ll),enc_book(ll)) && LENGTH(enc_book(ll)) == LENGTH(ll) &&
            #| enc_shape(dl,15,true) && enc_coded(dl,LENGTH(dl),enc_book(dl)) && LENGTH(enc_book(dl)) == LENGTH(dl) &&
            #| !(EL(256,ll) == 0) && size <= 32768 && inputsize <= 32768 &&
            #| 29 <= headerbits && headerbits <= 6000 && rembits < 8 && fixedbits < 4294967296) &&
            #|mem_v
          ),
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    @kernel.vsubst(
      @list.List([(mem, mem_v)]),
      @quote.elab_term(
        @quote.q(
          (
            #|∃ rc : Word[32],
            #|  vs == [V_num(ConstInt32(rc))] &&
            #|  (!(rc == word(0)) →
            #|     enc_covered(size,tape,ll,dl) &&
            #|     29 <= headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl) &&
            #|     headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl) <= 2097152 &&
            #|     standard_type(true,rembits,inputsize,fixedbits,headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl)) == 2 &&
            #|     rc == word(FST(fast_cost(stop,rembits,inputsize,headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl))))) &&
            #|  mem_v
          ),
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    @quote.elab_term(@quote.q("(3178641 : Num)")),
  )
}

///|
fn expected_validate_runs_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let nums_ty = @quote.elab_type(@quote.qty("List[Num]"))
  let ws_ty = @quote.elab_type(@quote.qty("List[Word[32]]"))
  let base = @kernel.mk_var("base", @quote.elab_type(@quote.qty("Word[32]")))
  let ll = @kernel.mk_var("ll", nums_ty)
  let dl = @kernel.mk_var("dl", nums_ty)
  let cl = @kernel.mk_var("cl", nums_ty)
  let nc = @kernel.mk_var("nc", num_ty)
  let nr = @kernel.mk_var("nr", num_ty)
  let runsw = @kernel.mk_var("runsw", ws_ty)
  let fields0 = @kernel.mk_var("fields0", ws_ty)
  let ws = @kernel.mk_var("ws", ws_ty)
  let rc = @kernel.mk_var("rc", @quote.elab_type(@quote.qty("Word[32]")))
  let domain_vars = [base, ll, dl, cl, nc, nr, runsw, fields0, e.fp]
  let ctx = e.base_ctx() + [base, ll, dl, cl, nc, nr, runsw, fields0, ws, rc]
  let mem_of = (f_ws : @kernel.Term) => {
    rel_stars(
      [
        @quote.elab_term(@quote.q("arr(val(base)+1536,enc_book(ll))"), ctx~),
        @quote.elab_term(@quote.q("arr(val(base)+2688,enc_book(dl))"), ctx~),
        @quote.elab_term(@quote.q("arr(val(base)+2816,enc_book(cl))"), ctx~),
        @quote.elab_term(@quote.q("arr(val(base)+2892,runsw)"), ctx~),
        @basics.subst(
          @list.List([(f_ws, ws)]),
          @quote.elab_term(@quote.q("arr(val(base)+4608,ws)"), ctx~),
        ),
      ],
      e.fp,
      e.gs,
      e.ms,
      e.h,
    )
  }
  let mem_v = @kernel.mk_var("mem_v", @kernel.bool_ty)
  let post_inner = @kernel.vsubst(
    @list.List([(mem_of(ws), mem_v)]),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(rc))] &&
          #|LENGTH(ws) == 384 &&
          #|(!(rc == word(0)) →
          #|   (∃ total : Num, ∃ fields : List[(Num,Num)],
          #|      rc == word(total) &&
          #|      total <= 14*nr &&
          #|      (∀ b : Num, b <= nc → EL(b,ws) == EL(b,fields0)) &&
          #|      LENGTH(fields) == nr &&
          #|      enc_fields_at(ws,nc+1,fields) &&
          #|      packet_legal(fields) &&
          #|      (∀ p : Num, field_end(fields,p) == p+total) &&
          #|      (∀ ip : List[Word[8]], ∀ p : Num,
          #|         write_fields(fields,ip,p) →
          #|           run_stream(LENGTH(APPEND(ll,dl)),cl,ip,p,NIL,p+total,APPEND(ll,dl))))) &&
          #|mem_v
        ),
      ),
      ctx=ctx + [mem_v],
    ),
  )
  let post_body = [rc, ws].rev_fold(
    init=post_inner,
    (acc, v) => @bool.mk_exists(v, acc),
  )
  mk_i32_source_contract(
    5,
    12,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(
      @quote.q("deflate_validate_runs_source_native(inst)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("deflate_validate_runs_source_code")),
    @kernel.vsubst(
      @list.List([(mem_of(fields0), mem_v)]),
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,zs) &&
            #|args == [V_num(ConstInt32(base)),V_num(ConstInt32(word(LENGTH(ll)))),V_num(ConstInt32(word(LENGTH(dl)))),V_num(ConstInt32(word(nc))),V_num(ConstInt32(word(nr)))] &&
            #|(val(base)+32768 <= 4294967296 && LENGTH(ll) <= 286 && LENGTH(dl) <= 30 &&
            #| enc_shape(ll,15,false) && enc_shape(dl,15,true) &&
            #| LENGTH(cl) == 19 && enc_shape(cl,7,false) && enc_coded(cl,19,enc_book(cl)) &&
            #| LENGTH(runsw) == 429 && 4 <= nc && nc <= 19 && 1 <= nr && nr <= LENGTH(ll)+LENGTH(dl) &&
            #| LENGTH(fields0) == 384) &&
            #|mem_v
          ),
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    post_body,
    @quote.elab_term(@quote.q("(3247677 : Num)")),
  )
}

///|
fn expected_validate_and_assign_codes_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let ws_ty = @quote.elab_type(@quote.qty("List[Word[32]]"))
  let lens = @kernel.mk_var("lens", w32_ty)
  let ls = @kernel.mk_var("ls", @quote.elab_type(@quote.qty("List[Num]")))
  let d = @kernel.mk_var("d", @quote.elab_type(@quote.qty("Num")))
  let allow = @kernel.mk_var("allow", @kernel.bool_ty)
  let counts = @kernel.mk_var("counts", w32_ty)
  let weights0 = @kernel.mk_var("weights0", ws_ty)
  let heads0 = @kernel.mk_var("heads0", ws_ty)
  let domain_vars = [lens, ls, d, allow, counts, weights0, heads0, e.fp]
  let ctx = e.base_ctx() + [lens, ls, d, allow, counts, weights0, heads0]
  mk_i32_source_contract(
    5,
    8,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(
      @quote.q("deflate_validate_and_assign_codes_source_native(inst)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("deflate_validate_and_assign_codes_source_code")),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(lens)),V_num(ConstInt32(word(LENGTH(ls)))),V_num(ConstInt32(word(d))),V_num(ConstInt32(wasm_bool(allow))),V_num(ConstInt32(counts))] &&
          #|((enc_depth(d) && 0 < d && 0 < LENGTH(ls) && LENGTH(ls) <= 286 &&
          #|  ALL((x : Num) => x < 4294967296,ls) && d <= 15 &&
          #|  val(lens)+4*LENGTH(ls) <= 4294967296 && val(counts)+128 <= 4294967296) &&
          #| LENGTH(weights0) == 16 && LENGTH(heads0) == 16) &&
          #|star(arr(val(lens),MAP((x : Num) => word(x),ls)),star(arr(val(counts),weights0),star(arr(val(counts)+64,heads0),fp(gs,ms))),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        (
          #|∃ rc : Word[32], ∃ weights : List[Word[32]], ∃ bins : List[Word[32]], ∃ slots : List[Word[32]],
          #|  vs == [V_num(ConstInt32(rc))] &&
          #|  (LENGTH(weights) == LENGTH(ls) && LENGTH(bins) == 16 && LENGTH(slots) == 16) &&
          #|  (!(rc == word(0)) → enc_shape(ls,d,allow) && enc_coded(ls,LENGTH(ls),weights)) &&
          #|  star(arr(val(lens),weights),star(arr(val(counts),bins),star(arr(val(counts)+64,slots),fp(gs,ms))),h)
        ),
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("(8590030304 : Num)")),
  )
}

///|
fn expected_emit_dynamic_block_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let ws_ty = @quote.elab_type(@quote.qty("List[Word[32]]"))
  let nums_ty = @quote.elab_type(@quote.qty("List[Num]"))
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let bytes_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let work = @kernel.mk_var("work", w32_ty)
  let cmds = @kernel.mk_var("cmds", ws_ty)
  let pool = @kernel.mk_var("pool", ws_ty)
  let ll = @kernel.mk_var("ll", nums_ty)
  let dl = @kernel.mk_var("dl", nums_ty)
  let headerw = @kernel.mk_var("headerw", ws_ty)
  let numhdr = @kernel.mk_var("numhdr", num_ty)
  let wire = @kernel.mk_var("wire", bytes_ty)
  let carry = @kernel.mk_var("carry", num_ty)
  let rembits = @kernel.mk_var("rembits", num_ty)
  let dst = @kernel.mk_var("dst", w32_ty)
  let buf = @kernel.mk_var("buf", bytes_ty)
  let v2 = @kernel.mk_var("v2", w32_ty)
  let v5 = @kernel.mk_var("v5", w32_ty)
  let stop = @kernel.mk_var("stop", @kernel.bool_ty)
  let prefix = @kernel.mk_var("prefix", bytes_ty)
  let lower = @kernel.mk_var("lower", num_ty)
  let upper = @kernel.mk_var("upper", num_ty)
  let fields = @kernel.mk_var(
    "fields",
    @quote.elab_type(@quote.qty("List[(Num,Num)]")),
  )
  let m0 = @kernel.mk_var("m0", w32_ty)
  let m1 = @kernel.mk_var("m1", w32_ty)
  let m4 = @kernel.mk_var("m4", w32_ty)
  let m5 = @kernel.mk_var("m5", w32_ty)
  let domain_vars = [
    work, cmds, pool, ll, dl, headerw, numhdr, wire, carry, rembits, dst, buf,
    v2, v5, stop, prefix, lower, upper, fields, m0, m1, m4, m5, e.fp,
  ]
  let ctx = e.base_ctx() +
    [
      work, cmds, pool, ll, dl, headerw, numhdr, wire, carry, rembits, dst, buf,
      v2, v5, stop, prefix, lower, upper, fields, m0, m1, m4, m5,
    ]
  let pre_mem = rel_stars(
    [
      @quote.elab_term(@quote.q("pts(val(work),serialise_i32(m0))"), ctx~),
      @quote.elab_term(@quote.q("pts(val(work)+4,serialise_i32(m1))"), ctx~),
      @quote.elab_term(
        @quote.q("pts(val(work)+8,serialise_i32(word(upper)))"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("pts(val(work)+12,serialise_i32(word(lower)))"),
        ctx~,
      ),
      @quote.elab_term(@quote.q("pts(val(work)+16,serialise_i32(m4))"), ctx~),
      @quote.elab_term(@quote.q("pts(val(work)+20,serialise_i32(m5))"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+64,APPEND(cmds,pool))"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+329280,enc_book(ll))"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+330432,enc_book(dl))"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+332352,headerw)"), ctx~),
      @quote.elab_term(@quote.q("enc_out(dst,buf,prefix)"), ctx~),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let post_mem = rel_stars(
    [
      @quote.elab_term(
        @quote.q("pts(val(work),serialise_i32(word_add(m0,v2)))"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("pts(val(work)+4,serialise_i32(word_add(m1,v5)))"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q(
          "pts(val(work)+8,serialise_i32(word(if stop { 0 } else { carry })))",
        ),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q(
          "pts(val(work)+12,serialise_i32(word(if stop { 0 } else { rembits })))",
        ),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("pts(val(work)+16,serialise_i32(word(LENGTH(cmds))))"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("pts(val(work)+20,serialise_i32(word(2)))"),
        ctx~,
      ),
      @quote.elab_term(@quote.q("arr(val(work)+64,APPEND(cmds,pool))"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+329280,enc_book(ll))"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+330432,enc_book(dl))"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+332352,headerw)"), ctx~),
      @quote.elab_term(
        @quote.q(
          "enc_out(dst,buf,if stop && !(rembits == 0) { APPEND(wire,[word(carry)]) } else { wire })",
        ),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let mem_v = @kernel.mk_var("mem_v", @kernel.bool_ty)
  mk_i32_source_contract(
    7,
    11,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(
      @quote.q("deflate_emit_dynamic_block_source_native(inst)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("deflate_emit_dynamic_block_source_code")),
    @kernel.vsubst(
      @list.List([(pre_mem, mem_v)]),
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,zs) &&
            #|args == [V_num(ConstInt32(work)),V_num(ConstInt32(word(LENGTH(cmds)))),V_num(ConstInt32(v2)),V_num(ConstInt32(word(numhdr))),V_num(ConstInt32(word_add(dst,word(LENGTH(prefix))))),V_num(ConstInt32(v5)),V_num(ConstInt32(wasm_bool(stop)))] &&
            #|((lower < 8 && upper < EXP(2,lower)) &&
            #| (LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && LENGTH(wire) <= LENGTH(buf) &&
            #|  val(work)+360512 <= 4294967296 && LENGTH(cmds)+LENGTH(pool) == 32768 &&
            #|  LENGTH(ll) <= 286 && LENGTH(dl) <= 30 && LENGTH(headerw) == 384 && numhdr <= 384) &&
            #| (stop && !(rembits == 0) → LENGTH(wire) < LENGTH(buf)) &&
            #| LENGTH(fields) <= 131457 &&
            #| enc_supply(fields,headerw,numhdr,cmds,ll,dl,0,0,false,word(0),0,0) &&
            #| enc_backlog(prefix,lower+3,upper+EXP(2,lower)*((if stop { 1 } else { 0 })+4),fields,wire,carry,rembits)) &&
            #|mem_v
          ),
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    @kernel.vsubst(
      @list.List([(post_mem, mem_v)]),
      @quote.elab_term(
        @quote.q("vs == [V_num(ConstInt32(v5))] && mem_v"),
        ctx=ctx + [mem_v],
      ),
    ),
    @quote.elab_term(@quote.q("(25108530 : Num)")),
  )
}

///|
fn expected_standard_scan_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let ws_ty = @quote.elab_type(@quote.qty("List[Word[32]]"))
  let bytes_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let dst = @kernel.mk_var("dst", w32_ty)
  let buf = @kernel.mk_var("buf", bytes_ty)
  let wire = @kernel.mk_var("wire", bytes_ty)
  let carry = @kernel.mk_var("carry", num_ty)
  let rembits = @kernel.mk_var("rembits", num_ty)
  let hp = @kernel.mk_var("hp", w32_ty)
  let hist = @kernel.mk_var("hist", bytes_ty)
  let src = @kernel.mk_var("src", w32_ty)
  let xs = @kernel.mk_var("xs", bytes_ty)
  let stop = @kernel.mk_var("stop", @kernel.bool_ty)
  let work = @kernel.mk_var("work", w32_ty)
  let m0 = @kernel.mk_var("m0", w32_ty)
  let m1 = @kernel.mk_var("m1", w32_ty)
  let m4 = @kernel.mk_var("m4", w32_ty)
  let m5 = @kernel.mk_var("m5", w32_ty)
  let tape0 = @kernel.mk_var("tape0", ws_ty)
  let heads0 = @kernel.mk_var("heads0", ws_ty)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let links0 = @kernel.mk_var("links0", ws_ty)
  let saved = @kernel.mk_var("saved", w32_ty)
  let ts = @kernel.mk_var(
    "ts",
    @quote.elab_type(@quote.qty("List[FixedToken]")),
  )
  let pool = @kernel.mk_var("pool", ws_ty)
  let slots = @kernel.mk_var("slots", ws_ty)
  let links = @kernel.mk_var("links", ws_ty)
  let domain_vars = [
    dst, buf, wire, carry, rembits, hp, hist, src, xs, stop, work, m0, m1, m4,
    m5, tape0, heads0, zfact, links0, saved, e.fp,
  ]
  let ctx = e.base_ctx() +
    [
      dst, buf, wire, carry, rembits, hp, hist, src, xs, stop, work, m0, m1, m4,
      m5, tape0, heads0, zfact, links0, saved, ts, pool, slots, links,
    ]
  let ctl = [
    @quote.elab_term(@quote.q("pts(val(work),serialise_i32(m0))"), ctx~),
    @quote.elab_term(@quote.q("pts(val(work)+4,serialise_i32(m1))"), ctx~),
    @quote.elab_term(
      @quote.q("pts(val(work)+8,serialise_i32(word(carry)))"),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q("pts(val(work)+12,serialise_i32(word(rembits)))"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("pts(val(work)+16,serialise_i32(m4))"), ctx~),
    @quote.elab_term(@quote.q("pts(val(work)+20,serialise_i32(m5))"), ctx~),
  ]
  let pre_mem = rel_stars(
    [
      @quote.elab_term(
        @quote.q("pts(val(work)+327744,serialise_i32(saved))"),
        ctx~,
      ),
      @quote.elab_term(@quote.q("arr(val(work)+196672,links0)"), ctx~),
    ] +
    ctl +
    [
      @quote.elab_term(@quote.q("enc_out(dst,buf,wire)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+64,tape0)"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+131136,heads0)"), ctx~),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let post_mem = rel_stars(
    ctl +
    [
      @quote.elab_term(@quote.q("enc_out(dst,buf,wire)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
      @quote.elab_term(
        @quote.q("arr(val(work)+64,APPEND(MAP(enc_token_word,ts),pool))"),
        ctx~,
      ),
      @quote.elab_term(@quote.q("arr(val(work)+131136,slots)"), ctx~),
      @quote.elab_term(@quote.q("arr(val(work)+196672,links)"), ctx~),
      @quote.elab_term(
        @quote.q("pts(val(work)+327744,serialise_i32(word(enc_price(ts))))"),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let mem_v = @kernel.mk_var("mem_v", @kernel.bool_ty)
  let post_body0 = @quote.elab_term(
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(LENGTH(ts))))] &&
        #|(enc_scan(hist,xs,LENGTH(xs),ts) && LENGTH(ts)+LENGTH(pool) == 32768 && LENGTH(slots) == 16384 && LENGTH(links) == 32768) &&
        #|mem_v
      ),
    ),
    ctx=ctx + [mem_v],
  )
  let post_exs = [ts, pool, slots, links].rev_fold(
    init=@kernel.vsubst(@list.List([(post_mem, mem_v)]), post_body0),
    (acc, v) => @bool.mk_exists(v, acc),
  )
  mk_i32_source_contract(
    5,
    26,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(
      @quote.q("deflate_standard_scan_source_native(inst)"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("deflate_standard_scan_source_code")),
    @kernel.vsubst(
      @list.List([(pre_mem, mem_v)]),
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,zs) &&
            #|args == [V_num(ConstInt32(hp)),V_num(ConstInt32(word(LENGTH(hist)))),V_num(ConstInt32(src)),V_num(ConstInt32(word(LENGTH(xs)))),V_num(ConstInt32(work))] &&
            #|((zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && LENGTH(wire) <= LENGTH(buf) && rembits < 8 && carry < EXP(2,rembits)) &&
            #| (LENGTH(hist) <= 32768 && LENGTH(xs) <= 32768 && val(hp)+LENGTH(hist) <= 4294967296 && val(src)+LENGTH(xs) <= 4294967296) &&
            #| val(work)+360512 <= 4294967296 && LENGTH(tape0) == 32768 && LENGTH(heads0) == 16384 && LENGTH(links0) == 32768) &&
            #|mem_v
          ),
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    @bool.mk_conj(zfact, post_exs),
    @quote.elab_term(
      @quote.q(
        "8589934601 + (2 + (LENGTH(hist) + LENGTH(xs) + 1) * 96) + (2 + (2 + (LENGTH(xs) + 1) * 1831729) + 4)",
      ),
      ctx~,
    ),
  )
}

///|
fn expected_basic_block_store_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let bytes_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let dst = @kernel.mk_var("dst", w32_ty)
  let buf = @kernel.mk_var("buf", bytes_ty)
  let prefix = @kernel.mk_var("prefix", bytes_ty)
  let work = @kernel.mk_var("work", w32_ty)
  let hp = @kernel.mk_var("hp", w32_ty)
  let hlen = @kernel.mk_var("hlen", num_ty)
  let src = @kernel.mk_var("src", w32_ty)
  let xs = @kernel.mk_var("xs", bytes_ty)
  let idx = @kernel.mk_var("idx", num_ty)
  let nw = @kernel.mk_var("nw", num_ty)
  let flag = @kernel.mk_var("flag", num_ty)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let domain_vars = [
    dst, buf, prefix, work, hp, hlen, src, xs, idx, nw, flag, zfact, e.fp,
  ]
  let ctx = e.base_ctx() +
    [dst, buf, prefix, work, hp, hlen, src, xs, idx, nw, flag, zfact]
  let pre_mem = rel_stars(
    [
      @quote.elab_term(@quote.q("enc_out(dst,buf,prefix)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(work),serialise_i32(word(idx)))"), ctx~),
      @quote.elab_term(
        @quote.q("pts(val(work)+4,serialise_i32(word(nw)))"),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let post_mem = rel_stars(
    [
      @quote.elab_term(
        @quote.q(
          "enc_out(dst,buf,if LENGTH(prefix)+(LENGTH(xs)+5) <= LENGTH(buf) { APPEND(prefix,store_block(flag,xs)) } else { prefix })",
        ),
        ctx~,
      ),
      @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
      @quote.elab_term(
        @quote.q(
          "pts(val(work),serialise_i32(word(if LENGTH(prefix)+(LENGTH(xs)+5) <= LENGTH(buf) { idx+LENGTH(xs) } else { idx })))",
        ),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q(
          "pts(val(work)+4,serialise_i32(word(if LENGTH(prefix)+(LENGTH(xs)+5) <= LENGTH(buf) { nw+(LENGTH(xs)+5) } else { nw })))",
        ),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let mem_v = @kernel.mk_var("mem_v", @kernel.bool_ty)
  mk_i32_source_contract(
    9,
    29,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_basic_block_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_basic_block_source_code")),
    @kernel.vsubst(
      @list.List([(pre_mem, mem_v)]),
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,zs) &&
            #|args == [V_num(ConstInt32(hp)),V_num(ConstInt32(word(hlen))),V_num(ConstInt32(src)),V_num(ConstInt32(word(LENGTH(xs)))),V_num(ConstInt32(word_add(dst,word(LENGTH(prefix))))),V_num(ConstInt32(word(LENGTH(buf)-LENGTH(prefix)))),V_num(ConstInt32(word(0))),V_num(ConstInt32(word(flag))),V_num(ConstInt32(work))] &&
            #|(zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && val(work)+64 <= 4294967296 &&
            #| hlen <= 32768 && LENGTH(prefix) <= LENGTH(buf) && val(src)+LENGTH(xs) <= 4294967296 && LENGTH(xs) <= 32768 && flag <= 1) &&
            #|mem_v
          ),
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    @kernel.vsubst(
      @list.List([(post_mem, mem_v)]),
      @quote.elab_term(
        @quote.q(
          "vs == [V_num(ConstInt32(if LENGTH(prefix)+(LENGTH(xs)+5) <= LENGTH(buf) { word(LENGTH(xs)+5) } else { word(4294967294) }))] && zfact && mem_v",
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    @quote.elab_term(@quote.q("(12884901939 : Num)")),
  )
}

///|
fn expected_basic_block_fast_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let ws_ty = @quote.elab_type(@quote.qty("List[Word[32]]"))
  let bytes_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let hp = @kernel.mk_var("hp", w32_ty)
  let hist = @kernel.mk_var("hist", bytes_ty)
  let src = @kernel.mk_var("src", w32_ty)
  let xs = @kernel.mk_var("xs", bytes_ty)
  let dst = @kernel.mk_var("dst", w32_ty)
  let buf = @kernel.mk_var("buf", bytes_ty)
  let work = @kernel.mk_var("work", w32_ty)
  let stop = @kernel.mk_var("stop", @kernel.bool_ty)
  let wire = @kernel.mk_var("wire", bytes_ty)
  let carry = @kernel.mk_var("carry", num_ty)
  let rembits = @kernel.mk_var("rembits", num_ty)
  let tape0 = @kernel.mk_var("tape0", ws_ty)
  let heads0 = @kernel.mk_var("heads0", ws_ty)
  let m0 = @kernel.mk_var("m0", w32_ty)
  let m1 = @kernel.mk_var("m1", w32_ty)
  let m4 = @kernel.mk_var("m4", w32_ty)
  let m5 = @kernel.mk_var("m5", w32_ty)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let ts = @kernel.mk_var(
    "ts",
    @quote.elab_type(@quote.qty("List[FixedToken]")),
  )
  let tape = @kernel.mk_var("tape", ws_ty)
  let slots = @kernel.mk_var("slots", ws_ty)
  let next = @kernel.mk_var("next", bytes_ty)
  let y = @kernel.mk_var("y", num_ty)
  let s_num = @kernel.mk_var("s", num_ty)
  let domain_vars = [
    hp, hist, src, xs, dst, buf, work, stop, wire, carry, rembits, tape0,
    heads0, m0, m1, m4, m5, zfact, e.fp,
  ]
  let ctx = e.base_ctx() +
    [
      hp, hist, src, xs, dst, buf, work, stop, wire, carry, rembits, tape0,
      heads0, m0, m1, m4, m5, zfact, ts, tape, slots, next, y, s_num,
    ]
  let ctl_old = [
    @quote.elab_term(@quote.q("pts(val(work),serialise_i32(m0))"), ctx~),
    @quote.elab_term(@quote.q("pts(val(work)+4,serialise_i32(m1))"), ctx~),
    @quote.elab_term(
      @quote.q("pts(val(work)+8,serialise_i32(word(carry)))"),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q("pts(val(work)+12,serialise_i32(word(rembits)))"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("pts(val(work)+16,serialise_i32(m4))"), ctx~),
    @quote.elab_term(@quote.q("pts(val(work)+20,serialise_i32(m5))"), ctx~),
  ]
  let ctl_new = [
    @quote.elab_term(
      @quote.q("pts(val(work),serialise_i32(word_add(m0,word(LENGTH(xs)))))"),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        "pts(val(work)+4,serialise_i32(word_add(m1,word(FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts)))))))",
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("pts(val(work)+8,serialise_i32(word(y)))"), ctx~),
    @quote.elab_term(
      @quote.q("pts(val(work)+12,serialise_i32(word(s)))"),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q("pts(val(work)+16,serialise_i32(word(LENGTH(ts))))"),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        "pts(val(work)+20,serialise_i32(wasm_bool(fast_use_fixed(rembits,LENGTH(xs),enc_price(ts)))))",
      ),
      ctx~,
    ),
  ]
  let pre_mem = rel_stars(
    ctl_old +
    [
      @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
      @quote.elab_term(@quote.q("enc_out(dst,buf,wire)"), ctx~),
      @quote.elab_term(@quote.q("arr(val(word_add(work,word(64))),tape0)"), ctx~),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(131136))),heads0)"),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let post_mem_ok = rel_stars(
    ctl_new +
    [
      @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
      @quote.elab_term(@quote.q("enc_out(dst,buf,next)"), ctx~),
      @quote.elab_term(@quote.q("arr(val(word_add(work,word(64))),tape)"), ctx~),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(131136))),slots)"),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let post_mem_fail = rel_stars(
    ctl_old +
    [
      @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
      @quote.elab_term(@quote.q("enc_out(dst,buf,wire)"), ctx~),
      @quote.elab_term(@quote.q("arr(val(word_add(work,word(64))),tape)"), ctx~),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(131136))),slots)"),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let mem_v = @kernel.mk_var("mem_v", @kernel.bool_ty)
  let mem_ok_v = @kernel.mk_var("mem_ok_v", @kernel.bool_ty)
  let mem_fail_v = @kernel.mk_var("mem_fail_v", @kernel.bool_ty)
  let post_inner = @kernel.vsubst(
    @list.List([(post_mem_ok, mem_ok_v), (post_mem_fail, mem_fail_v)]),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(if LENGTH(wire)+FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts))) <= LENGTH(buf) { word(FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts)))) } else { word(4294967294) }))] &&
          #|zfact &&
          #|(enc_scan(hist,xs,LENGTH(xs),ts) && LENGTH(tape) == 32768 && LENGTH(slots) == 16384) &&
          #|(if LENGTH(wire)+FST(fast_cost(stop,rembits,LENGTH(xs),enc_price(ts))) <= LENGTH(buf) {
          #|   enc_plan(hist,xs,wire,carry,rembits,stop,ts,next,y,s) && mem_ok_v
          #| } else {
          #|   mem_fail_v
          #| })
        ),
      ),
      ctx=ctx + [mem_ok_v, mem_fail_v],
    ),
  )
  let post_body = [ts, tape, slots, next, y, s_num].rev_fold(
    init=post_inner,
    (acc, v) => @bool.mk_exists(v, acc),
  )
  let step_tm = @quote.elab_term(
    @quote.q(
      (
        #|1 + (
        #|  3 + (
        #|    if 15 + (
        #|      3 + (
        #|        if 0 <= 2 + (
        #|          3 + (
        #|            if 8589934592 + (2 + (LENGTH(hist) + 1) * 56) <= 0 { 0 } else { 8589934592 + (2 + (LENGTH(hist) + 1) * 56) })) + 1 + (
        #|          2 + (LENGTH(xs) + 1) * 8964) {
        #|          2 + (
        #|            3 + (
        #|              if 8589934592 + (2 + (LENGTH(hist) + 1) * 56) <= 0 { 0 } else { 8589934592 + (2 + (LENGTH(hist) + 1) * 56) })) + 1 + (
        #|            2 + (LENGTH(xs) + 1) * 8964)
        #|        } else { 0 })) + 12897092106 <= 0 {
        #|      0
        #|    } else {
        #|      15 + (
        #|        3 + (
        #|          if 0 <= 2 + (
        #|            3 + (
        #|              if 8589934592 + (2 + (LENGTH(hist) + 1) * 56) <= 0 { 0 } else { 8589934592 + (2 + (LENGTH(hist) + 1) * 56) })) + 1 + (
        #|            2 + (LENGTH(xs) + 1) * 8964) {
        #|            2 + (
        #|              3 + (
        #|                if 8589934592 + (2 + (LENGTH(hist) + 1) * 56) <= 0 { 0 } else { 8589934592 + (2 + (LENGTH(hist) + 1) * 56) })) + 1 + (
        #|              2 + (LENGTH(xs) + 1) * 8964)
        #|          } else { 0 })) + 12897092106
        #|    })) + 12884901935
      ),
    ),
    ctx~,
  )
  mk_i32_source_contract(
    9,
    29,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_basic_block_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_basic_block_source_code")),
    @kernel.vsubst(
      @list.List([(pre_mem, mem_v)]),
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,zs) &&
            #|args == [V_num(ConstInt32(hp)),V_num(ConstInt32(word(LENGTH(hist)))),V_num(ConstInt32(src)),V_num(ConstInt32(word(LENGTH(xs)))),V_num(ConstInt32(word_add(dst,word(LENGTH(wire))))),V_num(ConstInt32(word(LENGTH(buf)-LENGTH(wire)))),V_num(ConstInt32(word(1))),V_num(ConstInt32(wasm_bool(stop))),V_num(ConstInt32(work))] &&
            #|(zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && val(work)+64 <= 4294967296 &&
            #| LENGTH(wire) <= LENGTH(buf) && rembits < 8 && carry < EXP(2,rembits) &&
            #| LENGTH(hist) <= 32768 && LENGTH(xs) <= 32768 &&
            #| val(hp)+LENGTH(hist) <= 4294967296 && val(src)+LENGTH(xs) <= 4294967296 &&
            #| val(work)+196672 <= 4294967296 && LENGTH(tape0) == 32768 && LENGTH(heads0) == 16384) &&
            #|mem_v
          ),
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    post_body,
    step_tm,
  )
}

///|
fn expected_basic_block_standard_source_total() -> @kernel.Term raise {
  let e = mk_rel_env()
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let ws_ty = @quote.elab_type(@quote.qty("List[Word[32]]"))
  let bytes_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let hp = @kernel.mk_var("hp", w32_ty)
  let hist = @kernel.mk_var("hist", bytes_ty)
  let src = @kernel.mk_var("src", w32_ty)
  let xs = @kernel.mk_var("xs", bytes_ty)
  let dst = @kernel.mk_var("dst", w32_ty)
  let buf = @kernel.mk_var("buf", bytes_ty)
  let work = @kernel.mk_var("work", w32_ty)
  let stop = @kernel.mk_var("stop", @kernel.bool_ty)
  let wire = @kernel.mk_var("wire", bytes_ty)
  let carry = @kernel.mk_var("carry", num_ty)
  let rembits = @kernel.mk_var("rembits", num_ty)
  let m0 = @kernel.mk_var("m0", w32_ty)
  let m1 = @kernel.mk_var("m1", w32_ty)
  let m4 = @kernel.mk_var("m4", w32_ty)
  let m5 = @kernel.mk_var("m5", w32_ty)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let ncmd = @kernel.mk_var("ncmd", w32_ty)
  let ts = @kernel.mk_var(
    "ts",
    @quote.elab_type(@quote.qty("List[FixedToken]")),
  )
  let pool = @kernel.mk_var("pool", ws_ty)
  let slots = @kernel.mk_var("slots", ws_ty)
  let scratch = @kernel.mk_var("scratch", ws_ty)
  let tape = @kernel.mk_var("tape", ws_ty)
  let rate = @kernel.mk_var("rate", num_ty)
  let next = @kernel.mk_var("next", bytes_ty)
  let y = @kernel.mk_var("y", num_ty)
  let s_num = @kernel.mk_var("s", num_ty)
  let tcount = @kernel.mk_var("tcount", w32_ty)
  let btag = @kernel.mk_var("btag", w32_ty)
  let domain_vars = [
    hp, hist, src, xs, dst, buf, work, stop, wire, carry, rembits, m0, m1, m4,
    m5, zfact, ncmd, e.fp,
  ]
  let ctx = e.base_ctx() +
    [
      hp, hist, src, xs, dst, buf, work, stop, wire, carry, rembits, m0, m1, m4,
      m5, zfact, ncmd, ts, pool, slots, scratch, tape, rate, next, y, s_num,
      tcount, btag,
    ]
  let ctl_old = [
    @quote.elab_term(@quote.q("pts(val(work),serialise_i32(m0))"), ctx~),
    @quote.elab_term(@quote.q("pts(val(work)+4,serialise_i32(m1))"), ctx~),
    @quote.elab_term(
      @quote.q("pts(val(work)+8,serialise_i32(word(carry)))"),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q("pts(val(work)+12,serialise_i32(word(rembits)))"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("pts(val(work)+16,serialise_i32(m4))"), ctx~),
    @quote.elab_term(@quote.q("pts(val(work)+20,serialise_i32(m5))"), ctx~),
  ]
  let ctl_new = [
    @quote.elab_term(
      @quote.q("pts(val(work),serialise_i32(word_add(m0,word(LENGTH(xs)))))"),
      ctx~,
    ),
    @quote.elab_term(
      @quote.q(
        "pts(val(work)+4,serialise_i32(word_add(m1,word(FST(fast_cost(stop,rembits,LENGTH(xs),rate))))))",
      ),
      ctx~,
    ),
    @quote.elab_term(@quote.q("pts(val(work)+8,serialise_i32(word(y)))"), ctx~),
    @quote.elab_term(
      @quote.q("pts(val(work)+12,serialise_i32(word(s)))"),
      ctx~,
    ),
    @quote.elab_term(@quote.q("pts(val(work)+16,serialise_i32(tcount))"), ctx~),
    @quote.elab_term(@quote.q("pts(val(work)+20,serialise_i32(btag))"), ctx~),
  ]
  let pre_mem = rel_stars(
    ctl_old +
    [
      @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
      @quote.elab_term(@quote.q("enc_out(dst,buf,wire)"), ctx~),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(64))),APPEND(MAP(enc_token_word,ts),pool))"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(131136))),slots)"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(327744))),scratch)"),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let post_mem_ok = rel_stars(
    ctl_new +
    [
      @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
      @quote.elab_term(@quote.q("enc_out(dst,buf,next)"), ctx~),
      @quote.elab_term(@quote.q("arr(val(word_add(work,word(64))),tape)"), ctx~),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(131136))),slots)"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(327744))),scratch)"),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let post_mem_fail = rel_stars(
    ctl_old +
    [
      @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
      @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
      @quote.elab_term(@quote.q("enc_out(dst,buf,wire)"), ctx~),
      @quote.elab_term(@quote.q("arr(val(word_add(work,word(64))),tape)"), ctx~),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(131136))),slots)"),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q("arr(val(word_add(work,word(327744))),scratch)"),
        ctx~,
      ),
    ],
    e.fp,
    e.gs,
    e.ms,
    e.h,
  )
  let mem_v = @kernel.mk_var("mem_v", @kernel.bool_ty)
  let mem_ok_v = @kernel.mk_var("mem_ok_v", @kernel.bool_ty)
  let mem_fail_v = @kernel.mk_var("mem_fail_v", @kernel.bool_ty)
  let pre_exs_inner = @kernel.vsubst(
    @list.List([(pre_mem, mem_v)]),
    @quote.elab_term(
      @quote.q(
        (
          #|(ncmd == word(LENGTH(ts)) &&
          #| enc_scan(hist,xs,LENGTH(xs),ts) &&
          #| LENGTH(ts)+LENGTH(pool) == 32768 &&
          #| LENGTH(slots) == 16384 &&
          #| LENGTH(scratch) == 8192 &&
          #| HD(scratch) == word(enc_price(ts))) &&
          #|mem_v
        ),
      ),
      ctx=ctx + [mem_v],
    ),
  )
  let pre_exs = [ts, pool, slots, scratch].rev_fold(
    init=pre_exs_inner,
    (acc, v) => @bool.mk_exists(v, acc),
  )
  let post_inner = @kernel.vsubst(
    @list.List([(post_mem_ok, mem_ok_v), (post_mem_fail, mem_fail_v)]),
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(if LENGTH(wire)+FST(fast_cost(stop,rembits,LENGTH(xs),rate)) <= LENGTH(buf) { word(FST(fast_cost(stop,rembits,LENGTH(xs),rate))) } else { word(4294967294) }))] &&
          #|zfact &&
          #|(LENGTH(tape) == 32768 && LENGTH(slots) == 16384 && LENGTH(scratch) == 8192) &&
          #|(if LENGTH(wire)+FST(fast_cost(stop,rembits,LENGTH(xs),rate)) <= LENGTH(buf) {
          #|   enc_std_plan(hist,xs,wire,carry,rembits,stop,rate,next,y,s) && mem_ok_v
          #| } else {
          #|   mem_fail_v
          #| })
        ),
      ),
      ctx=ctx + [mem_ok_v, mem_fail_v],
    ),
  )
  let post_body = [rate, tape, slots, scratch, next, y, s_num, tcount, btag].rev_fold(
    init=post_inner,
    (acc, v) => @bool.mk_exists(v, acc),
  )
  mk_i32_source_contract(
    9,
    29,
    e.inst,
    e.args,
    e.vs,
    e.lc,
    e.gs,
    e.ms,
    e.h,
    e.zs,
    domain_vars,
    @quote.elab_term(@quote.q("deflate_basic_block_source_native(inst)"), ctx~),
    @quote.elab_term(@quote.q("deflate_basic_block_source_code")),
    @kernel.vsubst(
      @list.List([(pre_exs, mem_v)]),
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,zs) &&
            #|args == [V_num(ConstInt32(hp)),V_num(ConstInt32(ncmd)),V_num(ConstInt32(src)),V_num(ConstInt32(word(LENGTH(xs)))),V_num(ConstInt32(word_add(dst,word(LENGTH(wire))))),V_num(ConstInt32(word(LENGTH(buf)-LENGTH(wire)))),V_num(ConstInt32(word(2))),V_num(ConstInt32(wasm_bool(stop))),V_num(ConstInt32(work))] &&
            #|(zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && val(work)+64 <= 4294967296 &&
            #| LENGTH(wire) <= LENGTH(buf) && rembits < 8 && carry < EXP(2,rembits) &&
            #| LENGTH(hist) <= 32768 && LENGTH(xs) <= 32768 &&
            #| val(hp)+LENGTH(hist) <= 4294967296 && val(src)+LENGTH(xs) <= 4294967296 &&
            #| val(work)+360512 <= 4294967296) &&
            #|mem_v
          ),
        ),
        ctx=ctx + [mem_v],
      ),
    ),
    post_body,
    @quote.elab_term(@quote.q("(25781994068 : Num)")),
  )
}

///|
fn expected_basic_block_source_total() -> @kernel.Term raise {
  @bool.mk_conj(
    expected_basic_block_store_source_total(),
    @bool.mk_conj(
      expected_basic_block_fast_source_total(),
      expected_basic_block_standard_source_total(),
    ),
  )
}

///|
fn add_source_release_roots(roots : Map[String, @kernel.Term]) -> Unit raise {
  roots["deflate_source_ptr_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_source_ptr_source_code")),
    source_ptr_func.code_term(),
  )
  roots["deflate_source_ptr_source_total"] = expected_ptr_source_total(false)

  roots["deflate_output_ptr_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_output_ptr_source_code")),
    output_ptr_func.code_term(),
  )
  roots["deflate_output_ptr_source_total"] = expected_ptr_source_total(true)

  roots["deflate_end_view_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_end_view_source_code")),
    end_view_func.code_term(),
  )
  roots["deflate_end_view_source_total"] = expected_end_view_source_total()

  roots["deflate_block_size_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_block_size_source_code")),
    block_size_func.code_term(),
  )
  roots["deflate_block_size_source_total"] = expected_block_size_source_total()

  roots["deflate_history_size_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_history_size_source_code")),
    history_size_func.code_term(),
  )
  roots["deflate_history_size_source_total"] = expected_history_size_source_total()

  roots["deflate_history_ptr_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_history_ptr_source_code")),
    history_ptr_func.code_term(),
  )
  roots["deflate_history_ptr_source_total"] = expected_history_ptr_source_total()

  roots["deflate_add_cl_leaf_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_add_cl_leaf_source_code")),
    add_cl_leaf_func.code_term(),
  )
  roots["deflate_add_cl_leaf_source_total"] = expected_add_cl_leaf_source_total()

  roots["deflate_end_zlib_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_end_zlib_source_code")),
    end_zlib_func.code_term(),
  )
  roots["deflate_end_zlib_source_total"] = expected_end_zlib_source_total()

  roots["deflate_end_gzip_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_end_gzip_source_code")),
    end_gzip_func.code_term(),
  )
  roots["deflate_end_gzip_source_total"] = expected_end_gzip_source_total()

  roots["deflate_begin_frame_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_begin_frame_source_code")),
    begin_frame_func.code_term(),
  )
  roots["deflate_begin_frame_source_total"] = expected_begin_frame_source_total()

  roots["deflate_trim_lengths_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_trim_lengths_source_code")),
    trim_lengths_func.code_term(),
  )
  roots["deflate_trim_lengths_source_total"] = expected_trim_lengths_source_total()

  roots["deflate_cl_order_size_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_cl_order_size_source_code")),
    cl_order_size_func.code_term(),
  )
  roots["deflate_cl_order_size_source_total"] = expected_cl_order_size_source_total()

  roots["deflate_count_symbols_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_count_symbols_source_code")),
    count_symbols_func.code_term(),
  )
  roots["deflate_count_symbols_source_total"] = expected_count_symbols_source_total()

  roots["deflate_sort_leaves_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_sort_leaves_source_code")),
    sort_leaves_func.code_term(),
  )
  roots["deflate_sort_leaves_source_total"] = expected_sort_leaves_source_total()

  roots["deflate_rle_encode_lengths_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_rle_encode_lengths_source_code")),
    rle_encode_lengths_func.code_term(),
  )
  roots["deflate_rle_encode_lengths_source_total"] = expected_rle_encode_lengths_source_total()

  roots["deflate_merge_queues_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_merge_queues_source_code")),
    merge_queues_func.code_term(),
  )
  roots["deflate_merge_queues_source_total"] = expected_merge_queues_source_total()

  roots["deflate_prepare_header_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_prepare_header_source_code")),
    prepare_header_func.code_term(),
  )
  roots["deflate_prepare_header_source_total"] = expected_prepare_header_source_total()

  roots["deflate_price_dynamic_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_price_dynamic_source_code")),
    price_dynamic_func.code_term(),
  )
  roots["deflate_price_dynamic_source_total"] = expected_price_dynamic_source_total()

  roots["deflate_validate_runs_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_validate_runs_source_code")),
    validate_runs_func.code_term(),
  )
  roots["deflate_validate_runs_source_total"] = expected_validate_runs_source_total()

  roots["deflate_validate_and_assign_codes_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_validate_and_assign_codes_source_code")),
    validate_and_assign_codes_func.code_term(),
  )
  roots["deflate_validate_and_assign_codes_source_total"] = expected_validate_and_assign_codes_source_total()

  roots["deflate_emit_dynamic_block_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_emit_dynamic_block_source_code")),
    emit_dynamic_block_func.code_term(),
  )
  roots["deflate_emit_dynamic_block_source_total"] = expected_emit_dynamic_block_source_total()

  roots["deflate_standard_scan_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_standard_scan_source_code")),
    standard_scan_func.code_term(),
  )
  roots["deflate_standard_scan_source_total"] = expected_standard_scan_source_total()

  roots["deflate_basic_block_source_code"] = @basics.mk_eq(
    @quote.elab_term(@quote.q("deflate_basic_block_source_code")),
    basic_block_func.code_term(),
  )
  roots["deflate_basic_block_source_total"] = expected_basic_block_source_total()
}
