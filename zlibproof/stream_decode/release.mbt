// Independent statements for the verifier. Never derive these terms from
// the conclusion under audit.

///|
fn expected_init() -> @kernel.Term raise {
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      $|∀ outside : \{heap}, ∀ vs0 : List[Value], ∀ rest : \{regions},
      $|∀ p : Word[32], ∀ format : Word[32], ∀ len : Word[32], ∀ header : \{bs},
      #|sd_natives(inst,fs) && s_funcs(s) == fs && f_inst(f) == inst &&
      #|smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      #|(!(val(len) < 40960) → LENGTH(header) == 256 && val(p)+256 <= 4294967296) &&
      #|region_image(CONS((val(p),header),CONS((val(word_sub(p,word(4))),serialise_i32(len)),rest)),outside,EL(j,s_mems(s))) →
      #|sd_execution(17,fs,inst,s,f,j,outside,vs0,[V_num(ConstInt32(p)),V_num(ConstInt32(format))],
      $| (rc : Word[32]) => (rs : \{regions}) => rc == FST(sd_init(len,format,header)) &&
      #| rs == CONS((val(p),SND(sd_init(len,format,header))),CONS((val(word_sub(p,word(4))),serialise_i32(len)),rest)),
      #| 4+(2+(4+8589934622)))
    ),
  )
}

///|
fn expected_short() -> @kernel.Term raise {
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      $|∀ outside : \{heap}, ∀ vs0 : List[Value], ∀ rest : \{regions},
      #|∀ p : Word[32], ∀ src : Word[32], ∀ i : Word[32], ∀ n : Word[32],
      #|∀ dst : Word[32], ∀ off : Word[32], ∀ cap : Word[32], ∀ dict : Word[32],
      #|∀ has : Word[32], ∀ table : Word[32], ∀ eof : Word[32], ∀ len : Word[32],
      #|sd_natives(inst,fs) && s_funcs(s) == fs && f_inst(f) == inst &&
      #|smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      #|word_ilt(len,word(40960)) &&
      #|region_image(CONS((val(word_sub(p,word(4))),serialise_i32(len)),rest),outside,EL(j,s_mems(s))) →
      #|sd_execution(16,fs,inst,s,f,j,outside,vs0,
      #| [V_num(ConstInt32(p)),V_num(ConstInt32(src)),V_num(ConstInt32(i)),V_num(ConstInt32(n)),
      #|  V_num(ConstInt32(dst)),V_num(ConstInt32(off)),V_num(ConstInt32(cap)),V_num(ConstInt32(dict)),
      #|  V_num(ConstInt32(has)),V_num(ConstInt32(table)),V_num(ConstInt32(eof))],
      $| (rc : Word[32]) => (rs : \{regions}) => rc == word(4294967288) &&
      #| rs == CONS((val(word_sub(p,word(4))),serialise_i32(len)),rest),4+(11+(4+12)))
    ),
  )
}

///|
fn expected_step() -> @kernel.Term raise {
  tm(
    "sd_controls && (∃ rep : (\{bs},StreamDecState) -> Bool, sd_active(rep))",
  )
}

///|
fn expected_schedule() -> @kernel.Term raise {
  tm(
    (
      $|∀ seed : \{bs}, ∀ cs : List[\{bs}], ∀ tail : \{bs}, 40704 <= LENGTH(tail) →
      #|sd_drive(SUC(LENGTH(cs)+2064*LENGTH(stream_flat(cs))),seed,NIL,NIL,cs,APPEND(sd_initial,tail))
    ),
  )
}

///|
fn expected_zlib_schedule() -> @kernel.Term raise {
  tm(
    (
      $|∀ dopt : Option[\{bs}], ∀ cs : List[\{bs}], ∀ tail : \{bs}, 40704 <= LENGTH(tail) →
      #|sd_zlib_drive(LENGTH(cs)+2064*LENGTH(stream_flat(cs))+16,dopt,NIL,NIL,cs,APPEND(sd_initial_zlib,tail))
    ),
  )
}

///|
fn expected_gzip_schedule() -> @kernel.Term raise {
  tm(
    (
      $|∀ cs : List[\{bs}], ∀ tail : \{bs}, 40704 <= LENGTH(tail) →
      #|sd_gzip_drive(LENGTH(cs)+2064*LENGTH(stream_flat(cs))+16,NIL,NIL,cs,APPEND(sd_initial_gzip,tail))
    ),
  )
}

///|
pub fn component_roots() -> Map[String, @kernel.Term] raise {
  let active = tm("∃ rep : (\{bs},StreamDecState) -> Bool, sd_active(rep)")
  {
    "inflate_init_total": expected_init(),
    "sd_step_short_total": expected_short(),
    "sd_driver_from_step": @bool.mk_imp(active, expected_schedule()),
    "sd_chunk_from_step": @bool.mk_imp(
      expected_step(),
      @bool.mk_conj(expected_init(), expected_schedule()),
    ),
  }
}

///|
fn expected_source_contract(
  native_q : @quote.Quote,
  code_q : @quote.Quote,
  param_count : Int,
  result_count : Int,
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
  let sig_results = @lists.mk_list(
    @list.List(Array::make(result_count, i32_ty)),
    valtype_ty,
  )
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
fn rel_w32(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("Word[32]")))
}

///|
fn rel_bytes(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Word[8]]")))
}

///|
fn rel_nums(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Num]")))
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
fn expected_inflate_init_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_inflate_init_source_native(inst)"),
    @quote.q("sd_inflate_init_source_code"),
    2,
    1,
    0,
    [
      rel_w32("p"),
      rel_w32("format"),
      rel_w32("len"),
      rel_bytes("header"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(format))] &&
        #|(!(val(len) < 40960) → LENGTH(header) == 256 && val(p)+256 <= 4294967296) &&
        #|star(pts(val(p),header),star(pts(val(word_sub(p,word(4))),serialise_i32(len)),fp(gs,ms)),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(FST(sd_init(len,format,header))))] &&
        #|star(pts(val(p),SND(sd_init(len,format,header))),star(pts(val(word_sub(p,word(4))),serialise_i32(len)),fp(gs,ms)),h)
      ),
    ),
    @quote.q("8589934623"),
  )
}

///|
fn expected_read_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_read_source_native(inst)"),
    @quote.q("sd_read_source_code"),
    2,
    1,
    0,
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
fn expected_put_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_put_source_native(inst)"),
    @quote.q("sd_put_source_code"),
    3,
    0,
    0,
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
        #|vs == NIL &&
        #|star(pts(val(word_add(p,j)),serialise_i32(x)),fp(gs,ms),h)
      ),
    ),
    @quote.q("5"),
  )
}

///|
fn expected_width_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_width_source_native(inst)"),
    @quote.q("sd_width_source_code"),
    2,
    1,
    0,
    [rel_w32("p"), rel_w32("j"), rel_bytes("data"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j))] &&
        #|(val(p)+LENGTH(data) <= 4294967296 && val(j) < LENGTH(data)) &&
        #|star(pts(val(p),data),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word_zx(EL(val(j),data))))] &&
        #|star(pts(val(p),data),fp(gs,ms),h)
      ),
    ),
    @quote.q("4"),
  )
}

///|
fn expected_byte_at_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_byte_at_source_native(inst)"),
    @quote.q("sd_byte_at_source_code"),
    2,
    1,
    0,
    [rel_w32("src"), rel_w32("off"), rel_bytes("data"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(src)),V_num(ConstInt32(off))] &&
        #|(val(src)+LENGTH(data) <= 4294967296 && val(off) < LENGTH(data)) &&
        #|star(pts(val(src),data),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word_zx(EL(val(off),data))))] &&
        #|star(pts(val(src),data),fp(gs,ms),h)
      ),
    ),
    @quote.q("4"),
  )
}

///|
fn expected_scan_nul_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_scan_nul_source_native(inst)"),
    @quote.q("sd_scan_nul_source_code"),
    3,
    1,
    1,
    [
      rel_w32("src"),
      rel_w32("off"),
      rel_w32("len"),
      rel_w32("base"),
      rel_bytes("chunk"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(src)),V_num(ConstInt32(off)),V_num(ConstInt32(len))] &&
        #|(word_add(src,off) == base && LENGTH(chunk) == val(len) && val(base)+LENGTH(chunk) <= 4294967296) &&
        #|star(pts(val(base),chunk),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(sd_scan_nul(chunk))))] &&
        #|star(pts(val(base),chunk),fp(gs,ms),h)
      ),
    ),
    @quote.q("22 + 15 * val(len)"),
  )
}

///|
fn expected_fill_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_fill_source_native(inst)"),
    @quote.q("sd_fill_source_code"),
    4,
    0,
    0,
    [
      rel_w32("p"),
      rel_w32("j"),
      rel_w32("x"),
      rel_w32("k"),
      rel_bytes("old"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(x)),V_num(ConstInt32(k))] &&
        #|(0 < val(k) && LENGTH(old) == val(k) && val(word_add(p,j))+val(k) <= 4294967296) &&
        #|star(pts(val(word_add(p,j)),old),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == NIL &&
        #|star(pts(val(word_add(p,j)),REPLICATE(val(k),(word_zx(x) : Word[8]))),fp(gs,ms),h)
      ),
    ),
    @quote.q("8589934596"),
  )
}

///|
fn expected_copy_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_copy_source_native(inst)"),
    @quote.q("sd_copy_source_code"),
    5,
    0,
    0,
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
        #|vs == NIL &&
        #|star(pts(val(word_add(p,j)),data),star(pts(val(word_add(src,i)),data),fp(gs,ms)),h)
      ),
    ),
    @quote.q("12884901893"),
  )
}

///|
fn expected_emit_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_emit_source_native(inst)"),
    @quote.q("sd_emit_source_code"),
    7,
    0,
    0,
    [
      rel_w32("p"),
      rel_w32("dst"),
      rel_w32("off"),
      rel_w32("pos"),
      rel_w32("d"),
      rel_w32("lit"),
      rel_w32("n"),
      rel_bytes("ring"),
      rel_bytes("buf"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(dst)),V_num(ConstInt32(off)),
        #|         V_num(ConstInt32(pos)),V_num(ConstInt32(d)),V_num(ConstInt32(lit)),V_num(ConstInt32(n))] &&
        #|(0 < val(n) && val(pos) < 32768 && LENGTH(ring) == 32768 &&
        #| val(word_add(p,word(8192)))+32768 <= 4294967296 &&
        #| val(dst)+LENGTH(buf) <= 4294967296 && val(off)+val(n) <= LENGTH(buf)) &&
        #|star(pts(val(word_add(p,word(8192))),ring),star(pts(val(dst),buf),fp(gs,ms)),h)
      ),
    ),
    @quote.q(
      (
        #|vs == NIL &&
        #|star(pts(val(word_add(p,word(8192))),FST(sd_emit_run(val(n),off,pos,d,lit,ring,buf))),
        #|     star(pts(val(dst),SND(sd_emit_run(val(n),off,pos,d,lit,ring,buf))),fp(gs,ms)),h)
      ),
    ),
    @quote.q("41 + 34 * val(n)"),
  )
}

///|
fn expected_field_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_field_source_native(inst)"),
    @quote.q("sd_field_source_code"),
    5,
    1,
    6,
    [
      rel_w32("p"),
      rel_w32("src"),
      rel_w32("off"),
      rel_w32("len"),
      rel_w32("need"),
      rel_w32("used0"),
      rel_w32("hold0"),
      rel_w32("bits0"),
      rel_w32("acc0"),
      rel_w32("got0"),
      rel_bytes("input"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(src)),V_num(ConstInt32(off)),
        #|         V_num(ConstInt32(len)),V_num(ConstInt32(need))] &&
        #|(val(used0) <= val(len) && val(len) == LENGTH(input) &&
        #| val(word_add(src,off))+LENGTH(input) <= 4294967296) &&
        #|star(pts(val(word_add(src,off)),input),
        #|  star(pts(val(p)+0,serialise_i32(used0)),
        #|    star(pts(val(p)+48,serialise_i32(hold0)),
        #|      star(pts(val(p)+52,serialise_i32(bits0)),
        #|        star(pts(val(p)+64,serialise_i32(acc0)),
        #|          star(pts(val(p)+68,serialise_i32(got0)),fp(gs,ms)))))),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(
        #|  if word_ugt(need,SND(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))) {
        #|    word(4294967295)
        #|  } else {
        #|    FST(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))
        #|  }))] &&
        #|star(pts(val(word_add(src,off)),input),
        #|  star(pts(val(p)+0,serialise_i32(FST(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))),
        #|    star(pts(val(p)+48,serialise_i32(FST(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0))))),
        #|      star(pts(val(p)+52,serialise_i32(FST(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))),
        #|        star(pts(val(p)+64,serialise_i32(
        #|          if word_ugt(need,SND(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))) {
        #|            FST(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))
        #|          } else { word(0) })),
        #|          star(pts(val(p)+68,serialise_i32(
        #|            if word_ugt(need,SND(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))) {
        #|              SND(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))
        #|            } else { word(0) })),
        #|            fp(gs,ms)))))),h)
      ),
    ),
    @quote.q("100 + 58 * val(need)"),
  )
}

///|
fn expected_build_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_build_source_native(inst)"),
    @quote.q("sd_build_source_code"),
    6,
    1,
    6,
    [
      rel_w32("p"),
      rel_w32("wid"),
      rel_w32("n"),
      rel_w32("tab"),
      rel_w32("lim"),
      rel_w32("allow"),
      rel_bytes("old"),
      rel_bytes("raw"),
      rel_nums("lens"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(wid)),V_num(ConstInt32(n)),
        #|         V_num(ConstInt32(tab)),V_num(ConstInt32(lim)),V_num(ConstInt32(allow))] &&
        #|(0 < val(n) && val(n) == LENGTH(lens) && LENGTH(lens) <= 288 &&
        #| LENGTH(raw) == LENGTH(lens) && sd_widths(raw,0,lens) &&
        #| ALL((v : Num) => v <= val(lim),lens) &&
        #| 1 <= val(lim) && val(lim) <= 15 && val(allow) <= 1 &&
        #| val(word_add(p,wid))+LENGTH(raw) <= 4294967296 &&
        #| val(word_add(p,tab))+LENGTH(old) <= 4294967296 &&
        #| 192+2*LENGTH(lens) <= LENGTH(old)) &&
        #|star(pts(val(word_add(p,tab)),old),star(pts(val(word_add(p,wid)),raw),fp(gs,ms)),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(wasm_bool(sd_accept(lens,val(lim),allow))))] &&
        #|(∃ built : List[Word[8]],
        #|  LENGTH(built) == LENGTH(old) &&
        #|  (sd_accept(lens,val(lim),allow) → sd_canonical(built,0,lens,val(lim))) &&
        #|  star(pts(val(word_add(p,tab)),built),star(pts(val(word_add(p,wid)),raw),fp(gs,ms)),h))
      ),
    ),
    @quote.q("(8589934731 + 64 * val(n)) + 33 * val(lim)"),
  )
}

///|
fn expected_symbol_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_symbol_source_native(inst)"),
    @quote.q("sd_symbol_source_code"),
    6,
    1,
    8,
    [
      rel_w32("p"),
      rel_w32("src"),
      rel_w32("off"),
      rel_w32("len"),
      rel_w32("tab"),
      rel_w32("cap"),
      rel_w32("used0"),
      rel_w32("hold0"),
      rel_w32("bits0"),
      rel_w32("code0"),
      rel_w32("depth0"),
      rel_bytes("input"),
      rel_bytes("rows"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(src)),V_num(ConstInt32(off)),
        #|         V_num(ConstInt32(len)),V_num(ConstInt32(tab)),V_num(ConstInt32(cap))] &&
        #|(val(depth0) < 15 &&
        #| val(used0) <= val(len) && val(len) == LENGTH(input) &&
        #| val(word_add(src,off))+LENGTH(input) <= 4294967296 &&
        #| val(word_add(p,tab))+LENGTH(rows) <= 4294967296 &&
        #| 192+2*val(cap) <= LENGTH(rows)) &&
        #|star(pts(val(word_add(p,tab)),rows),
        #|  star(pts(val(word_add(src,off)),input),
        #|    star(pts(val(p)+0,serialise_i32(used0)),
        #|      star(pts(val(p)+48,serialise_i32(hold0)),
        #|        star(pts(val(p)+52,serialise_i32(bits0)),
        #|          star(pts(val(p)+72,serialise_i32(code0)),
        #|            star(pts(val(p)+76,serialise_i32(depth0)),fp(gs,ms))))))),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(
        #|  SND(SND(SND(SND(SND(sd_search(15 - val(depth0),len,input,rows,cap,used0,hold0,bits0,code0,depth0))))))))] &&
        #|star(pts(val(word_add(p,tab)),rows),
        #|  star(pts(val(word_add(src,off)),input),
        #|    star(pts(val(p)+0,serialise_i32(FST(sd_search(15 - val(depth0),len,input,rows,cap,used0,hold0,bits0,code0,depth0)))),
        #|      star(pts(val(p)+48,serialise_i32(FST(SND(sd_search(15 - val(depth0),len,input,rows,cap,used0,hold0,bits0,code0,depth0))))),
        #|        star(pts(val(p)+52,serialise_i32(FST(SND(SND(sd_search(15 - val(depth0),len,input,rows,cap,used0,hold0,bits0,code0,depth0)))))),
        #|          star(pts(val(p)+72,serialise_i32(
        #|            if SND(SND(SND(SND(SND(sd_search(15 - val(depth0),len,input,rows,cap,used0,hold0,bits0,code0,depth0)))))) == word(4294967295) {
        #|              FST(SND(SND(SND(sd_search(15 - val(depth0),len,input,rows,cap,used0,hold0,bits0,code0,depth0)))))
        #|            } else { word(0) })),
        #|            star(pts(val(p)+76,serialise_i32(
        #|              if SND(SND(SND(SND(SND(sd_search(15 - val(depth0),len,input,rows,cap,used0,hold0,bits0,code0,depth0)))))) == word(4294967295) {
        #|                FST(SND(SND(SND(SND(sd_search(15 - val(depth0),len,input,rows,cap,used0,hold0,bits0,code0,depth0))))))
        #|              } else { word(0) })),
        #|              fp(gs,ms))))))),h)
      ),
    ),
    @quote.q("1297"),
  )
}

///|
fn expected_fast_root_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_fast_root_source_native(inst)"),
    @quote.q("sd_fast_root_source_code"),
    4,
    0,
    16,
    [
      rel_w32("p"),
      rel_w32("roff"),
      rel_w32("toff"),
      rel_w32("rbits"),
      rel_bytes("root"),
      rel_bytes("rows"),
      rel_nums("lens"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(roff)),V_num(ConstInt32(toff)),V_num(ConstInt32(rbits))] &&
        #|(1 <= val(rbits) && val(rbits) <= 9 &&
        #| val(p)+val(roff)+2*EXP(2,val(rbits)) <= 4294967296 &&
        #| val(p)+val(toff)+LENGTH(rows) <= 4294967296 &&
        #| LENGTH(root) == 2*EXP(2,val(rbits)) &&
        #| 192+2*LENGTH(lens) <= LENGTH(rows) && LENGTH(lens) <= 288 &&
        #| sd_alphabet(lens,15) && sd_canonical(rows,0,lens,15)) &&
        #|star(pts(val(word_add(p,roff)),root),star(pts(val(word_add(p,toff)),rows),fp(gs,ms)),h)
      ),
    ),
    @quote.q(
      (
        #|vs == NIL &&
        #|(∃ root1 : List[Word[8]],
        #|  sd_root_valid(root1,lens,val(rbits)) &&
        #|  star(pts(val(word_add(p,roff)),root1),star(pts(val(word_add(p,toff)),rows),fp(gs,ms)),h))
      ),
    ),
    @quote.q("8616629001"),
  )
}

///|
fn expected_fast_loop_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("sd_fast_loop_source_native(inst)"),
    @quote.q("sd_fast_loop_source_code"),
    7,
    1,
    31,
    [
      rel_w32("p"),
      rel_w32("src"),
      rel_w32("i"),
      rel_w32("n"),
      rel_w32("dst"),
      rel_w32("off"),
      rel_w32("cap"),
      rel_w32("c0"),
      rel_w32("c4"),
      rel_w32("c40"),
      rel_w32("c44"),
      rel_w32("c48"),
      rel_w32("c52"),
      rel_w32("c56"),
      rel_w32("c60"),
      rel_bytes("base"),
      rel_bytes("input"),
      rel_bytes("buf"),
      rel_bytes("llroot"),
      rel_bytes("droot"),
      rel_bytes("ring"),
      rel_nums("ll"),
      rel_nums("dd"),
      rel_num("q0"),
      rel_frame(),
    ],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(src)),V_num(ConstInt32(i)),V_num(ConstInt32(n)),
        #|         V_num(ConstInt32(dst)),V_num(ConstInt32(off)),V_num(ConstInt32(cap))] &&
        #|(val(c0) <= val(n) && val(c4) <= val(cap) &&
        #| val(c52) < 8 && val(c56) <= 32768 && val(c60) < 32768 && val(c44) <= 32768 &&
        #| LENGTH(input) == val(n) && LENGTH(buf) == val(cap) && LENGTH(ring) == 32768 &&
        #| val(p)+40960 <= 4294967296 && val(src)+val(i)+val(n) <= 4294967296 &&
        #| val(dst)+val(off)+val(cap) <= 4294967296 &&
        #| q0+val(c52) == 8*(LENGTH(base)+val(c0)) &&
        #| val(c48) == le_bits(APPEND(base,input),q0,val(c52)) &&
        #| sd_root_valid(llroot,ll,9) && sd_root_valid(droot,dd,6)) &&
        #|star(pts(val(word_add(src,i)),input),
        #|  star(pts(val(word_add(p,word(2048))),llroot),
        #|    star(pts(val(word_add(p,word(3072))),droot),
        #|      star(pts(val(word_add(p,word(8192))),ring),
        #|        star(pts(val(word_add(dst,off)),buf),
        #|          star(sd_fl_cells_only(p,c0,c4,c40,c44,c48,c52,c56,c60),
        #|            fp(gs,ms)))))),h)
      ),
    ),
    @quote.q(
      (
        #|(vs == [V_num(ConstInt32(word(0)))] &&
        #| star(pts(val(word_add(src,i)),input),
        #|   star(pts(val(word_add(p,word(2048))),llroot),
        #|     star(pts(val(word_add(p,word(3072))),droot),
        #|       star(pts(val(word_add(p,word(8192))),ring),
        #|         star(pts(val(word_add(dst,off)),buf),
        #|           star(sd_fl_cells_only(p,c0,c4,c40,c44,c48,c52,c56,c60),
        #|             fp(gs,ms)))))),h)) ||
        #|(vs == [V_num(ConstInt32(word(1)))] &&
        #| (∃ k : Num, ∃ u1 : Word[32], ∃ o1 : Word[32], ∃ h1 : Word[32],
        #|  ∃ n1 : Word[32], ∃ hi1 : Word[32], ∃ p1 : Word[32], ∃ q1 : Num,
        #|  ∃ r1 : List[Word[8]], ∃ b1 : List[Word[8]],
        #|    0 < k && val(c0) <= val(u1) && val(u1) <= val(n) &&
        #|    val(c4) < val(o1) && val(o1) <= val(cap) &&
        #|    val(n1) < 8 && val(hi1) <= 32768 && val(p1) < 32768 && q0 < q1 &&
        #|    q1+val(n1) == 8*(LENGTH(base)+val(u1)) &&
        #|    val(h1) == le_bits(APPEND(base,input),q1,val(n1)) &&
        #|    sd_fast_trace(k,ll,dd,APPEND(base,input),val(c44),q0,val(c56),val(c60),val(c4),ring,buf,q1,val(hi1),val(p1),val(o1),r1,b1) &&
        #|    star(pts(val(word_add(src,i)),input),
        #|      star(pts(val(word_add(p,word(2048))),llroot),
        #|        star(pts(val(word_add(p,word(3072))),droot),
        #|          star(pts(val(word_add(p,word(8192))),r1),
        #|            star(pts(val(word_add(dst,off)),b1),
        #|              star(sd_fl_cells_only(p,u1,o1,word_add(c40,word_sub(o1,c4)),c44,h1,n1,hi1,p1),
        #|                fp(gs,ms)))))),h)))
      ),
    ),
    @quote.q("6725918798676 + 3362959399295 * val(cap)"),
  )
}

///|
/// Only the unconditional conclusions qualify for a release audit.
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  {
    "inflate_init_total": expected_init(),
    "inflate_step_total": expected_step(),
    "stream_decode_chunk_invariance": @bool.mk_conj(
      expected_init(),
      expected_schedule(),
    ),
    "zlib_stream_decode_total": @bool.mk_conj(
      expected_init(),
      expected_zlib_schedule(),
    ),
    "gzip_stream_decode_total": @bool.mk_conj(
      expected_init(),
      expected_gzip_schedule(),
    ),
    "sd_inflate_init_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_inflate_init_source_code")),
      inflate_init_func.code_term(),
    ),
    "sd_inflate_init_source_total": expected_inflate_init_source_total(),
    "sd_read_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_read_source_code")),
      read_func.code_term(),
    ),
    "sd_read_source_total": expected_read_source_total(),
    "sd_put_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_put_source_code")),
      put_func.code_term(),
    ),
    "sd_put_source_total": expected_put_source_total(),
    "sd_width_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_width_source_code")),
      width_func.code_term(),
    ),
    "sd_width_source_total": expected_width_source_total(),
    "sd_byte_at_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_byte_at_source_code")),
      byte_at_func.code_term(),
    ),
    "sd_byte_at_source_total": expected_byte_at_source_total(),
    "sd_scan_nul_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_scan_nul_source_code")),
      scan_nul_func.code_term(),
    ),
    "sd_scan_nul_source_total": expected_scan_nul_source_total(),
    "sd_fill_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_fill_source_code")),
      fill_func.code_term(),
    ),
    "sd_fill_source_total": expected_fill_source_total(),
    "sd_copy_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_copy_source_code")),
      copy_func.code_term(),
    ),
    "sd_copy_source_total": expected_copy_source_total(),
    "sd_emit_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_emit_source_code")),
      emit_func.code_term(),
    ),
    "sd_emit_source_total": expected_emit_source_total(),
    "sd_field_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_field_source_code")),
      field_func.code_term(),
    ),
    "sd_field_source_total": expected_field_source_total(),
    "sd_build_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_build_source_code")),
      build_func.code_term(),
    ),
    "sd_build_source_total": expected_build_source_total(),
    "sd_symbol_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_symbol_source_code")),
      symbol_func.code_term(),
    ),
    "sd_symbol_source_total": expected_symbol_source_total(),
    "sd_fast_root_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_fast_root_source_code")),
      fast_root_func.code_term(),
    ),
    "sd_fast_root_source_total": expected_fast_root_source_total(),
    "sd_fast_loop_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("sd_fast_loop_source_code")),
      fast_loop_func.code_term(),
    ),
    "sd_fast_loop_source_total": expected_fast_loop_source_total(),
  }
}
