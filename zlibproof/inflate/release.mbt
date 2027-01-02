// Independent statements for the release audit. This file does not
// inspect proof conclusions, specialize theorems or call the proof's
// statement builders.

///|
fn expected_publish_source_total() -> @kernel.Term raise {
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let vars = [
    @kernel.mk_var("fs", @quote.elab_type(@quote.qty("List[Cl]"))),
    @kernel.mk_var(
      "tabs",
      @quote.elab_type(@quote.qty("List[(Tab_t,List[V_ref])]")),
    ),
    @kernel.mk_var("inst", @quote.elab_type(@quote.qty("Inst"))),
    @kernel.mk_var("work", w32_ty),
    @kernel.mk_var("n", w32_ty),
    @kernel.mk_var("m0", w32_ty),
    @kernel.mk_var("consumed", w32_ty),
    @kernel.mk_var(
      "fp",
      @quote.elab_type(
        @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
      ),
    ),
    @kernel.mk_var("args", @quote.elab_type(@quote.qty("List[Value]"))),
  ]
  let post = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == [V_num(ConstInt32(n))] &&
        #|  star(pts(val(work),serialise_i32(consumed)),
        #|    star(pts(val(work)+4092,serialise_i32(consumed)),fp(gs,ms)),h)
      ),
    ),
    ctx=vars,
  )
  let ret = @kernel.mk_var("ret", @kernel.type_of(post))
  let contract = @quote.elab_term(
    @quote.q(
      (
        #|publish_source_native(inst) == Func_native(inst,
        #|  Tf([T_num(T_i32),T_num(T_i32)],[T_num(T_i32)]),
        #|  (NIL : List[Valtype]),publish_source_code) &&
        #|n_zeros((NIL : List[Valtype])) == SOME((NIL : List[Value])) &&
        #|sl_total_g(
        #|  (addr : Num) =>
        #|  (P : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) =>
        #|  (Q : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) => false,
        #|  fs,tabs,inst,ret,
        #|  (vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|  (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|    vs == NIL && lc == APPEND(args,(NIL : List[Value])) &&
        #|    args == [V_num(ConstInt32(work)),V_num(ConstInt32(n))] &&
        #|    val(work)+4096 <= 4294967296 &&
        #|    star(pts(val(work),serialise_i32(m0)),
        #|      star(pts(val(work)+4092,serialise_i32(consumed)),fp(gs,ms)),h),
        #|  publish_source_code,ret,[ret],5)
      ),
    ),
    ctx=vars + [ret],
  )
  let expected = @kernel.vsubst(@list.List([(post, ret)]), contract)
  @bool.list_mk_forall(@list.List(vars), expected)
}

///|
fn expected_inflate_raw_source_total() -> @kernel.Term raise {
  let i32_ty = @quote.elab_term(@quote.q("T_num(T_i32)"))
  let ps = @lists.mk_list(
    @list.List(Array::make(11, i32_ty)),
    @kernel.type_of(i32_ty),
  )
  let ts = @lists.mk_list(
    @list.List(Array::make(21, i32_ty)),
    @kernel.type_of(i32_ty),
  )
  let zeros = @proofutil.value_list(
    Array::make(21, @quote.elab_term(@quote.q("V_num(ConstInt32(word(0)))"))),
  )
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let bs_ty = @quote.elab_type(@quote.qty("List[Word[8]]"))
  let num_ty = @quote.elab_type(@quote.qty("Num"))
  let vars = [
    @kernel.mk_var("fs", @quote.elab_type(@quote.qty("List[Cl]"))),
    @kernel.mk_var(
      "tabs",
      @quote.elab_type(@quote.qty("List[(Tab_t,List[V_ref])]")),
    ),
    @kernel.mk_var("inst", @quote.elab_type(@quote.qty("Inst"))),
    @kernel.mk_var("src", w32_ty),
    @kernel.mk_var("base", w32_ty),
    @kernel.mk_var("shift", w32_ty),
    @kernel.mk_var("dst", w32_ty),
    @kernel.mk_var("dp", w32_ty),
    @kernel.mk_var("work", w32_ty),
    @kernel.mk_var("nw", w32_ty),
    @kernel.mk_var("m0", w32_ty),
    @kernel.mk_var("m1", w32_ty),
    @kernel.mk_var("input", bs_ty),
    @kernel.mk_var("buf", bs_ty),
    @kernel.mk_var("seed", bs_ty),
    @kernel.mk_var("origin", num_ty),
    @kernel.mk_var("win", num_ty),
    @kernel.mk_var(
      "fp",
      @quote.elab_type(
        @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
      ),
    ),
    @kernel.mk_var("args", @quote.elab_type(@quote.qty("List[Value]"))),
  ]
  let params = @kernel.mk_var("params", @kernel.type_of(ps))
  let types = @kernel.mk_var("types", @kernel.type_of(ts))
  let zs = @kernel.mk_var("zs", @kernel.type_of(zeros))
  let ctx = vars + [params, types, zs]
  let post = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == [V_num(ConstInt32(zmember_ret(zraw(input,LENGTH(buf),val(nw),win,origin,seed))))] &&
        #|  zraw_fits(input,buf,nw,zraw(input,LENGTH(buf),val(nw),win,origin,seed)) &&
        #|  (if val(nw) < 4096 {
        #|    zmember_ret(zraw(input,LENGTH(buf),val(nw),win,origin,seed)) == word(4294967292)
        #|  } else {
        #|    zreported(
        #|      finish_flate(inflate_raw_seeded(seed,SOME(LENGTH(buf)),win,input,8*origin)),
        #|      zmember_ret(zraw(input,LENGTH(buf),val(nw),win,origin,seed)),
        #|      zout(zraw(input,LENGTH(buf),val(nw),win,origin,seed)),
        #|      fcount(zraw(input,LENGTH(buf),val(nw),win,origin,seed),m0))
        #|  }) &&
        #|  star(pts(val(src),input),
        #|    star(pts(val(dst),zdata(buf,zout(zraw(input,LENGTH(buf),val(nw),win,origin,seed)))),
        #|      star(zraw_meta(nw,work,m0,m1,zraw(input,LENGTH(buf),val(nw),win,origin,seed)),
        #|        star(pts(val(dp),seed),fp(gs,ms)))),h)
      ),
    ),
    ctx~,
  )
  let ret = @kernel.mk_var("ret", @kernel.type_of(post))
  let contract = @quote.elab_term(
    @quote.q(
      (
        #|inflate_raw_source_native(inst) == Func_native(inst,
        #|  Tf(params,[T_num(T_i32)]),types,inflate_raw_source_code) &&
        #|n_zeros(types) == SOME(zs) &&
        #|sl_total_g(
        #|  (addr : Num) =>
        #|  (P : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) =>
        #|  (Q : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) => false,
        #|  fs,tabs,inst,ret,
        #|  (vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|  (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|    vs == NIL && lc == APPEND(args,zs) &&
        #|    args == [
        #|      V_num(ConstInt32(src)),
        #|      V_num(ConstInt32(word(origin))),
        #|      V_num(ConstInt32(word(LENGTH(input)))),
        #|      V_num(ConstInt32(base)),
        #|      V_num(ConstInt32(shift)),
        #|      V_num(ConstInt32(word(LENGTH(buf)))),
        #|      V_num(ConstInt32(dp)),
        #|      V_num(ConstInt32(word(LENGTH(seed)))),
        #|      V_num(ConstInt32(word(win))),
        #|      V_num(ConstInt32(work)),
        #|      V_num(ConstInt32(nw))
        #|    ] &&
        #|    (LENGTH(input) < 2147483648 && LENGTH(buf) < 2147483648 &&
        #|     val(src)+LENGTH(input) <= 4294967296 && val(dst)+LENGTH(buf) <= 4294967296 &&
        #|     (!(val(nw) < 4096) → val(work)+4096 <= 4294967296) &&
        #|     LENGTH(seed) < 2147483648 && val(dp)+LENGTH(seed) <= 4294967296 &&
        #|     origin <= LENGTH(input) && win <= 32768 && word_add(base,shift) == dst) &&
        #|    star(pts(val(src),input),
        #|      star(pts(val(dst),buf),
        #|        star(zmeta(nw,work,m0,m1),
        #|          star(pts(val(dp),seed),fp(gs,ms)))),h),
        #|  inflate_raw_source_code,ret,[ret],8+(8*LENGTH(input)+1)*3384436392828+7)
      ),
    ),
    ctx=ctx + [ret],
  )
  let expected = @kernel.vsubst(
    @list.List([(ps, params), (ts, types), (zeros, zs), (post, ret)]),
    contract,
  )
  @bool.list_mk_forall(@list.List(vars), expected)
}

///|
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  let pub_code = @quote.elab_term(@quote.q("publish_source_code"))
  let raw_code = @quote.elab_term(@quote.q("inflate_raw_source_code"))
  {
    "publish_source_code": @basics.mk_eq(pub_code, publish_func.code_term()),
    "publish_source_total": expected_publish_source_total(),
    "inflate_raw_source_code": @basics.mk_eq(
      raw_code,
      inflate_raw_func.code_term(),
    ),
    "inflate_raw_source_total": expected_inflate_raw_source_total(),
  }
}
