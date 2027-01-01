// Independent statements for the release audit. This file does not
// inspect proof conclusions, specialize theorems or call the proof's
// statement builders. The manifest supplies module indices and types.

///|
fn expected_total(dict : Bool) -> @kernel.Term raise {
  let roles = flate_manifest.roles()
  let valtypes = (ts : Array[String]) => {
    hol_list(ts.map(t => if t == "v128" { "T_vec(T_v128)" } else { "T_num(T_\{t})" }))
  }
  let native = flate_manifest.functions.map(f => {
    let name = roles.keys().collect().filter(n => roles[n].index == f.index)[0]
    let sig = "Tf(\{valtypes(f.params)},\{valtypes(f.results)})"
    "EL(sfunc_ind(inst,\{f.index}),fs) == Func_native(inst,\{sig},\{valtypes(f.locals)},flate_\{name}_code)"
  }).join(" && ")
  let bind = "∀ outside : \{heap}, "
  let image = (dest : String, count : String, checksum : String, store : String) => {
    let contents = "input,\{dest},nw,\{count},\{checksum}"
    let mem = "EL(j,s_mems(\{store}))"
    if dict { "zdict_placed(src,dst,work,\{contents},dp,seed,outside,\{mem})" } else { "zlib_placed(src,dst,work,\{contents},outside,\{mem})" }
  }
  let params = if dict { "∀ dp : Word[32], ∀ seed : "+bs+", " } else { "" }
  let extra = if dict { " && (LENGTH(seed) < 2147483648 && val(dp)+LENGTH(seed) <= 4294967296)" } else { "" }
  let index = roles[if dict { "inflate_dict" } else { "inflate" }].index
  let spec = if dict { "spec_flate_dict_into(seed,input,LENGTH(buf))" } else { "spec_flate_into(input,LENGTH(buf))" }
  let budget = if dict { "flate_dict_step_bound" } else { "flate_step_bound" }
  let call = if dict { "APPEND(vs0,[V_num(ConstInt32(src)),V_num(ConstInt32(dst)),V_num(ConstInt32(dp)),V_num(ConstInt32(work))])" } else { "APPEND(vs0,[V_num(ConstInt32(src)),V_num(ConstInt32(dst)),V_num(ConstInt32(work))])" }
  let start = "(s,f,APPEND(MAP(v_to_e,\{call}),[Basic(Call(\{index}))]))"
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let scan = "zraw(input,LENGTH(buf),val(nw),32768,0,\{if dict {"seed"} else {"NIL"}})"
  let status = "zmember_ret(\{scan})"
  let out = "zout(\{scan})"
  let count = "fcount(\{scan},m0)"
  let final_image = image("zdata(buf,\{out})", count, "m1", "s2")
  let post =
    $|es2 == MAP(v_to_e,APPEND(vs0,[V_num(ConstInt32(\{status}))])) &&
    #|s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst &&
    #|f_locs(f2) == f_locs(f) && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) &&
    #|gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(EL(j,s_mems(s))) &&
    $|\{final_image} && (if val(nw) < 4096 { \{status} == word(4294967292) } else {
    $|  zreported(\{spec},\{status},\{out},\{count}) })
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      #|∀ src : Word[32], ∀ dst : Word[32], ∀ work : Word[32], ∀ nw : Word[32],
      $|∀ input : \{bs}, ∀ buf : \{bs}, ∀ m0 : Word[32], ∀ m1 : Word[32],
      $|\{params}\{bind}∀ vs0 : List[Value], \{native} &&
      #|s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) &&
      #|j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      $|((LENGTH(input) < 2147483648 && LENGTH(buf) < 2147483648 &&
      #| val(src)+LENGTH(input) <= 4294967296 && val(dst)+LENGTH(buf) <= 4294967296 &&
      $| (!(val(nw) < 4096) → val(work)+4096 <= 4294967296))\{extra}) &&
      $|\{image("buf","m0","m1","s")} →
      $|(∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) →
      $|  k <= \{budget}(LENGTH(input),LENGTH(buf))) &&
      $|(∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{post})) &&
      $|(∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr],
      $|  \{reached} && irreducible((s2,f2,es2)) → (\{post}))
    ),
  )
}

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
    "flate_inflate_total": expected_total(false),
    "flate_inflate_dict_total": expected_total(true),
    "publish_source_code": @basics.mk_eq(pub_code, publish_func.code_term()),
    "publish_source_total": expected_publish_source_total(),
    "inflate_raw_source_code": @basics.mk_eq(
      raw_code,
      inflate_raw_func.code_term(),
    ),
    "inflate_raw_source_total": expected_inflate_raw_source_total(),
  }
}
