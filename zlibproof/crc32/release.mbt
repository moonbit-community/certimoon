// Parse the expected release statements independently of the proof builders.
// Only function indices, types and the relationship between the exports
// and their callees come from the generated manifest.

///|
fn expected_total(init : Bool) -> @kernel.Term raise {
  let roles = crc32_manifest.roles()
  let valtypes = (ts : Array[String]) => {
    hol_list(ts.map(t => "T_num(T_\{t})"))
  }
  let native = crc32_manifest.functions.map(f => {
    let name = roles.keys().collect().filter(n => roles[n].index == f.index)[0]
    let sig = "Tf(\{valtypes(f.params)},\{valtypes(f.results)})"
    "EL(sfunc_ind(inst,\{f.index}),fs) == Func_native(inst,\{sig},\{valtypes(f.locals)},crc32_\{name}_code)"
  }).join(" && ")
  let bind = if init {
    "∀ t : Word[32], ∀ buf : \{bs}, "
  } else {
    "∀ c : Word[32], ∀ src : Word[32], ∀ off : Word[32], ∀ n : Word[32], ∀ t : Word[32], ∀ input : \{bs}, ∀ buf : \{bs}, "
  }
  let limits = if init {
    "LENGTH(buf) < 2147483648 && val(t)+LENGTH(buf) <= 4294967296"
  } else {
    (
      #|LENGTH(input) < 2147483648 && val(off)+val(n) <= LENGTH(input) &&
      #|val(src)+LENGTH(input) <= 4294967296 && val(t)+8192 <= 4294967296 &&
      #|8192 <= LENGTH(buf) && crc_table_ok(take(8192,buf))
    )
  }
  let data = if init {
    "(if LENGTH(buf) < 8192 { buf } else { APPEND(words_bytes(crc_slices),drop(8192,buf)) })"
  } else {
    "buf"
  }
  let other = if init {
    "(val(word_sub(t,word(4))),serialise_i32(word(LENGTH(buf))))"
  } else {
    "(val(src),input)"
  }
  let before = "region_image([(val(t),buf),\{other}],outside,EL(j,s_mems(s)))"
  let after = "region_image([(val(t),\{data}),\{other}],outside,EL(j,s_mems(s2)))"
  let same = "SND(EL(j,s_mems(s2))) == SND(EL(j,s_mems(s)))"
  let preserved = if init {
    "(if LENGTH(buf) < 8192 { \{same} } else { crc_table_ok(take(8192,\{data})) })"
  } else {
    same
  }
  let result = if init {
    "(if LENGTH(buf) < 8192 { word(4294967292) } else { word(0) })"
  } else {
    "crc32_public(c,take(val(n),drop(val(off),input)))"
  }
  let args = if init { ["t"] } else { ["c","src","off","n","t"] }
  let call = "APPEND(vs0,\{hol_list(args.map(x => "V_num(ConstInt32(\{x}))"))})"
  let index = roles[if init { "init" } else { "update" }].index
  let start = "(s,f,APPEND(MAP(v_to_e,\{call}),[Basic(Call(\{index}))]))"
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let bound = if init { "crc32_init_step_bound" } else { "crc32_update_step_bound(val(n))" }
  let store = if init { "s_globs(s2) == s_globs(s)" } else { "s_globs(s2) == s_globs(s) && s2 == s" }
  let post =
    $|es2 == MAP(v_to_e,APPEND(vs0,[V_num(ConstInt32(\{result}))])) &&
    #|s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst &&
    #|f_locs(f2) == f_locs(f) && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) &&
    #|gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(EL(j,s_mems(s))) &&
    $|\{after} && \{preserved} && \{store}
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      $|\{bind}∀ outside : \{heap}, ∀ vs0 : List[Value], \{native} &&
      #|s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) &&
      #|j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      $|(\{limits}) && \{before} → bounded(\{bound},\{start}) &&
      $|(∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) → k <= \{bound}) &&
      $|(∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{post})) &&
      $|(∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr],
      $|  \{reached} && irreducible((s2,f2,es2)) → (\{post}))
    ),
  )
}

///|
/// The original four-slice proof remains an independently audited root.
fn expected_code_spec() -> @kernel.Term raise {
  let mem = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(arr(val(t),crc_tables),star(pts(val(p),bs),fp(gs,ms)),h)"
  tm(
    (
      #|∀ vs0 : List[Value], ∀ p : Word[32], ∀ n : Word[32], ∀ t : Word[32],
      $|∀ c : Word[32], ∀ bs : \{bs}, ∀ fp : \{rty},
      #|LENGTH(bs) == val(n) && val(p)+LENGTH(bs) <= 4294967296 && val(t)+4096 <= 4294967296 →
      #|sl_triple(st(vs0,[V_num(ConstInt32(p)),V_num(ConstInt32(n)),
      $|  V_num(ConstInt32(t)),V_num(ConstInt32(c))],\{mem}),crc32_code,
      #|  st(APPEND(vs0,[V_num(ConstInt32(word_not(crc_upd(word_not(c),bs))))]),
      #|    [V_num(ConstInt32(word_add(p,n))),V_num(ConstInt32(word(0))),
      $|     V_num(ConstInt32(t)),V_num(ConstInt32(crc_upd(word_not(c),bs)))],\{mem}))
    ),
  )
}

///|
fn expected_init_table_source_total() -> @kernel.Term raise {
  let i32_ty = @quote.elab_term(@quote.q("T_num(T_i32)"))
  let ts = @lists.mk_list(
    @list.List(Array::make(2, i32_ty)),
    @kernel.type_of(i32_ty),
  )
  let zeros = @proofutil.value_list(
    Array::make(2, @quote.elab_term(@quote.q("V_num(ConstInt32(word(0)))"))),
  )
  let vars = [
    @kernel.mk_var("fs", @quote.elab_type(@quote.qty("List[Cl]"))),
    @kernel.mk_var(
      "tabs",
      @quote.elab_type(@quote.qty("List[(Tab_t,List[V_ref])]")),
    ),
    @kernel.mk_var("inst", @quote.elab_type(@quote.qty("Inst"))),
    @kernel.mk_var("t", @quote.elab_type(@quote.qty("Word[32]"))),
    @kernel.mk_var("buf", @quote.elab_type(@quote.qty("List[Word[8]]"))),
    @kernel.mk_var(
      "fp",
      @quote.elab_type(
        @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
      ),
    ),
    @kernel.mk_var("args", @quote.elab_type(@quote.qty("List[Value]"))),
  ]
  let types = @kernel.mk_var("types", @kernel.type_of(ts))
  let zs = @kernel.mk_var("zs", @kernel.type_of(zeros))
  let ctx = vars + [types, zs]
  let post = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == [V_num(ConstInt32(if LENGTH(buf) < 8192 { word(4294967292) } else { word(0) }))] &&
        #|  star(
        #|    pts(val(t),if LENGTH(buf) < 8192 { buf } else { APPEND(words_bytes(crc_slices),drop(8192,buf)) }),
        #|    fp(gs,ms),h)
      ),
    ),
    ctx~,
  )
  let ret = @kernel.mk_var("ret", @kernel.type_of(post))
  let contract = @quote.elab_term(
    @quote.q(
      (
        #|crc32_init_table_source_native(inst) == Func_native(inst,
        #|  Tf([T_num(T_i32),T_num(T_i32)],[T_num(T_i32)]),
        #|  types,crc32_init_table_source_code) &&
        #|n_zeros(types) == SOME(zs) &&
        #|sl_total_g(
        #|  (addr : Num) =>
        #|  (P : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) =>
        #|  (Q : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) => false,
        #|  fs,tabs,inst,ret,
        #|  (vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|  (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|    vs == NIL && lc == APPEND(args,zs) &&
        #|    args == [V_num(ConstInt32(t)),V_num(ConstInt32(word(LENGTH(buf))))] &&
        #|    (LENGTH(buf) < 2147483648 && val(t)+LENGTH(buf) <= 4294967296) &&
        #|    star(pts(val(t),buf),fp(gs,ms),h),
        #|  crc32_init_table_source_code,ret,[ret],72814)
      ),
    ),
    ctx=ctx + [ret],
  )
  let expected = @kernel.vsubst(
    @list.List([(ts, types), (zeros, zs), (post, ret)]),
    contract,
  )
  @bool.list_mk_forall(@list.List(vars), expected)
}

///|
fn expected_update_source_total() -> @kernel.Term raise {
  let i32_ty = @quote.elab_term(@quote.q("T_num(T_i32)"))
  let ts = @lists.mk_list(
    @list.List(Array::make(5, i32_ty)),
    @kernel.type_of(i32_ty),
  )
  let zeros = @proofutil.value_list(
    Array::make(5, @quote.elab_term(@quote.q("V_num(ConstInt32(word(0)))"))),
  )
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let vars = [
    @kernel.mk_var("fs", @quote.elab_type(@quote.qty("List[Cl]"))),
    @kernel.mk_var(
      "tabs",
      @quote.elab_type(@quote.qty("List[(Tab_t,List[V_ref])]")),
    ),
    @kernel.mk_var("inst", @quote.elab_type(@quote.qty("Inst"))),
    @kernel.mk_var("c", w32_ty),
    @kernel.mk_var("src", w32_ty),
    @kernel.mk_var("off", w32_ty),
    @kernel.mk_var("n", w32_ty),
    @kernel.mk_var("t", w32_ty),
    @kernel.mk_var("input", @quote.elab_type(@quote.qty("List[Word[8]]"))),
    @kernel.mk_var(
      "fp",
      @quote.elab_type(
        @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
      ),
    ),
    @kernel.mk_var("args", @quote.elab_type(@quote.qty("List[Value]"))),
  ]
  let types = @kernel.mk_var("types", @kernel.type_of(ts))
  let zs = @kernel.mk_var("zs", @kernel.type_of(zeros))
  let ctx = vars + [types, zs]
  let post = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == [V_num(ConstInt32(crc32_public(c,take(val(n),drop(val(off),input)))))] &&
        #|  star(arr(val(t),crc_slices),star(pts(val(src),input),fp(gs,ms)),h)
      ),
    ),
    ctx~,
  )
  let ret = @kernel.mk_var("ret", @kernel.type_of(post))
  let contract = @quote.elab_term(
    @quote.q(
      (
        #|crc32_update_source_native(inst) == Func_native(inst,
        #|  Tf([T_num(T_i32),T_num(T_i32),T_num(T_i32),T_num(T_i32),T_num(T_i32)],[T_num(T_i32)]),
        #|  types,crc32_update_source_code) &&
        #|n_zeros(types) == SOME(zs) &&
        #|sl_total_g(
        #|  (addr : Num) =>
        #|  (P : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) =>
        #|  (Q : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) => false,
        #|  fs,tabs,inst,ret,
        #|  (vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|  (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|    vs == NIL && lc == APPEND(args,zs) &&
        #|    args == [V_num(ConstInt32(c)),V_num(ConstInt32(src)),
        #|      V_num(ConstInt32(off)),V_num(ConstInt32(n)),V_num(ConstInt32(t))] &&
        #|    (LENGTH(input) < 2147483648 && val(off)+val(n) <= LENGTH(input) &&
        #|     val(src)+LENGTH(input) <= 4294967296 && val(t)+8192 <= 4294967296) &&
        #|    star(arr(val(t),crc_slices),star(pts(val(src),input),fp(gs,ms)),h),
        #|  crc32_update_source_code,ret,[ret],39363+116*val(n))
      ),
    ),
    ctx=ctx + [ret],
  )
  let expected = @kernel.vsubst(
    @list.List([(ts, types), (zeros, zs), (post, ret)]),
    contract,
  )
  @bool.list_mk_forall(@list.List(vars), expected)
}

///|
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  let init_src_code = @quote.elab_term(@quote.q("crc32_init_table_source_code"))
  let upd_src_code = @quote.elab_term(@quote.q("crc32_update_source_code"))
  {
    "crc32_code_spec": expected_code_spec(),
    "crc32_init_total": expected_total(true),
    "crc32_update_total": expected_total(false),
    "crc32_init_table_source_code": @basics.mk_eq(
      init_src_code,
      crc32_init_table_raw_func.code_term(),
    ),
    "crc32_init_table_source_total": expected_init_table_source_total(),
    "crc32_update_source_code": @basics.mk_eq(
      upd_src_code,
      crc32_update_raw_func.code_term(),
    ),
    "crc32_update_source_total": expected_update_source_total(),
  }
}
