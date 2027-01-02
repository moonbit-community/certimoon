// Independent statements for the release audit. This file does not
// inspect proof conclusions, specialize theorems or call the proof's
// statement builders. All 4 `#hol.wat` source inline-WAT roots are
// built directly via `@quote` and `@wasm.WasmFunc::code_term()`.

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
