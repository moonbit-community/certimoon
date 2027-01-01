// Independent release contract. Pin the ABI, local initialization, memory
// frame, result and rank-derived bound without reading any proof conclusions.
// Audit the program equation separately against the typed `@wasm.WasmFunc`.

///|
pub fn release_roots() -> Map[String, Term] raise {
  let code = elab_term(q("adler_source_code"))
  let code_eq = mk_eq(code, adler32_update_func.code_term())
  let i32 = elab_term(q("T_num(T_i32)"))
  let vec = elab_term(q("T_vec(T_v128)"))
  let ts = @lists.mk_list(
    @list.List(Array::make(4, i32) + Array::make(8, vec)),
    @kernel.type_of(i32),
  )
  let zeros = value_list(
    Array::make(4, elab_term(q("V_num(ConstInt32(word(0)))"))) +
    Array::make(8, elab_term(q("V_vec(ConstVec128(mk_v128(word(0))))"))),
  )
  let vars = [
    @kernel.mk_var("fs", elab_type(qty("List[Cl]"))),
    @kernel.mk_var("tabs", elab_type(qty("List[(Tab_t,List[V_ref])]"))),
    @kernel.mk_var("inst", elab_type(qty("Inst"))),
    word_var("adler"),
    word_var("src"),
    word_var("off"),
    word_var("dst"),
    output(),
    num_var("upper"),
    @kernel.mk_var("zfact", @kernel.bool_ty),
    frame_var(),
    value_var("args"),
  ]
  let types = @kernel.mk_var("types", @kernel.type_of(ts))
  let zs = value_var("zs")
  let ctx = vars + [types, zs]
  let post = elab_term(
    q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == [V_num(ConstInt32(word(adler32_seed_update(val(adler),out))))] &&
        #|  zfact && star(pts(val(dst),out),fp(gs,ms),h)
      ),
    ),
    ctx~,
  )
  let ret = @kernel.mk_var("ret", @kernel.type_of(post))
  let contract = elab_term(
    q(
      (
        #|adler_source_native(inst) == Func_native(inst,
        #|  Tf([T_num(T_i32),T_num(T_i32),T_num(T_i32),T_num(T_i32)],[T_num(T_i32)]),
        #|  types,adler_source_code) &&
        #|n_zeros(types) == SOME(zs) &&
        #|sl_total_g(
        #|  (addr : Num) =>
        #|  (P : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) =>
        #|  (Q : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) => false,
        #|  fs,tabs,inst,ret,
        #|  (vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|  (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|    vs == NIL && lc == APPEND(args,zs) &&
        #|    args == [V_num(ConstInt32(adler)),V_num(ConstInt32(src)),
        #|      V_num(ConstInt32(off)),V_num(ConstInt32(word(LENGTH(out))))] &&
        #|    (word_add(src,off) == dst && zfact && LENGTH(out) <= upper &&
        #|     LENGTH(out) < 2147483648 && val(dst)+LENGTH(out) <= 4294967296) &&
        #|    star(pts(val(dst),out),fp(gs,ms),h),
        #|  adler_source_code,ret,[ret],12+(upper+1)*166190+4)
      ),
    ),
    ctx=ctx + [ret],
  )
  let expected = @kernel.vsubst(
    @list.List([(ts, types), (zeros, zs), (post, ret)]),
    contract,
  )
  let exp_code = elab_term(q("adler_expected_source_code"))
  let exp_code_eq = mk_eq(exp_code, expected_func.code_term())
  {
    "adler_source_code": code_eq,
    "adler_source_total": all(vars, expected),
    "adler_expected_source_code": exp_code_eq,
    "adler_expected_source_total": expected_adler_expected_source_total(),
  }
}

///|
fn expected_adler_expected_source_total() -> Term raise {
  let vars = [
    @kernel.mk_var("fs", elab_type(qty("List[Cl]"))),
    @kernel.mk_var("tabs", elab_type(qty("List[(Tab_t,List[V_ref])]"))),
    @kernel.mk_var("inst", elab_type(qty("Inst"))),
    word_var("work"),
    word_var("tag"),
    frame_var(),
    value_var("args"),
  ]
  let post = elab_term(
    q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == [V_num(ConstInt32(tag))] &&
        #|  star(pts(val(work)+4,serialise_i32(tag)),fp(gs,ms),h)
      ),
    ),
    ctx=vars,
  )
  let ret = @kernel.mk_var("ret", @kernel.type_of(post))
  let contract = elab_term(
    q(
      (
        #|adler_expected_source_native(inst) == Func_native(inst,
        #|  Tf([T_num(T_i32)],[T_num(T_i32)]),
        #|  (NIL : List[Valtype]),adler_expected_source_code) &&
        #|n_zeros((NIL : List[Valtype])) == SOME((NIL : List[Value])) &&
        #|sl_total_g(
        #|  (addr : Num) =>
        #|  (P : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) =>
        #|  (Q : (List[Value],List[Value],Num,(Num) -> Option[Word[8]]) -> Bool) => false,
        #|  fs,tabs,inst,ret,
        #|  (vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|  (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|    vs == NIL && lc == APPEND(args,(NIL : List[Value])) &&
        #|    args == [V_num(ConstInt32(work))] &&
        #|    star(pts(val(work)+4,serialise_i32(tag)),fp(gs,ms),h),
        #|  adler_expected_source_code,ret,[ret],2)
      ),
    ),
    ctx=vars + [ret],
  )
  all(vars, @kernel.vsubst(@list.List([(post, ret)]), contract))
}
