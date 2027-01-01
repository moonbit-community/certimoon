// Total-correctness proofs for the `#hol.wat` source inline-WAT kernels
// `header`, `check_dict`, and `trailer` in `zlib.wasm/internal/zlib_kernel/framing.wasm.mbt`.
// Built directly from the lifted `@wasm.WasmFunc` values using typed `@kernel.Term`s
// and compile-time `@quote` elaboration (zero `code_of_wat` or `parse_term`).

///|
fn src_num_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("Num")))
}

///|
fn src_word_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("Word[32]")))
}

///|
fn src_bytes_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Word[8]]")))
}

///|
fn src_value_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Value]")))
}

///|
fn src_frame_var() -> @kernel.Term raise {
  @kernel.mk_var(
    "fp",
    @quote.elab_type(
      @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
    ),
  )
}

///|
fn src_module_env() -> Array[@kernel.Term] raise {
  let mut ty = @kernel.get_const_type("sl_triple_g")
  let vars = []
  for name in ["G", "fs", "tabs", "inst"] {
    let (arg, rest) = @basics.dest_fun_ty(ty)
    vars.push(@kernel.mk_var(name, arg))
    ty = rest
  }
  vars
}

///|
fn src_assertion(name : String) -> @kernel.Term raise {
  let (ty, _) = @basics.dest_fun_ty(
    @kernel.type_of(@proofutil.app("sl_triple_g", src_module_env())),
  )
  @kernel.mk_var(name, ty)
}

///|
fn src_all(
  vars : Array[@kernel.Term],
  body : @kernel.Term,
) -> @kernel.Term raise {
  @bool.list_mk_forall(@list.List(vars), body)
}

///|
#callsite(autofill(loc))
fn src_define_body(
  name : String,
  args : Array[@kernel.Term],
  rhs : @kernel.Term,
  loc~ : SourceLoc,
) -> Unit raise {
  let ty = args.rev_fold(init=@kernel.type_of(rhs), (t, v) => {
    @basics.mk_fun_ty(@kernel.type_of(v), t)
  })
  let lhs = @basics.list_mk_comb(@kernel.mk_var(name, ty), @list.List(args))
  @logic.def_term(name, @basics.mk_eq(lhs, rhs), loc~)
}

///|
fn src_no_calls() -> @kernel.Term raise {
  let pred_ty = @quote.elab_type(
    @quote.qty(
      "(List[Value], List[Value], Num, (Num) -> Option[Word[8]]) -> Bool",
    ),
  )
  @basics.list_mk_abs(
    @list.List([
      src_num_var("addr"),
      @kernel.mk_var("P", pred_ty),
      @kernel.mk_var("Q", pred_ty),
    ]),
    @quote.elab_term(@quote.q("false")),
  )
}

///|
fn src_close_leaf(
  prefix : String,
  func : @wasm.WasmFunc,
  code_doc : String,
  total_doc : String,
  domain_vars : Array[@kernel.Term],
  args_var : @kernel.Term,
  zeros_val : @kernel.Term,
  pre : @kernel.Term,
  post : @kernel.Term,
  vcs : Array[@tactics.Tactic],
  rules~ : Array[String] = @logic.step_rules,
  rws~ : Array[@kernel.Thm] = [@lists.thm("APPEND")] + star_rules(),
) -> Unit raise {
  let code = func.code_term()
  let named = @logic.program_term(prefix + "_code", code, doc=code_doc)
  let env = src_module_env()
  let inst = env[3]
  let sig = func.signature_term()
  let locals = func.locals_term()
  src_define_body(
    prefix + "_native",
    [inst],
    @proofutil.app("Func_native", [inst, sig, locals, named]),
  )
  let zeros = @logic.lemma_term(
    prefix + "_zeros",
    @basics.mk_eq(
      @proofutil.app("n_zeros", [locals]),
      @proofutil.app("SOME", [zeros_val]),
    ),
    @proofutil.zeros_tac(),
  )
  let rp = src_assertion("rp")
  let labels = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let safe_goal = src_all(
    env + [rp] + domain_vars + [args_var],
    @proofutil.app("sl_triple_g", env + [rp, pre, code, post, labels]),
  )
  let safe = @bool.spec_all(
    @logic.sym_prove_term(
      prefix + "_body",
      safe_goal,
      [],
      vcs,
      rules~,
      rws~,
      kind="lemma",
    ),
  )
  let n_step = src_num_var("n")
  let ok_hyp = @kernel.assume_rule(
    src_all([n_step], @proofutil.app("specs_ok", [n_step] + env)),
  )
  let term = @logic.term_of_bound(ok_hyp, safe)
  let total = @logic.total_g(safe, term)
  let no_calls = src_no_calls()
  let rest = env[1:].to_owned()
  let empty = @tactics.prove(
    src_all([n_step], @proofutil.app("specs_ok", [n_step, no_calls] + rest)),
    rw([thm("specs_ok")]),
  )
  let specialized = @kernel.inst_rule(
    @list.List([(no_calls, env[0]), (post, rp)]),
    total,
  )
  let closed = @bool.prove_hyp(empty, specialized)
  let goal = @proofutil.app(
    "sl_total_g",
    [no_calls] +
    rest +
    [post, pre, named, post, labels, @kernel.rand(@kernel.concl(closed))],
  )
  let unfold = @simp.pure_once_rewrite_conv(ths([thm(prefix + "_code")]))
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(@proofutil.beta(), named_total)
  let root = @bool.genl(
    @list.List(rest + domain_vars + [args_var]),
    @bool.conj(thm(prefix + "_native"), @bool.conj(zeros, body)),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open " + prefix + " theorem")
  }
  @logic.record(prefix + "_total", root, kind="theorem", doc=total_doc)
}

///|
fn src_header_vcs(fcheck : @kernel.Thm) -> Array[@tactics.Tactic] raise {
  let input = src_bytes_var("input")
  let conds = [
    @quote.q("!(2 <= LENGTH((input : List[Word[8]])))"),
    @quote.q("2 <= LENGTH((input : List[Word[8]]))"),
    @quote.q("DIV(zbyte((input : List[Word[8]]),0),16) <= 7"),
    @quote.q("!(DIV(zbyte((input : List[Word[8]]),0),16) <= 7)"),
  ]
  let basic = seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          thm("val_ult"),
          thm("val_ugt"),
          @logic.arith_q(@quote.q("∀ x : Num, ∀ y : Num, (x > y) == (y < x)")),
          thm("zhalf"),
          @equal.gsym(@words.thm("VAL_EQ_0")),
          @equal.gsym(@words.thm("VAL_EQ")),
          thm("val_rem_u"),
          thm("zmask_15"),
          thm("zmask_1"),
          thm("zshr_4"),
          thm("zshr_5"),
          thm("val_byte_zx"),
          @equal.gsym(thm("zbyte")),
        ]),
      ),
    ),
    @tactics.assume_tac(
      @proofutil.at_q(
        "zbyte_bound",
        [@quote.q("input"), @quote.q("0")],
        ctx=[input],
      ),
    ),
    @tactics.assume_tac(
      @proofutil.at_q(
        "zbyte_bound",
        [@quote.q("input"), @quote.q("1")],
        ctx=[input],
      ),
    ),
    val_words_tac(),
    both([@arith.thm("ADD_CLAUSES"), fcheck, @equal.gsym(thm("zbyte"))]),
    val_words_tac(),
  ])
  let simplify = [
    "zhead", "zready", "zearly", "zheader_valid", "has_dictionary", "zmember_ret",
    "zkind",
  ].map(thm)
  let err = (k : Int32) => {
    let cs = if k == 0 {
      []
    } else if k == 1 {
      [0]
    } else if k == 3 {
      [1, 3]
    } else if k > 3 {
      [1, 2]
    } else {
      [1]
    }
    seq(
      [basic] +
      cs.map(i => @logic.have_q(conds[i], @int.asm_arith_tac)) +
      [
        arw(simplify),
        calc(),
        arw(star_rules()),
        @tactics.try_tac(
          seq([
            @proofutil.exs_q([@quote.q("(NIL : List[Value])")]),
            arw([@lists.thm("APPEND")] + star_rules()),
          ]),
        ),
        @tactics.try_tac(@int.asm_arith_tac),
      ],
    )
  }
  let read = seq([basic, @int.asm_arith_tac])
  let start = seq([
    basic,
    @logic.have_q(conds[1], @int.asm_arith_tac),
    @logic.have_q(conds[2], @int.asm_arith_tac),
    @quote.mp_at(
      thm("zwindow_word"),
      [@quote.q("EL(0,(input : List[Word[8]]))")],
    ),
    arw([@equal.gsym(thm("zbyte"))]),
    strip(),
    arw(simplify + [thm("zwindow"), @equal.gsym(thm("zbyte"))] + star_rules()),
    calc(),
    arw(star_rules()),
    @tactics.try_tac(@int.asm_arith_tac),
  ])
  [
    err(0),
    err(1),
    read,
    err(2),
    read,
    err(3),
    read,
    read,
    read,
    err(4),
    read,
    err(5),
    read,
    start,
  ]
}

///|
fn prove_header_source() -> Unit raise {
  let fcheck = @logic.lemma_q(
    "zlib_source_fcheck",
    @quote.q(
      (
        #|∀ x : Word[8], ∀ y : Word[8],
        #|  word_add(word_mul(word(256),(word_zx(x) : Word[32])),word_zx(y)) ==
        #|    word(256*val(x)+val(y))
      ),
    ),
    seq([
      rw([
        @words.thm("word_zx"),
        @equal.gsym(@words.thm("WORD_MUL")),
        @equal.gsym(@words.thm("WORD_ADD")),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_32"),
      ]),
      calc(),
      rw([]),
    ]),
  )
  let zeros_val = @proofutil.value_list([
    @quote.elab_term(@quote.q("V_num(ConstInt32(word(0)))")),
  ])
  let src = src_word_var("src")
  let nw = src_word_var("nw")
  let input = src_bytes_var("input")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let zs = @kernel.mk_var("zs", @kernel.type_of(zeros_val))
  let domain_vars = [src, nw, input, fp]
  let ctx = domain_vars + [args, zs]
  let pre_tmpl = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == NIL && lc == APPEND(args,zs) &&
        #|  args == [
        #|    V_num(ConstInt32(src)),
        #|    V_num(ConstInt32(word(LENGTH(input)))),
        #|    V_num(ConstInt32(nw))
        #|  ] &&
        #|  (LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296) &&
        #|  star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    ctx~,
  )
  let pre = @kernel.vsubst(@list.List([(zeros_val, zs)]), pre_tmpl)
  let post = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == [V_num(ConstInt32(zhead(input,val(nw))))] &&
        #|  star(pts(val(src),input),fp(gs,ms),h)
      ),
    ),
    ctx~,
  )
  src_close_leaf(
    "zlib_header_source",
    header_func,
    "Inline header from zlib.wasm/internal/zlib_kernel/framing.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    "Total correctness of the RFC 1950 header validator. Rejects short workspaces (< 4096 bytes) before reading memory, validates CMF/FLG and FCHECK mod 31, reports FDICT (-3) before touching DICTID bytes, and otherwise returns the 2^(CINFO+8) window size in at most 52 steps.",
    domain_vars,
    args,
    zeros_val,
    pre,
    post,
    src_header_vcs(fcheck),
  )
}

///|
fn prove_check_dict_source() -> Unit raise {
  let zeros_val = @proofutil.value_list([
    @quote.elab_term(@quote.q("V_num(ConstInt32(word(0)))")),
  ])
  let src = src_word_var("src")
  let work = src_word_var("work")
  let has = src_word_var("has")
  let m2 = src_word_var("m2")
  let input = src_bytes_var("input")
  let seed = src_bytes_var("seed")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let zs = @kernel.mk_var("zs", @kernel.type_of(zeros_val))
  let domain_vars = [src, work, has, m2, input, seed, fp]
  let ctx = domain_vars + [args, zs]
  let pre_tmpl = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == NIL && lc == APPEND(args,zs) &&
        #|  args == [
        #|    V_num(ConstInt32(src)),
        #|    V_num(ConstInt32(work)),
        #|    V_num(ConstInt32(has)),
        #|    V_num(ConstInt32(if has == word(0) { word(0) } else { word(adler32(seed)) }))
        #|  ] &&
        #|  (LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
        #|   zheader_valid(input) && has_dictionary(input) && !(LENGTH(input) < 6)) &&
        #|  star(pts(val(src),input),
        #|    star(pts(val(work)+8,serialise_i32(m2)),fp(gs,ms)),h)
      ),
    ),
    ctx~,
  )
  let pre = @kernel.vsubst(@list.List([(zeros_val, zs)]), pre_tmpl)
  let post = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == [V_num(ConstInt32(zid_result(input,seed,has)))] &&
        #|  star(pts(val(src),input),
        #|    star(
        #|      pts(val(work)+8,serialise_i32(
        #|        if zid_ok(input,seed,has) { m2 } else { word(adler_trailer(input,2)) })),
        #|      fp(gs,ms)),h)
      ),
    ),
    ctx~,
  )
  let w = @words.thm
  let id_pack = @logic.lemma_q(
    "zlib_source_id_pack",
    @quote.q(
      (
        #|∀ input : List[Word[8]],
        #|  word_add(
        #|    word_add(
        #|      word_add(
        #|        word_jshl((word_zx(EL(2,input)) : Word[32]),word(24)),
        #|        word_jshl(word_zx(EL(3,input)),word(16))),
        #|      word_jshl(word_zx(EL(4,input)),word(8))),
        #|    word_zx(EL(5,input))) == word(adler_trailer(input,2))
      ),
    ),
    seq([
      rw([
        w("word_jshl"),
        w("word_zx"),
        @equal.gsym(w("WORD_ADD")),
        w("WORD_SHL_WORD"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
        thm("adler_trailer"),
        thm("zbyte"),
      ]),
      calc(),
      rw([]),
    ]),
  )
  let id_decision = @logic.lemma_q(
    "zlib_source_id_decision",
    @quote.q(
      (
        #|∀ input : List[Word[8]], ∀ seed : List[Word[8]], ∀ has : Word[32],
        #|  (word_or(
        #|    wasm_bool(has == word(0)),
        #|    wasm_bool(
        #|      !((if has == word(0) { word(0) } else { word(adler32(seed)) }) ==
        #|        (word(adler_trailer(input,2)) : Word[32])))) == word(0)) ==
        #|  zid_ok(input,seed,has)
      ),
    ),
    seq([
      gen(),
      @logic.cases_q(@quote.q("(has : Word[32]) == word(0)")),
      arw([thm("zid_or"), thm("ztag_equal"), thm("zid_ok")]),
      @meson.meson_tac(ths([thm("ztag_equal")])),
    ]),
  )
  let load = seq([val_words_tac(), @int.asm_arith_tac])
  let prepare = seq([
    val_words_tac(),
    both([@arith.thm("ADD_CLAUSES"), id_pack, id_decision]),
  ])
  let reject = seq([
    prepare,
    take_star(),
    @logic.cases_q(@quote.q("(has : Word[32]) == word(0)")),
    arw([thm("zid_result")] + star_rules()),
  ])
  let accept = seq([
    prepare,
    both([thm("zheader_valid")]),
    @logic.split_conjs(),
    @quote.mp_at(
      thm("zwindow_word"),
      [@quote.q("EL(0,(input : List[Word[8]]))")],
    ),
    arw([@equal.gsym(thm("zbyte"))]),
    strip(),
    take_star(),
    arw([thm("zid_result"), thm("zwindow")] + star_rules()),
  ])
  src_close_leaf(
    "zlib_check_dict_source",
    check_dict_func,
    "Inline check_dict from zlib.wasm/internal/zlib_kernel/framing.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    "Total correctness of the RFC 1950 FDICT DICTID check. Unpacks the big-endian 32-bit identifier at src+2..5, publishes it to work+8 and returns -5/-6 on missing or mismatched preset dictionary, or preserves work+8 and returns the 2^(CINFO+8) window size in at most 29 steps.",
    domain_vars,
    args,
    zeros_val,
    pre,
    post,
    [load, load, load, load, reject, load, accept],
    rules=["zid_read", "zselect"] + @logic.step_rules,
  )
}

///|
fn prove_trailer_source() -> Unit raise {
  let zeros_val = @proofutil.value_list([
    @quote.elab_term(@quote.q("V_num(ConstInt32(word(0)))")),
  ])
  let src = src_word_var("src")
  let work = src_word_var("work")
  let n_arg = src_word_var("n")
  let m0 = src_word_var("m0")
  let m1 = src_word_var("m1")
  let input = src_bytes_var("input")
  let pos = src_num_var("pos")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let zs = @kernel.mk_var("zs", @kernel.type_of(zeros_val))
  let domain_vars = [src, work, n_arg, m0, m1, input, pos, fp]
  let ctx = domain_vars + [args, zs]
  let pre_tmpl = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == NIL && lc == APPEND(args,zs) &&
        #|  args == [
        #|    V_num(ConstInt32(src)),
        #|    V_num(ConstInt32(word(LENGTH(input)))),
        #|    V_num(ConstInt32(work)),
        #|    V_num(ConstInt32(n))
        #|  ] &&
        #|  (LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
        #|   pos <= LENGTH(input)) &&
        #|  star(pts(val(src),input),
        #|    star(pts(val(work),serialise_i32(m0)),
        #|      star(pts(val(work)+4,serialise_i32(m1)),
        #|        star(pts(val(work)+4092,serialise_i32(word(pos))),fp(gs,ms)))),h)
      ),
    ),
    ctx~,
  )
  let pre = @kernel.vsubst(@list.List([(zeros_val, zs)]), pre_tmpl)
  let post = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == [V_num(ConstInt32(if pos+4 <= LENGTH(input) { n } else { word(4294967295) }))] &&
        #|  star(pts(val(src),input),
        #|    star(
        #|      pts(val(work),serialise_i32(
        #|        if pos+4 <= LENGTH(input) { word(pos+4) } else { m0 })),
        #|      star(
        #|        pts(val(work)+4,serialise_i32(
        #|          if pos+4 <= LENGTH(input) { word(adler_trailer(input,pos)) } else { m1 })),
        #|        star(pts(val(work)+4092,serialise_i32(word(pos))),fp(gs,ms)))),h)
      ),
    ),
    ctx~,
  )
  let bounds = seq([
    @quote.mp_at(
      thm("zsub_lt"),
      [
        @quote.q("LENGTH((input : List[Word[8]]))"),
        @quote.q("(pos : Num)"),
        @quote.q("4"),
      ],
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_then(t => both([t]))]),
    ),
    val_words_tac(),
  ])
  let read = seq([bounds, @int.asm_arith_tac])
  let fail = seq([
    bounds,
    @logic.have_q(
      @quote.q("!((pos : Num)+4 <= LENGTH((input : List[Word[8]])))"),
      @int.asm_arith_tac,
    ),
    take_star(),
    arw(star_rules()),
    @tactics.try_tac(
      seq([
        @proofutil.exs_q([@quote.q("(NIL : List[Value])")]),
        arw([@lists.thm("APPEND")] + star_rules()),
      ]),
    ),
  ])
  let w = @words.thm
  let pack = [
    w("word_zx"),
    @equal.gsym(w("WORD_MUL")),
    @equal.gsym(w("WORD_ADD")),
    w("VAL_WORD"),
    w("DIMINDEX_32"),
    thm("adler_trailer"),
    thm("zbyte"),
    @arith.thm("ADD_CLAUSES"),
  ]
  let finish = seq([
    bounds,
    @logic.have_q(
      @quote.q("(pos : Num)+4 <= LENGTH((input : List[Word[8]]))"),
      @int.asm_arith_tac,
    ),
    take_star(),
    arw(pack + star_rules()),
    calc(),
    arw(pack + star_rules()),
  ])
  src_close_leaf(
    "zlib_trailer_source",
    trailer_func,
    "Inline trailer from zlib.wasm/internal/zlib_kernel/framing.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    "Total correctness of the RFC 1950 4-byte Adler-32 trailer reader. Reads the raw consumed cursor from work+4092, returns -1 without mutating metadata when fewer than 4 trailer bytes remain, and otherwise commits consumed length pos+4 to work+0 and the big-endian expected Adler-32 word to work+4 in at most 38 steps.",
    domain_vars,
    args,
    zeros_val,
    pre,
    post,
    [fail, read, read, read, read, finish],
    rules=["zload"] + @logic.step_rules,
  )
}

///|
fn prove_source() -> Unit raise {
  section("Source inline-WAT RFC 1950 framing kernels")
  prove_header_source()
  prove_check_dict_source()
  prove_trailer_source()
}
