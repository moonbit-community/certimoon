// Total-correctness proofs for the `#hol.wat` source inline-WAT kernels
// `inflate_raw` (`zlib.wasm/raw/inflate/inflate.wasm.mbt`) and `publish`
// (`zlib.wasm/raw/inflate/entry.mbt`), built directly from `@wasm.WasmFunc`
// without `code_of_wat` or `parse_term`.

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
fn prove_source_helpers() -> Unit raise {
  let ws_tactic = seq([
    strip(),
    @tactics.mp_tac(
      @bool.ispecl(
        @list.List([
          @kernel.mk_var("xs", @quote.elab_type(@quote.qty("List[Word[32]]"))),
          @quote.elab_term(
            @quote.q("DIV(off,4)-2+val(J)"),
            ctx=[src_num_var("off"), src_word_var("J")],
          ),
        ]),
        thm("split_at"),
      ),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([arw([]), @tactics.disch_then(t => @tactics.strip_assume_tac(t))]),
    ),
    @tactics.first_x_assum(t => {
      if @basics.is_eq(@kernel.concl(t)) &&
        @logic.head_name(@equal.rhs(@kernel.concl(t))) == "APPEND" {
        @simp.once_rewrite_tac(ths([t]))
      } else {
        @tactics.no_tac
      }
    }),
    @tactics.first_x_assum(t => {
      if @basics.is_eq(@kernel.concl(t)) &&
        @logic.head_name(@equal.lhs(@kernel.concl(t))) == "LENGTH" &&
        @kernel.concl(t) !=
        @quote.elab_term(
          @quote.q("LENGTH(xs) == 1022"),
          ctx=[
            @kernel.mk_var("xs", @quote.elab_type(@quote.qty("List[Word[32]]"))),
          ],
        ) {
        seq([
          @tactics.assume_tac(t),
          rw([@equal.gsym(t), thm("el_split"), thm("list_update_split")]),
        ])
      } else {
        @tactics.no_tac
      }
    }),
  ])
  let arr_load = @logic.lemma_q(
    "source_array_load",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ P : Word[32], ∀ xs : List[Word[32]],
        #|∀ fp : (List[Value],Num,(Num) -> Option[Word[8]]) -> Bool, ∀ J : Word[32], ∀ off : Num,
        #|  val(P)+4096 <= 4294967296 && LENGTH(xs) == 1022 && 8 <= off && MOD(off,4) == 0 &&
        #|  DIV(off,4)-2+val(J) < 1022 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(P,word_jshl(J,word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(P)+8,xs),fp(gs,ms),h)),
        #|    [Load(T_i32,NONE,2,off)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(DIV(off,4)-2+val(J),xs)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(P)+8,xs),fp(gs,ms),h)))
      ),
    ),
    seq([
      ws_tactic,
      @tactics.match_mp_tac(thm("st_arr_load")),
      asimp([thm("zscratch_address")]),
    ]),
  )
  let arr_store = @logic.lemma_q(
    "source_array_store",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ P : Word[32], ∀ xs : List[Word[32]],
        #|∀ fp : (List[Value],Num,(Num) -> Option[Word[8]]) -> Bool, ∀ J : Word[32], ∀ off : Num, ∀ x : Word[32],
        #|  val(P)+4096 <= 4294967296 && LENGTH(xs) == 1022 && 8 <= off && MOD(off,4) == 0 &&
        #|  DIV(off,4)-2+val(J) < 1022 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(P,word_jshl(J,word(2))))),V_num(ConstInt32(x))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(P)+8,xs),fp(gs,ms),h)),
        #|    [Store(T_i32,NONE,2,off)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(P)+8,list_update(xs,DIV(off,4)-2+val(J),x)),fp(gs,ms),h)))
      ),
    ),
    seq([
      ws_tactic,
      @tactics.match_mp_tac(thm("st_arr_store")),
      asimp([thm("zscratch_address")]),
    ]),
  )
  let hprop_ty = @quote.elab_type(@quote.qty("((Num) -> Option[Word[8]]) -> Bool"))
  let parts = ["a", "b", "c", "d"].map(n => @kernel.mk_var(n, hprop_ty))
  let gs = src_value_var("gs")
  let ms = src_num_var("ms")
  let fp_v = src_frame_var()
  let nested_fp = @proofutil.region_parts_term(gs, ms, parts, fp_v)
  let focus = @equal.once_depth_conv(@logic.focus_region(4))
  let pull = @equal.once_depth_conv(t => {
    guard @logic.args_of(t, "star", 2) is Some([a, rest]) &&
      @logic.head_name(a) == "arr" else {
      raise Failure("scratch")
    }
    let mut dest = rest
    let above = []
    for _ in 0..<4 {
      let pair = @basics.strip_comb(dest).1.to_array()
      above.push(pair[0])
      dest = pair[1]
    }
    above.push(a)
    for j = 4; j >= 0; j = j - 1 {
      dest = @basics.list_mk_icomb("star", @list.List([above[j], dest]))
    }
    @equal.sym(focus(dest))
  })
  for (name, base, store) in [
    ("source_ws_load", arr_load, false),
    ("source_ws_store", arr_store, true),
  ] {
    let base_args = [
        src_value_var("v"),
        src_value_var("l"),
        src_word_var("P"),
        @kernel.mk_var("xs", @quote.elab_type(@quote.qty("List[Word[32]]"))),
        nested_fp,
        src_word_var("J"),
        src_num_var("off"),
      ] +
      (if store { [src_word_var("x")] } else { [] })
    let step = @equal.beta_rule(@bool.ispecl(@list.List(base_args), base))
    let step = @equal.conv_rule(
      @equal.rand_conv(
        @equal.thenc(@equal.rator_conv(pull), @equal.rand_conv(pull)),
      ),
      step,
    )
    @logic.record(
      name,
      @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(step)),
    )
    if !store {
      for (cname, c_q) in [
        ("source_ws_const_1", @quote.q("val((word(1) : Word[32])) == 1")),
        ("source_ws_const_256", @quote.q("val((word(256) : Word[32])) == 256")),
      ] {
        let val_eq = @tactics.prove(
          @quote.elab_term(c_q),
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            calc(),
            rw([]),
          ]),
        )
        let j_word = @kernel.rand(@equal.lhs(@kernel.concl(val_eq)))
        let fixed = @bool.spec(j_word, @bool.gen(src_word_var("J"), step))
        @logic.record(
          cname,
          @bool.gen_all(
            @simp.rewrite_rule(ths([val_eq, @class.thm("ETA_AX")]))(fixed),
          ),
        )
      }
    }
  }
  let _ = @logic.lemma_q(
    "source_half_mul",
    @quote.q(
      (
        #|∀ x : Word[8], ∀ y : Word[8],
        #|  word_add((word_zx(x) : Word[32]),word_mul(word(256),word_zx(y))) ==
        #|    word(val(x)+256*val(y))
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
  let _ = @logic.lemma_q(
    "source_cl_index",
    @quote.q(
      (
        #|∀ k : Num, k < 19 →
        #|  zpick(
        #|    word_add((word(k) : Word[32]),word(16)),
        #|    zpick(
        #|      word(0),
        #|      zpick(
        #|        word_add(word_jushr((word(k) : Word[32]),word(1)),word(6)),
        #|        word_sub(word(9),word_jushr((word(k) : Word[32]),word(1))),
        #|        word_and((word(k) : Word[32]),word(1)) == word(0)),
        #|      (word(k) : Word[32]) == word(3)),
        #|    word_ult((word(k) : Word[32]),word(3))) == word(cl_formula(k))
      ),
    ),
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("zpick"), thm("cl_formula")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc(),
      rw([]),
    ]),
  )
  let _ = @logic.lemma_q(
    "source_run_select",
    @quote.q(
      (
        #|∀ j : Num, j < 19 →
        #|  (∀ lens : List[Num],
        #|    zpick((word(0) : Word[32]),zpick(word(2),zpick(word(3),word(7),(word(j) : Word[32]) == word(17)),(word(j) : Word[32]) == word(16)),word_ult((word(j) : Word[32]),word(16))) == word(zrun_bits(j)) &&
        #|    zpick((word(1) : Word[32]),zpick(word(11),word(3),(word(j) : Word[32]) == word(18)),word_ult((word(j) : Word[32]),word(16))) == word(zrun_base(j)) &&
        #|    zpick((word(j) : Word[32]),zpick(word(zprev(lens)),word(0),(word(j) : Word[32]) == word(16)),word_ult((word(j) : Word[32]),word(16))) == word(zrun_value(lens,j)) &&
        #|    zrun_bits(j) <= 7 && 1 <= zrun_base(j) && zrun_base(j)+EXP(2,zrun_bits(j)) <= 139)
      ),
    ),
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw(["zrun_bits", "zrun_base", "zrun_value", "zpick"].map(thm)),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc(),
      rw([]),
    ]),
  )
  let _ = @logic.lemma_q(
    "source_lit_threshold",
    @quote.q(
      (
        #|∀ d : Num, d < 10 →
        #|  zpick(
        #|    (word(0) : Word[32]),
        #|    zpick(word(24),zpick(word(200),word(512),(word(d) : Word[32]) == word(8)),(word(d) : Word[32]) == word(7)),
        #|    word_ult((word(d) : Word[32]),word(7))) == word(zlit_limit(d)) &&
        #|  zlit_limit(d) <= 512
      ),
    ),
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("zpick"), thm("zlit_limit")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc(),
      rw([]),
    ]),
  )
  let len_words = @logic.lemma_q(
    "source_length_words",
    @quote.q(
      (
        #|∀ i : Num, i < 29 →
        #|  zpick((word(0) : Word[32]),zpick(word(0),word_sub(word_jushr((word(i) : Word[32]),word(2)),word(1)),word_ult((word(i) : Word[32]),word(8))),(word(i) : Word[32]) == word(28)) == word(SND(length_formula(i))) &&
        #|  zpick(
        #|    (word(258) : Word[32]),
        #|    word_add(
        #|      word(3),
        #|      zpick(
        #|        (word(i) : Word[32]),
        #|        word_jshl(
        #|          word_add(word_and((word(i) : Word[32]),word(3)),word(4)),
        #|          zpick(word(0),zpick(word(0),word_sub(word_jushr((word(i) : Word[32]),word(2)),word(1)),word_ult((word(i) : Word[32]),word(8))),(word(i) : Word[32]) == word(28))),
        #|        word_ult((word(i) : Word[32]),word(8)))),
        #|    (word(i) : Word[32]) == word(28)) == word(FST(length_formula(i))) &&
        #|  SND(length_formula(i)) <= 13 && 1 <= FST(length_formula(i)) &&
        #|  FST(length_formula(i)) + EXP(2,SND(length_formula(i))) <= 259
      ),
    ),
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("zpick"), thm("length_formula")]),
      @tactics.repeat_tac(
        @tactics.changed_tac(
          seq([
            @tactics.conv_tac(@words.word_reduce_conv),
            calc(),
            rw([@pair.thm("FST"), @pair.thm("SND")]),
          ]),
        ),
      ),
    ]),
  )
  let _ = @logic.lemma_q(
    "source_length_field",
    @quote.q(
      (
        #|∀ i : Num, i < 29 →
        #|  zpick((word(0) : Word[32]),zpick(word(0),word_sub(word_jushr((word(i) : Word[32]),word(2)),word(1)),word_ult((word(i) : Word[32]),word(8))),(word(i) : Word[32]) == word(28)) == word(EL(i,len_extra)) &&
        #|  zpick(
        #|    (word(258) : Word[32]),
        #|    word_add(
        #|      word(3),
        #|      zpick(
        #|        (word(i) : Word[32]),
        #|        word_jshl(
        #|          word_add(word_and((word(i) : Word[32]),word(3)),word(4)),
        #|          zpick(word(0),zpick(word(0),word_sub(word_jushr((word(i) : Word[32]),word(2)),word(1)),word_ult((word(i) : Word[32]),word(8))),(word(i) : Word[32]) == word(28))),
        #|        word_ult((word(i) : Word[32]),word(8)))),
        #|    (word(i) : Word[32]) == word(28)) == word(EL(i,len_base)) &&
        #|  EL(i,len_extra) <= 13 && 1 <= EL(i,len_base) &&
        #|  EL(i,len_base) + EXP(2,EL(i,len_extra)) <= 259
      ),
    ),
    seq([
      gen(),
      @tactics.disch_tac,
      @tactics.mp_tac(@bool.spec(src_num_var("i"), len_words)),
      asimp([
        thm("length_formula_correct"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
    ]),
  )
  let dist_words = @logic.lemma_q(
    "source_distance_words",
    @quote.q(
      (
        #|∀ i : Num, i < 30 →
        #|  zpick((word(0) : Word[32]),word_sub(word_jushr((word(i) : Word[32]),word(1)),word(1)),word_ult((word(i) : Word[32]),word(4))) == word(SND(distance_formula(i))) &&
        #|  word_add(
        #|    (word(1) : Word[32]),
        #|    zpick(
        #|      (word(i) : Word[32]),
        #|      word_jshl(
        #|        word_add(word_and((word(i) : Word[32]),word(1)),word(2)),
        #|        zpick(word(0),word_sub(word_jushr((word(i) : Word[32]),word(1)),word(1)),word_ult((word(i) : Word[32]),word(4)))),
        #|      word_ult((word(i) : Word[32]),word(4)))) == word(FST(distance_formula(i))) &&
        #|  SND(distance_formula(i)) <= 13 && 1 <= FST(distance_formula(i)) &&
        #|  FST(distance_formula(i)) + EXP(2,SND(distance_formula(i))) <= 32769
      ),
    ),
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("zpick"), thm("distance_formula")]),
      @tactics.repeat_tac(
        @tactics.changed_tac(
          seq([
            @tactics.conv_tac(@words.word_reduce_conv),
            calc(),
            rw([@pair.thm("FST"), @pair.thm("SND")]),
          ]),
        ),
      ),
    ]),
  )
  let _ = @logic.lemma_q(
    "source_distance_field",
    @quote.q(
      (
        #|∀ i : Num, i < 30 →
        #|  zpick((word(0) : Word[32]),word_sub(word_jushr((word(i) : Word[32]),word(1)),word(1)),word_ult((word(i) : Word[32]),word(4))) == word(EL(i,dist_extra)) &&
        #|  word_add(
        #|    (word(1) : Word[32]),
        #|    zpick(
        #|      (word(i) : Word[32]),
        #|      word_jshl(
        #|        word_add(word_and((word(i) : Word[32]),word(1)),word(2)),
        #|        zpick(word(0),word_sub(word_jushr((word(i) : Word[32]),word(1)),word(1)),word_ult((word(i) : Word[32]),word(4)))),
        #|      word_ult((word(i) : Word[32]),word(4)))) == word(EL(i,dist_base)) &&
        #|  EL(i,dist_extra) <= 13 && 1 <= EL(i,dist_base) &&
        #|  EL(i,dist_base) + EXP(2,EL(i,dist_extra)) <= 32769
      ),
    ),
    seq([
      gen(),
      @tactics.disch_tac,
      @tactics.mp_tac(@bool.spec(src_num_var("i"), dist_words)),
      asimp([
        thm("distance_formula_correct"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
    ]),
  )
  let _ = @logic.lemma_q(
    "source_skip_bit",
    @quote.q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ b : Num, ∀ xs : List[Num], ∀ d : Num, ∀ c : Num,
        #|  d < 9 && c < EXP(2,d) && first(xs,d+1)+count(xs,d+1) == 0 && 1 <= b && b <= 31 && p+b <= 8*LENGTH(input) →
        #|  stream_bit(input,p)+2*c < EXP(2,d+1) &&
        #|  first(xs,d+1+1) == 0 &&
        #|  zsearch(input,p,xs,d,c) == zsearch(input,p+1,xs,d+1,stream_bit(input,p)+2*c) &&
        #|  word_add(word_jshl((word(c) : Word[32]),word(1)),word_and((word(le_bits(input,p,b)) : Word[32]),word(1))) == word(stream_bit(input,p)+2*c) &&
        #|  word_jushr((word(le_bits(input,p,b)) : Word[32]),word(1)) == word(le_bits(input,p+1,b-1))
      ),
    ),
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      skip_bit_facts(),
      arw([
        thm("zfirst_next"),
        @equal.gsym(@words.thm("WORD_ADD")),
        @logic.lemma_q(
          "source_exp2_1",
          @quote.q("EXP(2,1) == 2"),
          seq([calc(), rw([])]),
        ),
        @int.arith_rule(
          @quote.elab_term(@quote.q("∀ x : Num, ∀ c : Num, 2*c+x == x+2*c")),
        ),
        @int.arith_rule(@quote.elab_term(@quote.q("∀ x : Num, !(x < 0)"))),
      ]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn prove_publish_source() -> Unit raise {
  let code = publish_func.code_term()
  let named = @logic.program_term(
    "publish_source_code",
    code,
    doc="Inline publish from zlib.wasm/raw/inflate/entry.mbt, encoded structurally from `@wasm.WasmFunc`.",
  )
  let env = src_module_env()
  let inst = env[3]
  let sig = publish_func.signature_term()
  let locals = publish_func.locals_term()
  src_define_body(
    "publish_source_native",
    [inst],
    @proofutil.app("Func_native", [inst, sig, locals, named]),
  )
  let zeros_val = @proofutil.value_list([])
  let zeros = @logic.lemma_term(
    "publish_source_zeros",
    @basics.mk_eq(
      @proofutil.app("n_zeros", [locals]),
      @proofutil.app("SOME", [zeros_val]),
    ),
    @proofutil.zeros_tac(),
  )
  let work = src_word_var("work")
  let n_arg = src_word_var("n")
  let m0 = src_word_var("m0")
  let consumed = src_word_var("consumed")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let zs = @kernel.mk_var("zs", @kernel.type_of(zeros_val))
  let ctx = [work, n_arg, m0, consumed, fp, args, zs]
  let pre_tmpl = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == NIL && lc == APPEND(args,zs) &&
        #|  args == [V_num(ConstInt32(work)),V_num(ConstInt32(n))] &&
        #|  val(work)+4096 <= 4294967296 &&
        #|  star(pts(val(work),serialise_i32(m0)),
        #|    star(pts(val(work)+4092,serialise_i32(consumed)),fp(gs,ms)),h)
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
        #|  vs == [V_num(ConstInt32(n))] &&
        #|  star(pts(val(work),serialise_i32(consumed)),
        #|    star(pts(val(work)+4092,serialise_i32(consumed)),fp(gs,ms)),h)
      ),
    ),
    ctx~,
  )
  let rp = src_assertion("rp")
  let labels_rp = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let safe_goal = src_all(
    env + [rp, work, n_arg, m0, consumed, fp, args],
    @proofutil.app("sl_triple_g", env + [rp, pre, code, post, labels_rp]),
  )
  let safe = @bool.spec_all(
    @logic.sym_prove_term(
      "publish_source_body",
      safe_goal,
      [],
      [],
      rws=[@lists.thm("APPEND")] + star_rules(),
      kind="lemma",
    ),
  )
  let n_step = src_num_var("n_step")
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
    [post, pre, named, post, labels_rp, @kernel.rand(@kernel.concl(closed))],
  )
  let unfold = @simp.pure_once_rewrite_conv(ths([thm("publish_source_code")]))
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(beta(), named_total)
  let root = @bool.genl(
    @list.List(rest + [work, n_arg, m0, consumed, fp, args]),
    @bool.conj(thm("publish_source_native"), @bool.conj(zeros, body)),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open publish source theorem")
  }
  @logic.record(
    "publish_source_total",
    root,
    kind="theorem",
    doc="The two i32 arguments are the workspace pointer and return count. Copying the private consumed cursor at work+4092 into the public metadata slot at work+0 terminates in 5 steps and returns n.",
  )
}

///|
fn prove_inflate_raw_source() -> Unit raise {
  let code = inflate_raw_func.code_term()
  let named = @logic.program_term(
    "inflate_raw_source_code",
    code,
    doc="Inline inflate_raw from zlib.wasm/raw/inflate/inflate.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
  )
  let env = src_module_env()
  let inst = env[3]
  let sig = inflate_raw_func.signature_term()
  let locals = inflate_raw_func.locals_term()
  src_define_body(
    "inflate_raw_source_native",
    [inst],
    @proofutil.app("Func_native", [inst, sig, locals, named]),
  )
  let zeros_val = @proofutil.value_list(
    Array::make(21, @quote.elab_term(@quote.q("V_num(ConstInt32(word(0)))"))),
  )
  let zeros = @logic.lemma_term(
    "inflate_raw_source_zeros",
    @basics.mk_eq(
      @proofutil.app("n_zeros", [locals]),
      @proofutil.app("SOME", [zeros_val]),
    ),
    @proofutil.zeros_tac(),
  )
  let ref_th = @logic.lemma_q(
    "inflate_raw_source_refinement",
    @quote.q(
      (
        #|∀ input : List[Word[8]], ∀ buf : List[Word[8]], ∀ nw : Word[32],
        #|∀ m0 : Word[32], ∀ win : Num, ∀ origin : Num, ∀ seed : List[Word[8]],
        #|  zraw_fits(input,buf,nw,zraw(input,LENGTH(buf),val(nw),win,origin,seed)) →
        #|  (if val(nw) < 4096 {
        #|    zmember_ret(zraw(input,LENGTH(buf),val(nw),win,origin,seed)) == word(4294967292)
        #|  } else {
        #|    zreported(
        #|      finish_flate(inflate_raw_seeded(seed,SOME(LENGTH(buf)),win,input,8*origin)),
        #|      zmember_ret(zraw(input,LENGTH(buf),val(nw),win,origin,seed)),
        #|      zout(zraw(input,LENGTH(buf),val(nw),win,origin,seed)),
        #|      fcount(zraw(input,LENGTH(buf),val(nw),win,origin,seed),m0))
        #|  })
      ),
    ),
    seq([
      strip(),
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List([
          seq([
            arw(["zraw", "zmember_ret", "zkind"].map(thm)),
            calc(),
            rw([]),
          ]),
          seq([
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  src_bytes_var("input"),
                  @proofutil.app("LENGTH", [src_bytes_var("buf")]),
                  @proofutil.app("val", [src_word_var("nw")]),
                  src_bytes_var("seed"),
                  src_num_var("win"),
                  src_num_var("origin"),
                ]),
                thm("zraw_refines_spec"),
              ),
            ),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                @int.asm_arith_tac,
                @tactics.disch_then(t => rw([@equal.gsym(t)])),
              ]),
            ),
            @tactics.match_mp_tac(
              @bool.ispecl(
                @list.List([
                  src_bytes_var("input"),
                  src_bytes_var("buf"),
                  src_word_var("nw"),
                  src_word_var("m0"),
                  @proofutil.app("zraw", [
                    src_bytes_var("input"),
                    @proofutil.app("LENGTH", [src_bytes_var("buf")]),
                    @proofutil.app("val", [src_word_var("nw")]),
                    src_num_var("win"),
                    src_num_var("origin"),
                    src_bytes_var("seed"),
                  ]),
                ]),
                thm("flate_reported"),
              ),
            ),
            arw([]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let raw = prove_source_raw_inner(code)
  let zfact = @kernel.mk_var("zfact", @kernel.bool_ty)
  let true_tm = @quote.elab_term(@quote.q("true"))
  let raw_safe = @kernel.inst_rule(@list.List([(true_tm, zfact)]), raw.safe)
  let raw_term = @kernel.inst_rule(@list.List([(true_tm, zfact)]), raw.term)
  let src = src_word_var("src")
  let base = src_word_var("base")
  let shift = src_word_var("shift")
  let dst = src_word_var("dst")
  let dp = src_word_var("dp")
  let work = src_word_var("work")
  let nw = src_word_var("nw")
  let m0 = src_word_var("m0")
  let m1 = src_word_var("m1")
  let input = src_bytes_var("input")
  let buf = src_bytes_var("buf")
  let seed = src_bytes_var("seed")
  let origin = src_num_var("origin")
  let win = src_num_var("win")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let zs = @kernel.mk_var("zs", @kernel.type_of(zeros_val))
  let abi = [
    src, base, shift, dst, dp, work, nw, m0, m1, input, buf, seed, origin, win,
    fp, args,
  ]
  let ctx = abi + [zs]
  let pre_tmpl = @quote.elab_term(
    @quote.q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == NIL && lc == APPEND(args,zs) &&
        #|  args == [
        #|    V_num(ConstInt32(src)),
        #|    V_num(ConstInt32(word(origin))),
        #|    V_num(ConstInt32(word(LENGTH(input)))),
        #|    V_num(ConstInt32(base)),
        #|    V_num(ConstInt32(shift)),
        #|    V_num(ConstInt32(word(LENGTH(buf)))),
        #|    V_num(ConstInt32(dp)),
        #|    V_num(ConstInt32(word(LENGTH(seed)))),
        #|    V_num(ConstInt32(word(win))),
        #|    V_num(ConstInt32(work)),
        #|    V_num(ConstInt32(nw))
        #|  ] &&
        #|  (LENGTH(input) < 2147483648 && LENGTH(buf) < 2147483648 &&
        #|   val(src)+LENGTH(input) <= 4294967296 && val(dst)+LENGTH(buf) <= 4294967296 &&
        #|   (!(val(nw) < 4096) → val(work)+4096 <= 4294967296) &&
        #|   LENGTH(seed) < 2147483648 && val(dp)+LENGTH(seed) <= 4294967296 &&
        #|   origin <= LENGTH(input) && win <= 32768 && word_add(base,shift) == dst) &&
        #|  star(pts(val(src),input),
        #|    star(pts(val(dst),buf),
        #|      star(zmeta(nw,work,m0,m1),
        #|        star(pts(val(dp),seed),fp(gs,ms)))),h)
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
  let raw_args = @basics.strip_comb(@kernel.concl(raw_safe)).1.to_array()
  let q_raw = raw_args[4]
  let p_raw = raw_args[5]
  let ls_raw = raw_args[8]
  let labels = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let spec_ref = @bool.ispecl(
    @list.List([input, buf, nw, m0, win, origin, seed]),
    ref_th,
  )
  let ent_pre = seq([
    @logic.beta_goal(),
    rw([@lists.thm("APPEND"), thm("star_emp_l")]),
    strip(),
    subst_vars(),
    asimp([@lists.thm("APPEND"), thm("star_emp_l")]),
    @int.asm_arith_tac,
  ])
  let use_ref = seq([
    @tactics.mp_tac(spec_ref),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([arw([]), @tactics.disch_tac]),
    ),
    @tactics.first_assum(t => @tactics.accept_tac(t)),
  ])
  let ent_post = seq([
    @logic.beta_goal(),
    rw([thm("star_emp_l")]),
    strip(),
    use_ref,
  ])
  let ent_ls = seq([
    @tactics.x_gen_tac(src_num_var("i")),
    gen(),
    @tactics.struct_cases_tac(
      @bool.spec(src_num_var("i"), @nums.thm("num_CASES")),
    ),
    rw([
      @lists.thm("LENGTH"),
      @lists.thm("EL"),
      @lists.thm("HD"),
      @lists.thm("TL"),
      @arith.thm("LT_SUC"),
      @arith.thm("LT"),
      @nums.thm("NOT_SUC"),
    ]),
    @logic.beta_goal(),
    rw([thm("star_emp_l")]),
    strip(),
    use_ref,
  ])
  let safe_goal = @proofutil.app(
    "sl_triple_g",
    env + [post, pre, code, post, labels],
  )
  let safe = @tactics.prove(
    safe_goal,
    seq([
      @tactics.match_mp_tac(thm("sl_conseq_ret_g")),
      @tactics.exists_tac(q_raw),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          ent_post,
          seq([
            @tactics.match_mp_tac(thm("sl_conseq_g")),
            @tactics.exists_tac(p_raw),
            @tactics.exists_tac(q_raw),
            @tactics.exists_tac(ls_raw),
            @tactics.thenl(
              @tactics.repeat_tac(@tactics.conj_tac),
              @list.List([
                ent_pre,
                @tactics.accept_tac(raw_safe),
                ent_post,
                rw([@lists.thm("LENGTH")]),
                ent_ls,
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let term = term_pre(raw_term, pre, ent_pre)
  let total = @logic.total_g(safe, term)
  let no_calls = src_no_calls()
  let n_step = src_num_var("n")
  let rest = env[1:].to_owned()
  let empty = @tactics.prove(
    src_all([n_step], @proofutil.app("specs_ok", [n_step, no_calls] + rest)),
    rw([thm("specs_ok")]),
  )
  let specialized = @kernel.inst_rule(@list.List([(no_calls, env[0])]), total)
  let closed = @bool.prove_hyp(empty, specialized)
  let goal = @proofutil.app(
    "sl_total_g",
    [no_calls] +
    rest +
    [post, pre, named, post, labels, @kernel.rand(@kernel.concl(closed))],
  )
  let unfold = @simp.pure_once_rewrite_conv(
    ths([thm("inflate_raw_source_code")]),
  )
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(beta(), named_total)
  let root = @bool.genl(
    @list.List(rest + abi),
    @bool.conj(thm("inflate_raw_source_native"), @bool.conj(zeros, body)),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open inflate_raw source theorem")
  }
  @logic.record(
    "inflate_raw_source_total",
    root,
    kind="theorem",
    doc="Total correctness of the 11-parameter inline-WAT inflate_raw kernel over arbitrary source subranges, destination offsets, preset dictionaries, window limits up to 32 KiB, and workspace sizes.",
  )
}

///|
fn prove_source() -> Unit raise {
  section("Source inline-WAT kernels")
  prove_source_helpers()
  prove_publish_source()
  prove_inflate_raw_source()
}
