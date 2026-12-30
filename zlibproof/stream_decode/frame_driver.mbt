// Stage 3B (part 2): Export-14 call lifts, pure HOL Zlib/Gzip framing bridges,
// and unconditional streaming chunk-invariance theorems:
//   - `zlib_stream_decode_total` (RFC 1950 + FDICT resumable handshake + CINFO window)
//   - `gzip_stream_decode_total` (RFC 1952 incremental headers + CRC32 + ISIZE + exact member boundary)

///|
fn sd_framed_call_defs() -> Unit raise {
  let state = "(state : \{bs})"
  let dopt = "(dopt : Option[\{bs}])"
  let chunk = "(chunk : \{bs})"
  let size = "(size : Num)"
  let final_ = "(last : Bool)"
  let post = "(post : \{sd_cont})"
  let allocations = sd_borrowed
    .map(pair => sd_allocation(pair.0, pair.1))
    .join(" && ")
  let slices = "val(i)+val(n) <= LENGTH(input) && val(off)+val(cap) <= LENGTH(dst0) && val(eof) <= 1"
  let ready = "\{sd_established} && \{allocations} && region_image(\{sd_buffers("state","dst0")},outside,\{sd_memory}) && "
  let args = values(sd_regs)
  let run = "sd_execution(16,fs,inst,s,f,j,outside,vs0,\{args},"
  let result = "(status : Word[32]) => (rs : \{regions}) => "
  let out = "APPEND(take(val(off),dst0),APPEND(y,drop(val(off)+LENGTH(y),dst0)))"
  let payload = "∃ next : \{bs}, ∃ x : \{bs}, ∃ y : \{bs}, post(val(status),next,x,y) && " +
    "sd_at(next,0) == LENGTH(x) && sd_at(next,4) == LENGTH(y) && LENGTH(x) <= val(n) && x == take(LENGTH(x),chunk) && LENGTH(y) <= val(cap) && " +
    "LENGTH(next) == LENGTH(state) && rs == \{sd_buffers("next",out)}"
  let pick_z = "chunk == take(val(n),drop(val(i),input)) && size == val(cap) && (last == (val(eof) == 1)) && " +
    "((has == word(0)) == (dopt == NONE)) && (∀ d : \{bs}, dopt == SOME(d) → data == d)"
  let pick_g = "chunk == take(val(n),drop(val(i),input)) && size == val(cap) && (last == (val(eof) == 1)) && " +
    "8192 <= LENGTH(crc) && crc_table_ok(take(8192,crc))"
  let other_bufs = sd_borrowed[1:]
    .to_owned()
    .map(pair => "∀ \{pair.1} : \{bs}, ")
    .join("")
  def(
    "sd_zcall",
    "sd_zcall(\{state},\{dopt},\{chunk},\{size},\{final_},\{post}) == (" +
    sd_env +
    sd_registers +
    other_bufs +
    ready +
    slices +
    " && " +
    pick_z +
    " → (∃ b : Num, " +
    run +
    result +
    payload +
    ",b)))",
    doc="Universal Zlib export-14 call contract across arbitrary disjoint placements and slices, linking `(has, data)` to `dopt : Option[List[Byte]]`.",
  )
  def(
    "sd_gcall",
    "sd_gcall(\{state},\{chunk},\{size},\{final_},\{post}) == (" +
    sd_env +
    sd_registers +
    other_bufs +
    ready +
    slices +
    " && " +
    pick_g +
    " → (∃ b : Num, " +
    run +
    result +
    payload +
    ",b)))",
    doc="Universal Gzip export-14 call contract across arbitrary disjoint placements and slices with a valid 8 KiB CRC32 table.",
  )

  // Normalized option/EOF helpers so lifted step theorems depend only on (state, dopt, chunk, size, last).
  def("sd_eof_w", "sd_eof_w((last : Bool)) == (if last { (word(1) : Word[32]) } else { word(0) })")
  let opt_has_eq = @recursion.new_recursive_definition(@ind_types.thm("option_RECURSION"))(
    tm("(sd_opt_has : (Option[\{bs}]) -> Word[32])(NONE) == word(0) && sd_opt_has(SOME((d : \{bs}))) == word(1)"),
  )
  @logic.record("sd_opt_has", opt_has_eq, kind="definition")
  let opt_data_eq = @recursion.new_recursive_definition(@ind_types.thm("option_RECURSION"))(
    tm("(sd_opt_data : (Option[\{bs}]) -> \{bs})(NONE) == NIL && sd_opt_data(SOME((d : \{bs}))) == d"),
  )
  @logic.record("sd_opt_data", opt_data_eq, kind="definition")
  let xs_eof = "sd_write(\{sd_cleared(state)},20,sd_eof_w(last))"
  let clen = "(word(LENGTH(chunk)) : Word[32])"
  def(
    "sd_zlib_hdr_step",
    "sd_zlib_hdr_step(\{state},\{dopt},\{chunk},\{final_}) == " +
    "sd_zlib_hdr_out(\{xs_eof},chunk,word(0),\{clen},sd_opt_data(dopt),sd_opt_has(dopt),sd_eof_w(last))",
  )
  def(
    "sd_gzip_hdr_step",
    "sd_gzip_hdr_step(\{state},\{chunk},\{final_}) == " +
    "sd_gzip_hdr_out(\{xs_eof},chunk,word(0),\{clen},sd_eof_w(last))",
  )
  def(
    "sd_zlib_trl_step",
    "sd_zlib_trl_step(\{state},\{chunk},\{final_}) == " +
    "sd_trailer_zlib_out(\{xs_eof},chunk,word(0),\{clen},sd_eof_w(last))",
  )
  def(
    "sd_gzip_trl_step",
    "sd_gzip_trl_step(\{state},\{chunk},\{final_}) == " +
    "sd_trailer_gzip_out(\{xs_eof},chunk,word(0),\{clen},sd_eof_w(last))",
  )
}

///|
fn sd_collect_writes(t : @kernel.Term, out : Array[@kernel.Term]) -> Unit raise {
  if @kernel.is_comb(t) {
    let (f, a) = @kernel.dest_comb(t)
    sd_collect_writes(f, out)
    sd_collect_writes(a, out)
    let (hd, args) = @basics.strip_comb(t)
    let arr = args.to_array()
    if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "sd_write" && arr.length() == 3 {
      if !out.iter().any(u => @basics.aconv(u, t)) {
        out.push(t)
      }
    }
  } else if @kernel.is_abs(t) {
    sd_collect_writes(@kernel.dest_abs(t).1, out)
  }
}

///|
fn sd_find_at_write(
  t : @kernel.Term,
) -> (@kernel.Term, @kernel.Term, @kernel.Term, @kernel.Term)? raise {
  let (hd, args) = @basics.strip_comb(t)
  let arr = args.to_array()
  if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "sd_at" && arr.length() == 2 {
    let (hd2, args2) = @basics.strip_comb(arr[0])
    let arr2 = args2.to_array()
    if @kernel.is_const(hd2) && @kernel.dest_const(hd2).0 == "sd_write" && arr2.length() == 3 {
      return Some((arr2[0], arr2[1], arr2[2], arr[1]))
    }
  }
  if @kernel.is_comb(t) {
    let (f, a) = @kernel.dest_comb(t)
    match sd_find_at_write(f) {
      Some(r) => Some(r)
      None => sd_find_at_write(a)
    }
  } else if @kernel.is_abs(t) {
    sd_find_at_write(@kernel.dest_abs(t).1)
  } else {
    None
  }
}

///|
fn sd_is_num_atom(t : @kernel.Term, num_ty : @kernel.HolType) -> Bool raise {
  let h = @logic.head_name(t)
  if h == "<=" || h == "<" || h == ">=" || h == ">" {
    true
  } else if h == "=" {
    @kernel.type_of(@equal.lhs(t)) == num_ty
  } else if h == "~" {
    sd_is_num_atom(@kernel.rand(t), num_ty)
  } else {
    false
  }
}

///|
fn sd_num_arith() -> @tactics.Tactic {
  g => {
    let num_ty = @kernel.type_of(tm("0"))
    let clean = @tactics.repeat_tac(
      @tactics.first_x_assum(u => {
        if !sd_is_num_atom(@kernel.concl(u), num_ty) {
          @tactics.all_tac
        } else {
          @tactics.no_tac
        }
      }),
    )
    seq([clean, @int.asm_arith_tac])(g)
  }
}

///|
fn sd_writes_tac() -> @tactics.Tactic {
  let na = sd_num_arith()
  let len_step : @tactics.Tactic = g => {
    let writes : Array[@kernel.Term] = []
    sd_collect_writes(g.1, writes)
    let known : Array[@kernel.Term] = []
    for pair in g.0 {
      let c = @kernel.concl(pair.1)
      if @basics.is_eq(c) {
        let l = @equal.lhs(c)
        if @logic.head_name(l) == "LENGTH" {
          known.push(@kernel.rand(l))
        }
      }
    }
    let tacs : Array[@tactics.Tactic] = []
    for w in writes {
      if !known.iter().any(k => @basics.aconv(k, w)) {
        let args = @basics.strip_comb(w).1
        tacs.push(
          @tactics.try_tac(
            seq([
              @tactics.mp_tac(@bool.ispecl(args, thm("sd_write_len"))),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([
                  na,
                  @tactics.disch_then(u => {
                    seq([
                      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))),
                      rw([u]),
                      @tactics.assume_tac(u),
                    ])
                  }),
                ]),
              ),
            ]),
          ),
        )
      }
    }
    seq(tacs)(g)
  }
  let at_step : @tactics.Tactic = g => {
    match sd_find_at_write(g.1) {
      None => @tactics.no_tac(g)
      Some((buf, i, x, j)) =>
        if @basics.aconv(i, j) {
          seq([
            @tactics.mp_tac(@bool.ispecl(@list.List([buf, i, x]), thm("sd_write_view"))),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                na,
                @tactics.disch_then(u => rw([@bool.conjunct2(u)])),
              ]),
            ),
          ])(g)
        } else {
          seq([
            @tactics.mp_tac(@bool.ispecl(@list.List([buf, i, x, j]), thm("sd_write_other32"))),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                na,
                @tactics.disch_then(u => rw([u])),
              ]),
            ),
          ])(g)
        }
    }
  }
  seq([@tactics.repeat_tac(seq([len_step, at_step])), len_step])
}

///|
/// Slice-invariance and output-length/cell properties for the pure framed
/// header/trailer/post-raw transition functions.
fn sd_framed_slice_invariance() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let w = @words.thm
  let xs = sd_xs
  let input = "(input : \{bs})"
  let ys = "(ys : \{bs})"
  let wi = word("i")
  let wn = word("n")
  let has = word("has")
  let eof = word("eof")
  let dopt = "(dopt : Option[\{bs}])"
  let chunk = "take(val(\{wn}),drop(val(\{wi}),\{input}))"
  let clen = "(word(LENGTH(\{chunk})) : Word[32])"

  let _ = lemma(
    "sd_write_len",
    "∀ xs : \{bs}, ∀ i : Num, ∀ x : Word[32], i+4 <= LENGTH(xs) → LENGTH(sd_write(xs,i,x)) == LENGTH(xs)",
    seq([strip, sd_fact("sd_write_view", [xs, "(i : Num)", word("x")], arw([]))]),
  )

  // Basic slice lemmas
  let _ = lemma(
    "sd_dst_nil",
    "∀ dst0 : \{bs}, ∀ off : Word[32], APPEND(take(val(off),dst0),APPEND(NIL,drop(val(off)+LENGTH((NIL : \{bs})),dst0))) == dst0",
    rw([l("APPEND"), l("LENGTH"), a("ADD_CLAUSES"), thm("bulk_join")]),
  )
  let _ = lemma(
    "sd_eof_eq",
    "∀ eof : Word[32], ∀ last : Bool, val(eof) <= 1 && (last == (val(eof) == 1)) → eof == sd_eof_w(last)",
    seq([
      gen,
      @class.bool_cases_tac(tm("(last : Bool)")),
      rw([thm("sd_eof_w"), @equal.gsym(w("VAL_EQ")), w("VAL_WORD_0"), w("VAL_WORD_1")]),
      strip,
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_chunk_len_eq",
    "∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], " +
    "LENGTH(input) < 2147483648 && val(i)+val(n) <= LENGTH(input) → " +
    "LENGTH(\{chunk}) == val(n) && val((word(LENGTH(\{chunk})) : Word[32])) == val(n) && (word(LENGTH(\{chunk})) : Word[32]) == n",
    seq([
      strip,
      @logic.have("val(\{wn}) <= LENGTH(drop(val(\{wi}),\{input}))", seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
      sd_fact("length_take", ["drop(val(\{wi}),\{input})", "val(\{wn})"], arw([])),
      arw([w("WORD_VAL")]),
    ]),
  )
  let _ = lemma(
    "sd_take_take_le",
    "∀ a : Num, ∀ b : Num, ∀ xs : \{bs}, a <= b → take(a,take(b,xs)) == take(a,xs)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([@wasm.thm("take")]),
        seq([
          @tactics.x_gen_tac(tm("(b : Num)")),
          @tactics.x_gen_tac(tm("(xs : \{bs})")),
          @tactics.struct_cases_tac(@bool.ispec(tm("(b : Num)"), @ind_types.cases("num"))),
          rw([arith("∀ m : Num, !(SUC(m) <= 0)")]),
          @tactics.struct_cases_tac(@bool.ispec(tm("(xs : \{bs})"), @ind_types.cases("list"))),
          rw([@wasm.thm("take"), l("CONS_11")]),
          strip,
          @tactics.first_x_assum(@tactics.match_mp_tac),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_slice_sub",
    "∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ a : Num, ∀ b : Num, " +
    "val(i)+val(n) <= LENGTH(input) && a+b <= val(n) → " +
    "take(b,drop(val(i)+a,input)) == take(b,drop(a,\{chunk}))",
    seq([
      strip,
      @logic.have("(a : Num) <= val(\{wn}) && (b : Num) <= val(n)-a", @int.asm_arith_tac),
      @logic.split_conjs(),
      sd_fact("sd_drop_take", ["(a : Num)", "val(\{wn})", "drop(val(\{wi}),\{input})"], arw([])),
      arw([thm("sd_drop_add")]),
      sd_fact("sd_take_take_le", ["(b : Num)", "val(\{wn})-(a : Num)", "drop(val(\{wi})+(a : Num),\{input})"], arw([])),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_slice_el",
    "∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ k : Num, " +
    "val(i)+val(n) <= LENGTH(input) && k < val(n) → " +
    "EL(val(i)+k,input) == EL(k,\{chunk})",
    seq([
      strip,
      @logic.have("val(\{wi}) <= LENGTH(\{input}) && (k : Num) < LENGTH(drop(val(\{wi}),\{input}))", seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
      @logic.split_conjs(),
      sd_fact("el_take", ["drop(val(\{wi}),\{input})", "val(\{wn})", "(k : Num)"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
      sd_fact("el_drop", [input, "val(\{wi})", "(k : Num)"], @int.asm_arith_tac),
      arw([]),
    ]),
  )

  // 1. Trailer slice invariance + length/cell bounds (Zlib & Gzip)
  let _ = lemma(
    "sd_trailer_zlib_slice",
    "∀ xs : \{bs}, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ eof : Word[32], " +
    "LENGTH(input) < 2147483648 && val(i)+val(n) <= LENGTH(input) && sd_at(xs,0) <= val(n) → " +
    "sd_trailer_zlib_out(xs,input,i,n,eof) == sd_trailer_zlib_out(xs,\{chunk},word(0),\{clen},eof)",
    seq([
      strip,
      sd_fact("sd_chunk_len_eq", [input, wi, wn], arw([])),
      rw([thm("sd_trailer_zlib_out"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
      arw([]),
      @logic.have(
        "sd_at(\{xs},0)+(if 4-sd_at(xs,124) <= val(\{wn})-sd_at(xs,0) { 4-sd_at(xs,124) } else { val(n)-sd_at(xs,0) }) <= val(n)",
        seq([@class.cond_cases_tac, @int.asm_arith_tac]),
      ),
      sd_fact(
        "sd_slice_sub",
        [
          input,
          wi,
          wn,
          "sd_at(\{xs},0)",
          "(if 4-sd_at(\{xs},124) <= val(\{wn})-sd_at(xs,0) { 4-sd_at(xs,124) } else { val(n)-sd_at(xs,0) })",
        ],
        arw([]),
      ),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_trailer_gzip_slice",
    "∀ xs : \{bs}, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ eof : Word[32], " +
    "LENGTH(input) < 2147483648 && val(i)+val(n) <= LENGTH(input) && sd_at(xs,0) <= val(n) → " +
    "sd_trailer_gzip_out(xs,input,i,n,eof) == sd_trailer_gzip_out(xs,\{chunk},word(0),\{clen},eof)",
    seq([
      strip,
      sd_fact("sd_chunk_len_eq", [input, wi, wn], arw([])),
      rw([thm("sd_trailer_gzip_out"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
      arw([]),
      @logic.have(
        "sd_at(\{xs},0)+(if 8-sd_at(xs,124) <= val(\{wn})-sd_at(xs,0) { 8-sd_at(xs,124) } else { val(n)-sd_at(xs,0) }) <= val(n)",
        seq([@class.cond_cases_tac, @int.asm_arith_tac]),
      ),
      sd_fact(
        "sd_slice_sub",
        [
          input,
          wi,
          wn,
          "sd_at(\{xs},0)",
          "(if 8-sd_at(\{xs},124) <= val(\{wn})-sd_at(xs,0) { 8-sd_at(xs,124) } else { val(n)-sd_at(xs,0) })",
        ],
        arw([]),
      ),
      arw([]),
    ]),
  )

  // Length + offset 0 + offset 4 preservation for sd_trailer_{zlib,gzip}_out
  for is_zlib in [true, false] {
    let tag = if is_zlib { "zlib" } else { "gzip" }
    let lim = if is_zlib { 4 } else { 8 }
    let trl_fn = "sd_trailer_\{tag}_out"
    let out_t = "\{trl_fn}(\{xs},\{input},\{wi},\{wn},\{eof})"
    let _ = lemma(
      "sd_trailer_\{tag}_shape",
      "∀ xs : \{bs}, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ eof : Word[32], " +
      "140 <= LENGTH(xs) && sd_at(xs,0) <= val(n) && val(n) < 2147483648 → " +
      "LENGTH(SND(\{out_t})) == LENGTH(xs) && sd_at(SND(\{out_t}),0) <= val(n) && sd_at(SND(\{out_t}),4) == sd_at(xs,4)",
      seq([
        strip,
        rw([thm(trl_fn)]),
        @logic.have(
          "sd_at(\{xs},0)+(if \{lim}-sd_at(xs,124) <= val(\{wn})-sd_at(xs,0) { \{lim}-sd_at(xs,124) } else { val(n)-sd_at(xs,0) }) <= val(n)",
          seq([@class.cond_cases_tac, @int.asm_arith_tac]),
        ),
        @logic.have(
          "val((word(sd_at(\{xs},0)+(if \{lim}-sd_at(xs,124) <= val(\{wn})-sd_at(xs,0) { \{lim}-sd_at(xs,124) } else { val(n)-sd_at(xs,0) })) : Word[32])) == sd_at(xs,0)+(if \{lim}-sd_at(xs,124) <= val(n)-sd_at(xs,0) { \{lim}-sd_at(xs,124) } else { val(n)-sd_at(xs,0) })",
          seq([@tactics.match_mp_tac(thm("zval")), @int.asm_arith_tac]),
        ),
        @tactics.repeat_tac(@class.cond_cases_tac),
        rw([@pair.thm("SND")]),
        sd_writes_tac(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    )
  }

  // 2. Zlib header slice & option invariance + shape
  let _ = lemma(
    "sd_zh_14_opt",
    "∀ xs : \{bs}, ∀ data : \{bs}, ∀ has : Word[32], ∀ dopt : Option[\{bs}], " +
    "((has == word(0)) == (dopt == NONE)) && (∀ d : \{bs}, dopt == SOME(d) → data == d) → " +
    "sd_zh_14(xs,data,has) == sd_zh_14(xs,sd_opt_data(dopt),sd_opt_has(dopt))",
    seq([
      gen,
      @tactics.thenl(
        @tactics.struct_cases_tac(@bool.ispec(tm(dopt), @ind_types.cases("option"))),
        @list.List([
          seq([
            rw([@ind_types.distinctness("option")]),
            strip,
            arw([thm("sd_zh_14"), thm("sd_opt_has"), thm("sd_opt_data")]),
          ]),
          seq([
            rw([@ind_types.distinctness("option")]),
            strip,
            @logic.have("(data : \{bs}) == a", seq([@tactics.first_x_assum(@tactics.match_mp_tac), rw([])])),
            arw([thm("sd_zh_14"), thm("sd_opt_has"), thm("sd_opt_data")]),
            @tactics.conv_tac(@words.word_reduce_conv),
            rw([]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_zh_12_slice",
    "∀ xs : \{bs}, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ eof : Word[32], " +
    "LENGTH(input) < 2147483648 && val(i)+val(n) <= LENGTH(input) → " +
    "sd_zh_12(xs,input,i,n,eof) == sd_zh_12(xs,\{chunk},word(0),\{clen},eof)",
    seq([
      strip,
      sd_fact("sd_chunk_len_eq", [input, wi, wn], arw([])),
      rw([thm("sd_zh_12"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
      arw([]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("val(\{wn}) == 0")),
        @list.List([
          seq([
            @class.asm_cases_tac(tm("sd_at(\{xs},124) == 0")),
            arw([a("ADD_CLAUSES")]),
          ]),
          seq([
            sd_fact("sd_slice_el", [input, wi, wn, "0"], @int.asm_arith_tac),
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([a("ADD_CLAUSES")]))),
            arw([a("ADD_CLAUSES")]),
            @tactics.thenl(
              @class.asm_cases_tac(tm("sd_at(\{xs},124) == 0")),
              @list.List([
                seq([
                  arw([a("ADD_CLAUSES")]),
                  @tactics.thenl(
                    @class.asm_cases_tac(tm("val(\{wn}) == 1")),
                    @list.List([
                      arw([a("ADD_CLAUSES")]),
                      seq([
                        sd_fact("sd_slice_el", [input, wi, wn, "1"], @int.asm_arith_tac),
                        arw([a("ADD_CLAUSES")]),
                      ]),
                    ]),
                  ),
                ]),
                seq([
                  arw([a("ADD_CLAUSES")]),
                  @class.cond_cases_tac,
                  arw([]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_zh_13_slice",
    "∀ xs : \{bs}, ∀ c0 : Num, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ eof : Word[32], " +
    "LENGTH(input) < 2147483648 && val(i)+val(n) <= LENGTH(input) && c0 <= val(n) → " +
    "sd_zh_13(xs,c0,input,i,n,eof) == sd_zh_13(xs,c0,\{chunk},word(0),\{clen},eof)",
    seq([
      strip,
      sd_fact("sd_chunk_len_eq", [input, wi, wn], arw([])),
      rw([thm("sd_zh_13"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
      arw([]),
      @logic.have(
        "(c0 : Num)+(if 4-sd_at(\{xs},124) <= val(\{wn})-c0 { 4-sd_at(xs,124) } else { val(n)-c0 }) <= val(n)",
        seq([@class.cond_cases_tac, @int.asm_arith_tac]),
      ),
      sd_fact(
        "sd_slice_sub",
        [
          input,
          wi,
          wn,
          "(c0 : Num)",
          "(if 4-sd_at(\{xs},124) <= val(\{wn})-(c0 : Num) { 4-sd_at(xs,124) } else { val(n)-c0 })",
        ],
        arw([]),
      ),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_zlib_hdr_slice",
    "∀ xs : \{bs}, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ data : \{bs}, ∀ has : Word[32], ∀ eof : Word[32], ∀ dopt : Option[\{bs}], " +
    "LENGTH(input) < 2147483648 && val(i)+val(n) <= LENGTH(input) && " +
    "((has == word(0)) == (dopt == NONE)) && (∀ d : \{bs}, dopt == SOME(d) → data == d) → " +
    "sd_zlib_hdr_out(xs,input,i,n,data,has,eof) == sd_zlib_hdr_out(xs,\{chunk},word(0),\{clen},sd_opt_data(dopt),sd_opt_has(dopt),eof)",
    seq([
      strip,
      sd_fact("sd_zh_12_slice", [xs, input, wi, wn, eof], arw([])),
      sd_fact("sd_zh_13_slice", [xs, "0", input, wi, wn, eof], @int.asm_arith_tac),
      rw([thm("sd_zlib_hdr_out")]),
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List([
          seq([
            arw([]),
            @tactics.thenl(
              @class.cond_cases_tac,
              @list.List([
                arw([]),
                seq([
                  @logic.have(
                    "SND(SND(SND(sd_zh_12(\{xs},\{chunk},word(0),\{clen},\{eof})))) <= val(\{wn})",
                    seq([
                      @tactics.undisch_tac(tm("!FST(sd_zh_12(\{xs},\{chunk},word(0),\{clen},\{eof}))")),
                      sd_fact("sd_chunk_len_eq", [input, wi, wn], arw([])),
                      rw([thm("sd_zh_12")]),
                      @tactics.repeat_tac(seq([@class.cond_cases_tac, rw([@pair.thm("FST"), @pair.thm("SND")])])),
                      @int.asm_arith_tac,
                    ]),
                  ),
                  sd_fact(
                    "sd_zh_13_slice",
                    [
                      "FST(SND(SND(sd_zh_12(\{xs},\{chunk},word(0),\{clen},\{eof}))))",
                      "SND(SND(SND(sd_zh_12(\{xs},\{chunk},word(0),\{clen},\{eof}))))",
                      input,
                      wi,
                      wn,
                      eof,
                    ],
                    arw([]),
                  ),
                  arw([]),
                  @class.cond_cases_tac,
                  arw([]),
                  @tactics.match_mp_tac(thm("sd_zh_14_opt")),
                  arw([]),
                ]),
              ]),
            ),
          ]),
          seq([
            arw([]),
            @tactics.thenl(
              @class.cond_cases_tac,
              @list.List([
                seq([
                  arw([]),
                  @class.cond_cases_tac,
                  arw([]),
                  @tactics.match_mp_tac(thm("sd_zh_14_opt")),
                  arw([]),
                ]),
                seq([
                  arw([]),
                  @tactics.match_mp_tac(thm("sd_zh_14_opt")),
                  arw([]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )

  // 3. Gzip header loop & full header slice invariance
  let pos = "(pos : Num)"
  let ph = word("ph")
  let flg = word("flg")
  let _ = lemma(
    "sd_gh_loop_slice",
    "∀ r : Num, ∀ xs : \{bs}, ∀ pos : Num, ∀ ph : Word[32], ∀ flg : Word[32], ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], " +
    "40960 <= LENGTH(xs) && LENGTH(input) < 2147483648 && val(i)+val(n) <= LENGTH(input) && pos <= val(n) → " +
    "sd_gh_loop(r,xs,pos,ph,flg,input,i,n) == sd_gh_loop(r,xs,pos,ph,flg,\{chunk},word(0),\{clen})",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("sd_gh_loop")]),
        seq([
          strip,
          @logic.have(
            "val(\{clen}) == val(\{wn})",
            seq([sd_fact("sd_chunk_len_eq", [input, wi, wn], arw([])), arw([])]),
          ),
          rw([thm("sd_gh_loop"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
          arw([]),
          // 5 cases of sd_gh_loop
          @tactics.thenl(
            @class.cond_cases_tac,
            @list.List([
              arw([]),
              seq([
                arw([]),
                @tactics.thenl(
                  @class.cond_cases_tac,
                  @list.List([
                    // Phase 15
                    seq([
                      arw([]),
                      @logic.have(
                        "\{pos}+(if 10-sd_at(\{xs},124) <= val(\{wn})-pos { 10-sd_at(xs,124) } else { val(n)-pos }) <= val(n)",
                        seq([@class.cond_cases_tac, @int.asm_arith_tac]),
                      ),
                      sd_fact(
                        "sd_slice_sub",
                        [
                          input,
                          wi,
                          wn,
                          pos,
                          "(if 10-sd_at(\{xs},124) <= val(\{wn})-\{pos} { 10-sd_at(xs,124) } else { val(n)-pos })",
                        ],
                        arw([]),
                      ),
                      arw([]),
                      @class.cond_cases_tac,
                      arw([]),
                      @class.cond_cases_tac,
                      arw([]),
                      @tactics.first_x_assum(@tactics.match_mp_tac),
                      sd_fact(
                        "sd_gh_15_run_props",
                        [
                          "take(if 10-sd_at(\{xs},124) <= val(\{wn})-\{pos} { 10-sd_at(xs,124) } else { val(n)-pos },drop(\{pos},\{chunk}))",
                          "sd_at(\{xs},124)",
                          pos,
                          xs,
                          flg,
                        ],
                        @int.asm_arith_tac,
                      ),
                      @logic.have(
                        "LENGTH(take(if 10-sd_at(\{xs},124) <= val(\{wn})-\{pos} { 10-sd_at(xs,124) } else { val(n)-pos },drop(\{pos},\{chunk}))) <= val(n)-pos",
                        seq([
                          sd_fact("sd_chunk_len_eq", [input, wi, wn], arw([])),
                          @logic.have(
                            "(if 10-sd_at(\{xs},124) <= val(\{wn})-\{pos} { 10-sd_at(xs,124) } else { val(n)-pos }) <= LENGTH(drop(pos,\{chunk}))",
                            seq([rw([thm("length_drop")]), @class.cond_cases_tac, @int.asm_arith_tac]),
                          ),
                          sd_fact(
                            "length_take",
                            [
                              "drop(\{pos},\{chunk})",
                              "(if 10-sd_at(\{xs},124) <= val(\{wn})-\{pos} { 10-sd_at(xs,124) } else { val(n)-pos })",
                            ],
                            arw([]),
                          ),
                          @class.cond_cases_tac,
                          @int.asm_arith_tac,
                        ]),
                      ),
                      sd_writes_tac(),
                      arw([]),
                      @int.asm_arith_tac,
                    ]),
                    seq([
                      arw([]),
                      @tactics.thenl(
                        @class.cond_cases_tac,
                        @list.List([
                          // Phase 16
                          seq([
                            arw([]),
                            @logic.have(
                              "\{pos}+(if 2-sd_at(\{xs},124) <= val(\{wn})-pos { 2-sd_at(xs,124) } else { val(n)-pos }) <= val(n)",
                              seq([@class.cond_cases_tac, @int.asm_arith_tac]),
                            ),
                            sd_fact(
                              "sd_slice_sub",
                              [
                                input,
                                wi,
                                wn,
                                pos,
                                "(if 2-sd_at(\{xs},124) <= val(\{wn})-\{pos} { 2-sd_at(xs,124) } else { val(n)-pos })",
                              ],
                              arw([]),
                            ),
                            arw([]),
                            @class.cond_cases_tac,
                            arw([]),
                            @class.cond_cases_tac,
                            arw([]),
                            @tactics.first_x_assum(@tactics.match_mp_tac),
                            sd_writes_tac(),
                            arw([]),
                            @int.asm_arith_tac,
                          ]),
                          seq([
                            arw([]),
                            @tactics.thenl(
                              @class.cond_cases_tac,
                              @list.List([
                                // Phase 17
                                seq([
                                  arw([]),
                                  @logic.have(
                                    "\{pos}+(if sd_at(\{xs},132) < val(\{wn})-pos { sd_at(xs,132) } else { val(n)-pos }) <= val(n)",
                                    seq([@class.cond_cases_tac, @int.asm_arith_tac]),
                                  ),
                                  @class.cond_cases_tac,
                                  arw([]),
                                  @tactics.first_x_assum(@tactics.match_mp_tac),
                                  sd_writes_tac(),
                                  arw([]),
                                  @int.asm_arith_tac,
                                ]),
                                // Phase 18 / 19
                                seq([
                                  arw([]),
                                  @logic.have("\{pos}+(val(\{wn})-pos) <= val(n)", @int.asm_arith_tac),
                                  sd_fact("sd_slice_sub", [input, wi, wn, pos, "val(\{wn})-\{pos}"], arw([])),
                                  arw([]),
                                  @class.cond_cases_tac,
                                  arw([]),
                                  @tactics.first_x_assum(@tactics.match_mp_tac),
                                  @tactics.assume_tac(@bool.conjunct1(at("sd_scan_nul_bound", ["take(val(\{wn})-\{pos},drop(\{pos},\{chunk}))"]))),
                                  @logic.have(
                                    "LENGTH(take(val(\{wn})-\{pos},drop(pos,\{chunk}))) == val(n)-pos",
                                    seq([
                                      sd_fact("sd_chunk_len_eq", [input, wi, wn], arw([])),
                                      @tactics.match_mp_tac(thm("length_take")),
                                      rw([thm("length_drop")]),
                                      @int.asm_arith_tac,
                                    ]),
                                  ),
                                  arw([]),
                                  @int.asm_arith_tac,
                                ]),
                              ]),
                            ),
                          ]),
                        ]),
                      ),
                    ]),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_gh_15_run_cell4",
    "∀ bs : \{bs}, ∀ cnt : Num, ∀ pos : Num, ∀ xs : \{bs}, ∀ flg : Word[32], " +
    "40960 <= LENGTH(xs) → sd_at(FST(SND(SND(SND(sd_gh_15_run(bs,cnt,pos,xs,flg))))),4) == sd_at(xs,4)",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([thm("sd_gh_15_run"), @pair.thm("FST"), @pair.thm("SND")]),
        seq([
          strip,
          rw([thm("sd_gh_15_run")]),
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(rw([@pair.thm("FST"), @pair.thm("SND")]))),
          @tactics.first_x_assum(ih => {
            @tactics.mp_tac(
              @bool.specl(
                @list.List([
                  tm("SUC((cnt : Num))"),
                  tm("SUC((pos : Num))"),
                  tm("if (cnt : Num) == 3 { sd_write(\{xs},120,word_zx((h : Word[8]))) } else { xs }"),
                  tm("if (cnt : Num) == 3 { word_zx((h : Word[8])) } else { \{flg} }"),
                ]),
                ih,
              ),
            )
          }),
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(arw([]))),
          sd_writes_tac(),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_gh_15_run_cell0",
    "∀ bs : \{bs}, ∀ cnt : Num, ∀ pos : Num, ∀ xs : \{bs}, ∀ flg : Word[32], " +
    "40960 <= LENGTH(xs) → sd_at(FST(SND(SND(SND(sd_gh_15_run(bs,cnt,pos,xs,flg))))),0) == sd_at(xs,0)",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([thm("sd_gh_15_run"), @pair.thm("FST"), @pair.thm("SND")]),
        seq([
          strip,
          rw([thm("sd_gh_15_run")]),
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(rw([@pair.thm("FST"), @pair.thm("SND")]))),
          @tactics.first_x_assum(ih => {
            @tactics.mp_tac(
              @bool.specl(
                @list.List([
                  tm("SUC((cnt : Num))"),
                  tm("SUC((pos : Num))"),
                  tm("if (cnt : Num) == 3 { sd_write(\{xs},120,word_zx((h : Word[8]))) } else { xs }"),
                  tm("if (cnt : Num) == 3 { word_zx((h : Word[8])) } else { \{flg} }"),
                ]),
                ih,
              ),
            )
          }),
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(arw([]))),
          sd_writes_tac(),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_gh_loop_bounds",
    "∀ r : Num, ∀ xs : \{bs}, ∀ pos : Num, ∀ ph : Word[32], ∀ flg : Word[32], ∀ chunk : \{bs}, ∀ len : Word[32], " +
    "40960 <= LENGTH(xs) && pos <= val(len) && LENGTH(chunk) == val(len) && LENGTH(chunk) < 2147483648 → " +
    "LENGTH(FST(SND(sd_gh_loop(r,xs,pos,ph,flg,chunk,word(0),len)))) == LENGTH(xs) && " +
    "pos <= FST(SND(SND(sd_gh_loop(r,xs,pos,ph,flg,chunk,word(0),len)))) && " +
    "FST(SND(SND(sd_gh_loop(r,xs,pos,ph,flg,chunk,word(0),len)))) <= val(len) && " +
    "sd_at(FST(SND(sd_gh_loop(r,xs,pos,ph,flg,chunk,word(0),len))),4) == sd_at(xs,4) && " +
    "(FST(sd_gh_loop(r,xs,pos,ph,flg,chunk,word(0),len)) → sd_at(FST(SND(sd_gh_loop(r,xs,pos,ph,flg,chunk,word(0),len))),0) == FST(SND(SND(sd_gh_loop(r,xs,pos,ph,flg,chunk,word(0),len))))) && " +
    "(!FST(sd_gh_loop(r,xs,pos,ph,flg,chunk,word(0),len)) → sd_at(FST(SND(sd_gh_loop(r,xs,pos,ph,flg,chunk,word(0),len))),0) == sd_at(xs,0))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([gen, @tactics.disch_then(@tactics.strip_assume_tac), rw([thm("sd_gh_loop"), @pair.thm("FST"), @pair.thm("SND")]), @int.asm_arith_tac]),
        seq([
          gen,
          @tactics.disch_then(@tactics.strip_assume_tac),
          rw([thm("sd_gh_loop"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
          @tactics.thenl(
            @class.asm_cases_tac(tm("\{ph} == word(2) || val(\{word("len")}) == \{pos} || \{ph} == word(20)")),
            @list.List([
              seq([arw([@pair.thm("FST"), @pair.thm("SND")]), @int.asm_arith_tac]),
              seq([
                arw([]),
                @tactics.thenl(
                  @class.asm_cases_tac(tm("\{ph} == word(15)")),
                  @list.List([
                    // Phase 15
                    seq([
                      arw([]),
                      @logic.have(
                        "LENGTH(take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs})))) <= val(len)-pos",
                        seq([
                          @logic.have(
                            "(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos }) <= LENGTH(drop(pos,(chunk : \{bs})))",
                            seq([rw([thm("length_drop")]), @class.cond_cases_tac, @int.asm_arith_tac]),
                          ),
                          sd_fact(
                            "length_take",
                            [
                              "drop(\{pos},(chunk : \{bs}))",
                              "(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos })",
                            ],
                            arw([]),
                          ),
                          arw([]),
                          @class.cond_cases_tac,
                          @int.asm_arith_tac,
                        ]),
                      ),
                      sd_fact(
                        "sd_gh_15_run_props",
                        [
                          "take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(\{pos},(chunk : \{bs})))",
                          "sd_at(\{xs},124)",
                          pos,
                          xs,
                          flg,
                        ],
                        @int.asm_arith_tac,
                      ),
                      @logic.have(
                        "sd_at(FST(SND(SND(SND(sd_gh_15_run(take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),pos,xs,\{flg}))))),4) == sd_at(xs,4) && " +
                        "sd_at(FST(SND(SND(SND(sd_gh_15_run(take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),pos,xs,\{flg}))))),0) == sd_at(xs,0)",
                        seq([
                          @tactics.mp_tac(
                            at("sd_gh_15_run_cell4", [
                              "take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(\{pos},(chunk : \{bs})))",
                              "sd_at(\{xs},124)",
                              pos,
                              xs,
                              flg,
                            ]),
                          ),
                          @tactics.mp_tac(
                            at("sd_gh_15_run_cell0", [
                              "take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(\{pos},(chunk : \{bs})))",
                              "sd_at(\{xs},124)",
                              pos,
                              xs,
                              flg,
                            ]),
                          ),
                          arw([]),
                        ]),
                      ),
                      @logic.split_conjs(),
                      @tactics.thenl(
                        @class.asm_cases_tac(
                          tm("FST(sd_gh_15_run(take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),pos,xs,\{flg}))"),
                        ),
                        @list.List([
                          seq([
                            arw([@pair.thm("FST"), @pair.thm("SND")]),
                            @logic.have(
                              "val((word(FST(SND(sd_gh_15_run(take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),pos,xs,\{flg})))) : Word[32])) == FST(SND(sd_gh_15_run(take(if 10-sd_at(xs,124) <= val(len)-pos { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,chunk)),sd_at(xs,124),pos,xs,flg)))",
                              seq([@tactics.match_mp_tac(thm("zval")), @int.asm_arith_tac]),
                            ),
                            sd_writes_tac(),
                            arw([]),
                            @int.asm_arith_tac,
                          ]),
                          seq([
                            arw([]),
                            @tactics.thenl(
                              @class.asm_cases_tac(
                                tm("FST(SND(SND(sd_gh_15_run(take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),pos,xs,\{flg})))) < 10"),
                              ),
                              @list.List([
                                seq([
                                  arw([@pair.thm("FST"), @pair.thm("SND")]),
                                  sd_writes_tac(),
                                  arw([]),
                                  @int.asm_arith_tac,
                                ]),
                                seq([
                                  arw([]),
                                  @tactics.first_x_assum(ih => {
                                    @tactics.mp_tac(
                                      @bool.ispecl(
                                        @list.List([
                                          tm("sd_write(FST(SND(SND(SND(sd_gh_15_run(take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),pos,xs,\{flg}))))),124,word(0))"),
                                          tm("FST(SND(sd_gh_15_run(take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),pos,xs,\{flg})))"),
                                          tm("sd_gzip_next(SND(SND(SND(SND(sd_gh_15_run(take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),pos,xs,\{flg}))))),word(15))"),
                                          tm("SND(SND(SND(SND(sd_gh_15_run(take(if 10-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 10-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),pos,xs,\{flg})))))"),
                                          tm("(chunk : \{bs})"),
                                          tm(word("len")),
                                        ]),
                                        ih,
                                      ),
                                    )
                                  }),
                                  @tactics.thenl(
                                    @tactics.ants_tac,
                                    @list.List([
                                      seq([sd_writes_tac(), arw([]), @int.asm_arith_tac]),
                                      seq([sd_writes_tac(), strip, @tactics.try_tac(@tactics.pop_assum(h => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([h]))), @tactics.assume_tac(h)]))), arw([]), @int.asm_arith_tac]),
                                    ]),
                                  ),
                                ]),
                              ]),
                            ),
                          ]),
                        ]),
                      ),
                    ]),
                    seq([
                      arw([]),
                      @tactics.thenl(
                        @class.asm_cases_tac(tm("\{ph} == word(16)")),
                        @list.List([
                          // Phase 16
                          seq([
                            arw([]),
                            @logic.have(
                              "\{pos}+(if 2-sd_at(\{xs},124) <= val(\{word("len")})-pos { 2-sd_at(xs,124) } else { val(len)-pos }) <= val(len)",
                              seq([@class.cond_cases_tac, @int.asm_arith_tac]),
                            ),
                            @tactics.thenl(
                              @class.asm_cases_tac(
                                tm("sd_at(\{xs},124)+(if 2-sd_at(xs,124) <= val(\{word("len")})-\{pos} { 2-sd_at(xs,124) } else { val(len)-pos }) < 2"),
                              ),
                              @list.List([
                                seq([
                                  arw([@pair.thm("FST"), @pair.thm("SND")]),
                                  sd_writes_tac(),
                                  arw([]),
                                  @int.asm_arith_tac,
                                ]),
                                seq([
                                  arw([]),
                                  @tactics.thenl(
                                    @class.asm_cases_tac(
                                      tm("0 < val(sd_gh_le2(take(if 2-sd_at(\{xs},124) <= val(\{word("len")})-\{pos} { 2-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),word(sd_at(xs,128))))"),
                                    ),
                                    @list.List([
                                      seq([
                                        arw([]),
                                        @tactics.first_x_assum(ih => {
                                          @tactics.mp_tac(
                                            @bool.ispecl(
                                              @list.List([
                                                tm("sd_write(sd_write(sd_write(\{xs},124,word(0)),128,word(0)),132,sd_gh_le2(take(if 2-sd_at(xs,124) <= val(\{word("len")})-\{pos} { 2-sd_at(xs,124) } else { val(len)-pos },drop(pos,(chunk : \{bs}))),sd_at(xs,124),word(sd_at(xs,128))))"),
                                                tm("\{pos}+(if 2-sd_at(\{xs},124) <= val(\{word("len")})-pos { 2-sd_at(xs,124) } else { val(len)-pos })"),
                                                tm("(word(17) : Word[32])"),
                                                tm(flg),
                                                tm("(chunk : \{bs})"),
                                                tm(word("len")),
                                              ]),
                                              ih,
                                            ),
                                          )
                                        }),
                                        @tactics.thenl(
                                          @tactics.ants_tac,
                                          @list.List([
                                            seq([sd_writes_tac(), arw([]), @int.asm_arith_tac]),
                                            seq([sd_writes_tac(), strip, @tactics.try_tac(@tactics.pop_assum(h => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([h]))), @tactics.assume_tac(h)]))), arw([]), @int.asm_arith_tac]),
                                          ]),
                                        ),
                                      ]),
                                      seq([
                                        arw([]),
                                        @tactics.first_x_assum(ih => {
                                          @tactics.mp_tac(
                                            @bool.ispecl(
                                              @list.List([
                                                tm("sd_write(sd_write(\{xs},124,word(0)),128,word(0))"),
                                                tm("\{pos}+(if 2-sd_at(\{xs},124) <= val(\{word("len")})-pos { 2-sd_at(xs,124) } else { val(len)-pos })"),
                                                tm("sd_gzip_next(\{flg},word(17))"),
                                                tm(flg),
                                                tm("(chunk : \{bs})"),
                                                tm(word("len")),
                                              ]),
                                              ih,
                                            ),
                                          )
                                        }),
                                        @tactics.thenl(
                                          @tactics.ants_tac,
                                          @list.List([
                                            seq([sd_writes_tac(), arw([]), @int.asm_arith_tac]),
                                            seq([sd_writes_tac(), strip, @tactics.try_tac(@tactics.pop_assum(h => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([h]))), @tactics.assume_tac(h)]))), arw([]), @int.asm_arith_tac]),
                                          ]),
                                        ),
                                      ]),
                                    ]),
                                  ),
                                ]),
                              ]),
                            ),
                          ]),
                          seq([
                            arw([]),
                            @tactics.thenl(
                              @class.asm_cases_tac(tm("\{ph} == word(17)")),
                              @list.List([
                                // Phase 17
                                seq([
                                  arw([]),
                                  @logic.have(
                                    "\{pos}+(if sd_at(\{xs},132) < val(\{word("len")})-pos { sd_at(xs,132) } else { val(len)-pos }) <= val(len)",
                                    seq([@class.cond_cases_tac, @int.asm_arith_tac]),
                                  ),
                                  @tactics.thenl(
                                    @class.asm_cases_tac(
                                      tm("(if sd_at(\{xs},132) < val(\{word("len")})-\{pos} { sd_at(xs,132) } else { val(len)-pos }) < sd_at(xs,132)"),
                                    ),
                                    @list.List([
                                      seq([
                                        arw([@pair.thm("FST"), @pair.thm("SND")]),
                                        sd_writes_tac(),
                                        arw([]),
                                        @int.asm_arith_tac,
                                      ]),
                                      seq([
                                        arw([]),
                                        @tactics.first_x_assum(ih => {
                                          @tactics.mp_tac(
                                            @bool.ispecl(
                                              @list.List([
                                                tm("sd_write(\{xs},132,word(0))"),
                                                tm("\{pos}+(if sd_at(\{xs},132) < val(\{word("len")})-pos { sd_at(xs,132) } else { val(len)-pos })"),
                                                tm("sd_gzip_next(\{flg},word(17))"),
                                                tm(flg),
                                                tm("(chunk : \{bs})"),
                                                tm(word("len")),
                                              ]),
                                              ih,
                                            ),
                                          )
                                        }),
                                        @tactics.thenl(
                                          @tactics.ants_tac,
                                          @list.List([
                                            seq([sd_writes_tac(), arw([]), @int.asm_arith_tac]),
                                            seq([sd_writes_tac(), strip, @tactics.try_tac(@tactics.pop_assum(h => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([h]))), @tactics.assume_tac(h)]))), arw([]), @int.asm_arith_tac]),
                                          ]),
                                        ),
                                      ]),
                                    ]),
                                  ),
                                ]),
                                // Phase 18 / 19
                                seq([
                                  arw([]),
                                  @tactics.assume_tac(@bool.conjunct1(at("sd_scan_nul_bound", ["take(val(\{word("len")})-\{pos},drop(\{pos},(chunk : \{bs})))"]))),
                                  @logic.have(
                                    "LENGTH(take(val(\{word("len")})-\{pos},drop(pos,(chunk : \{bs})))) == val(len)-pos",
                                    seq([@tactics.match_mp_tac(thm("length_take")), rw([thm("length_drop")]), @int.asm_arith_tac]),
                                  ),
                                  @tactics.thenl(
                                    @class.asm_cases_tac(
                                      tm("sd_scan_nul(take(val(\{word("len")})-\{pos},drop(pos,(chunk : \{bs})))) == val(len)-pos"),
                                    ),
                                    @list.List([
                                      seq([arw([@pair.thm("FST"), @pair.thm("SND")]), @int.asm_arith_tac]),
                                      seq([
                                        arw([]),
                                        @tactics.first_x_assum(ih => {
                                          @tactics.mp_tac(
                                            @bool.ispecl(
                                              @list.List([
                                                tm(xs),
                                                tm("\{pos}+sd_scan_nul(take(val(\{word("len")})-pos,drop(pos,(chunk : \{bs}))))+1"),
                                                tm("sd_gzip_next(\{flg},\{ph})"),
                                                tm(flg),
                                                tm("(chunk : \{bs})"),
                                                tm(word("len")),
                                              ]),
                                              ih,
                                            ),
                                          )
                                        }),
                                        @tactics.thenl(
                                          @tactics.ants_tac,
                                          @list.List([
                                            @int.asm_arith_tac,
                                            seq([strip, @tactics.try_tac(@tactics.pop_assum(h => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([h]))), @tactics.assume_tac(h)]))), arw([]), @int.asm_arith_tac]),
                                          ]),
                                        ),
                                      ]),
                                    ]),
                                  ),
                                ]),
                              ]),
                            ),
                          ]),
                        ]),
                      ),
                    ]),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let gh_s_lr = "sd_gh_loop(5,\{xs},0,word(sd_at(xs,12)),word(sd_at(xs,120)),\{chunk},word(0),\{clen})"
  let gh_s_xs1 = "FST(SND(\{gh_s_lr}))"
  let gh_s_pos1 = "FST(SND(SND(\{gh_s_lr})))"
  let gh_s_ph1 = "SND(SND(SND(\{gh_s_lr})))"
  let gh_s_xs2 = "if 0 < \{gh_s_pos1} { sd_write(sd_write(\{gh_s_xs1},136,crc32_public(word(sd_at(\{gh_s_xs1},136)),take(\{gh_s_pos1},\{chunk}))),0,word(\{gh_s_pos1})) } else { \{gh_s_xs1} }"
  let _ = lemma(
    "sd_gzip_hdr_slice",
    "∀ xs : \{bs}, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ eof : Word[32], " +
    "40960 <= LENGTH(xs) && LENGTH(input) < 2147483648 && val(i)+val(n) <= LENGTH(input) → " +
    "sd_gzip_hdr_out(xs,input,i,n,eof) == sd_gzip_hdr_out(xs,\{chunk},word(0),\{clen},eof)",
    seq([
      strip,
      @logic.have(
        "val(\{clen}) == val(\{wn})",
        seq([sd_fact("sd_chunk_len_eq", [input, wi, wn], arw([])), arw([])]),
      ),
      sd_fact("sd_gh_loop_slice", ["5", xs, "0", word("word(sd_at(\{xs},12))"), word("word(sd_at(\{xs},120))"), input, wi, wn], @int.asm_arith_tac),
      sd_fact("sd_gh_loop_bounds", ["5", xs, "0", word("word(sd_at(\{xs},12))"), word("word(sd_at(\{xs},120))"), chunk, clen], seq([sd_fact("sd_chunk_len_eq", [input, wi, wn], arw([])), @int.asm_arith_tac])),
      rw([thm("sd_gzip_hdr_out"), w("VAL_WORD_0"), a("ADD_CLAUSES"), @wasm.thm("drop")]),
      arw([]),
      @logic.have(
        "take(\{gh_s_pos1},drop(val(\{wi}),\{input})) == take(\{gh_s_pos1},\{chunk})",
        seq([
          sd_fact("sd_slice_sub", [input, wi, wn, "0", gh_s_pos1], seq([rw([a("ADD_CLAUSES")]), @int.asm_arith_tac])),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([a("ADD_CLAUSES"), @wasm.thm("drop")]))),
          arw([]),
        ]),
      ),
      arw([]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("FST(\{gh_s_lr})")),
        @list.List([
          arw([]),
          seq([
            arw([]),
            @tactics.thenl(
              @class.asm_cases_tac(tm("\{gh_s_ph1} == word(20)")),
              @list.List([
                seq([
                  arw([]),
                  sd_fact(
                    "sd_slice_sub",
                    [
                      input,
                      wi,
                      wn,
                      gh_s_pos1,
                      "(if 2-sd_at(\{gh_s_xs2},124) <= val(\{wn})-\{gh_s_pos1} { 2-sd_at(\{gh_s_xs2},124) } else { val(n)-\{gh_s_pos1} })",
                    ],
                    seq([@class.cond_cases_tac, @int.asm_arith_tac]),
                  ),
                  arw([]),
                ]),
                arw([]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )

  // 4. Post-raw slice invariance & shape for both Zlib and Gzip
  for is_zlib in [true, false] {
    let tag = if is_zlib { "zlib" } else { "gzip" }
    let post_fn = "sd_\{tag}_post_raw"
    let trl_slice = "sd_trailer_\{tag}_slice"
    let trl_shape = "sd_trailer_\{tag}_shape"
    let next = "(next : \{bs})"
    let pre = word("pre")
    let y = "(y : \{bs})"
    let code = word("code")
    let out_p = "\{post_fn}(\{next},\{pre},\{y},\{input},\{wi},\{wn},\{eof},\{code})"
    let _ = lemma(
      "sd_\{tag}_post_raw_slice",
      "∀ next : \{bs}, ∀ pre : Word[32], ∀ y : \{bs}, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ eof : Word[32], ∀ code : Word[32], " +
      "140 <= LENGTH(next) && LENGTH(input) < 2147483648 && val(i)+val(n) <= LENGTH(input) && val(pre)+sd_at(next,0) <= val(n) → " +
      "\{out_p} == \{post_fn}(next,pre,y,\{chunk},word(0),\{clen},eof,code)",
      seq([
        strip,
        rw([thm(post_fn)]),
        @tactics.thenl(
          @class.asm_cases_tac(tm("\{code} == word(0)")),
          @list.List([
            seq([
              arw([]),
              @tactics.match_mp_tac(thm(trl_slice)),
              sd_fact("sd_val_add_num", [pre, "sd_at(\{next},0)"], @int.asm_arith_tac),
              @class.asm_cases_tac(tm("\{y} == NIL")),
              arw([]),
              sd_writes_tac(),
              arw([]),
              @int.asm_arith_tac,
            ]),
            arw([]),
          ]),
        ),
      ]),
    )
    let _ = lemma(
      "sd_\{tag}_post_raw_shape",
      "∀ next : \{bs}, ∀ pre : Word[32], ∀ y : \{bs}, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ eof : Word[32], ∀ code : Word[32], " +
      "140 <= LENGTH(next) && val(pre)+sd_at(next,0) <= val(n) && val(n) < 2147483648 → " +
      "LENGTH(SND(\{out_p})) == LENGTH(next) && sd_at(SND(\{out_p}),0) <= val(n) && sd_at(SND(\{out_p}),4) == sd_at(next,4)",
      seq([
        strip,
        sd_fact("sd_val_add_num", [pre, "sd_at(\{next},0)"], @int.asm_arith_tac),
        rw([thm(post_fn)]),
        @tactics.thenl(
          @class.asm_cases_tac(tm("\{code} == word(0)")),
          @list.List([
            seq([
              arw([]),
              @class.asm_cases_tac(tm("\{y} == NIL")),
              arw([]),
              @tactics.mp_tac(
                at(trl_shape, [
                  "sd_write(sd_write(sd_write(sd_write(if \{y} == NIL { sd_write(\{next},0,word_add(\{pre},word(sd_at(next,0)))) } else { sd_write(sd_write(next,0,word_add(pre,word(sd_at(next,0)))),36,\{if is_zlib { "word(adler32_seed_update(sd_at(sd_write(next,0,word_add(pre,word(sd_at(next,0)))),36),y))" } else { "crc32_public(word(sd_at(sd_write(next,0,word_add(pre,word(sd_at(next,0)))),36)),y)" }}) },124,word(0)),128,word(0)),132,word(0)),12,word(\{if is_zlib { 21 } else { 22 }}))",
                  input,
                  wi,
                  wn,
                  eof,
                ]),
              ),
              arw([]),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([
                  seq([sd_writes_tac(), arw([]), @int.asm_arith_tac]),
                  seq([sd_writes_tac(), strip, arw([]), @int.asm_arith_tac]),
                ]),
              ),
            ]),
            seq([
              arw([@pair.thm("SND")]),
              @class.asm_cases_tac(tm("\{y} == NIL")),
              arw([]),
              sd_writes_tac(),
              arw([]),
              @int.asm_arith_tac,
            ]),
          ]),
        ),
      ]),
    )
  }

  // Dict-seeding cell & ring preservation for arbitrary xs with 40960 <= LENGTH(xs)
  let _ = lemma(
    "sd_dict_after_at",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ k : Num, " +
    "40960 <= LENGTH(xs) && LENGTH(ys) < 2147483648 && k+4 <= 8192 → " +
    "sd_at(\{sd_dict_after(xs)},k) == sd_at(xs,k)",
    seq([
      strip,
      sd_fact("sd_dict_span", [ys], arw([])),
      @tactics.mp_tac(at("sd_seed_length", [ys])),
      strip,
      @logic.have(
        "LENGTH(take(ring_len(LENGTH(\{ys})),drop(LENGTH(ys)-ring_len(LENGTH(ys)),ys))) == ring_len(LENGTH(ys))",
        seq([@tactics.match_mp_tac(thm("length_take")), rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      arw([thm("sd_at_octets"), thm("zbyte")]),
      seq(
        ["(k : Num)", "(k : Num)+1", "(k : Num)+2", "(k : Num)+2+1"].map(j => {
          seq([
            @tactics.mp_tac(
              at("sd_patch_other", [
                xs,
                "8192",
                "ring_len(LENGTH(\{ys}))",
                "take(ring_len(LENGTH(\{ys})),drop(LENGTH(ys)-ring_len(LENGTH(ys)),ys))",
                j,
              ]),
            ),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([@int.asm_arith_tac, @tactics.disch_then(u => rw([u]))]),
            ),
          ])
        }),
      ),
    ]),
  )
  let _ = lemma(
    "sd_dict_after_ring",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ j : Num, " +
    "40960 <= LENGTH(xs) && LENGTH(ys) < 2147483648 && j < ring_len(LENGTH(ys)) → " +
    "EL(8192+j,\{sd_dict_after(xs)}) == EL(LENGTH(ys)-ring_len(LENGTH(ys))+j,ys)",
    seq([
      strip,
      sd_fact("sd_dict_span", [ys], arw([])),
      @tactics.mp_tac(at("sd_seed_length", [ys])),
      strip,
      @logic.have(
        "LENGTH(take(ring_len(LENGTH(\{ys})),drop(LENGTH(ys)-ring_len(LENGTH(ys)),ys))) == ring_len(LENGTH(ys))",
        seq([@tactics.match_mp_tac(thm("length_take")), rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      arw([]),
      @logic.have(
        "LENGTH(take(8192,\{xs})) == 8192 && !(8192+(j : Num) < 8192) && 8192+j-8192 == j",
        seq([sd_fact("length_take", [xs, "8192"], @int.asm_arith_tac), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      arw([l("EL_APPEND")]),
      sd_fact("el_take", ["drop(LENGTH(\{ys})-ring_len(LENGTH(ys)),ys)", "ring_len(LENGTH(\{ys}))", "(j : Num)"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
      sd_fact("el_drop", [ys, "LENGTH(\{ys})-ring_len(LENGTH(ys))", "(j : Num)"], @int.asm_arith_tac),
      arw([]),
    ]),
  )

  // Shape lemmas for sd_zh_12, sd_zh_13, sd_zh_14, sd_zlib_hdr_out, sd_gzip_hdr_out
  let z12_out = "sd_zh_12(\{xs},\{input},\{wi},\{wn},\{eof})"
  let z12_close = seq([
    rw([@pair.thm("FST"), @pair.thm("SND")]),
    sd_writes_tac(),
    arw([w("VAL_WORD_0"), w("VAL_WORD_1")]),
    @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @tactics.conv_tac(@words.word_reduce_conv),
    @int.asm_arith_tac,
  ])
  let _ = lemma(
    "sd_zh_12_shape",
    "∀ xs : \{bs}, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ eof : Word[32], " +
    "40960 <= LENGTH(xs) && val(n) < 2147483648 && sd_at(xs,0) == 0 → " +
    "LENGTH(FST(SND(SND(\{z12_out})))) == LENGTH(xs) && " +
    "SND(SND(SND(\{z12_out}))) <= val(n) && " +
    "sd_at(FST(SND(SND(\{z12_out}))),0) == SND(SND(SND(\{z12_out}))) && " +
    "sd_at(FST(SND(SND(\{z12_out}))),4) == sd_at(xs,4)",
    seq([
      gen,
      @tactics.disch_then(@tactics.strip_assume_tac),
      rw([thm("sd_zh_12")]),
      @class.asm_cases_tac(tm("sd_at(\{xs},124) == 0")),
      arw([]),
      @class.asm_cases_tac(tm("val(\{wn}) == 0")),
      arw([]),
      @tactics.try_tac(@logic.solve(z12_close)),
      @class.asm_cases_tac(tm("!(word_and((word_zx(EL(val(\{wi}),\{input})) : Word[32]),word(15)) == word(8)) || word_igt(word_jshr((word_zx(EL(val(\{wi}),\{input})) : Word[32]),word(4)),word(7))")),
      arw([]),
      @tactics.try_tac(@logic.solve(z12_close)),
      @class.asm_cases_tac(tm("val(\{wn}) == 1")),
      arw([]),
      @tactics.try_tac(@logic.solve(z12_close)),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([]), @tactics.try_tac(@logic.solve(z12_close))])),
      z12_close,
    ]),
  )
  let c0 = "(c0 : Num)"
  let z13_out = "sd_zh_13(\{xs},\{c0},\{input},\{wi},\{wn},\{eof})"
  let _ = lemma(
    "sd_zh_13_shape",
    "∀ xs : \{bs}, ∀ c0 : Num, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ eof : Word[32], " +
    "40960 <= LENGTH(xs) && c0 <= val(n) && val(n) < 2147483648 → " +
    "LENGTH(SND(SND(\{z13_out}))) == LENGTH(xs) && " +
    "sd_at(SND(SND(\{z13_out})),0) <= val(n) && " +
    "sd_at(SND(SND(\{z13_out})),4) == sd_at(xs,4)",
    seq([
      gen,
      @tactics.disch_then(@tactics.strip_assume_tac),
      rw([thm("sd_zh_13")]),
      @logic.have(
        "\{c0}+(if 4-sd_at(\{xs},124) <= val(\{wn})-c0 { 4-sd_at(xs,124) } else { val(n)-c0 }) <= val(n)",
        seq([@class.cond_cases_tac, @int.asm_arith_tac]),
      ),
      @logic.have(
        "val((word(\{c0}+(if 4-sd_at(\{xs},124) <= val(\{wn})-c0 { 4-sd_at(xs,124) } else { val(n)-c0 })) : Word[32])) == c0+(if 4-sd_at(xs,124) <= val(n)-c0 { 4-sd_at(xs,124) } else { val(n)-c0 })",
        seq([@tactics.match_mp_tac(thm("zval")), @int.asm_arith_tac]),
      ),
      @class.asm_cases_tac(
        tm("sd_at(\{xs},124)+(if 4-sd_at(xs,124) <= val(\{wn})-\{c0} { 4-sd_at(xs,124) } else { val(n)-c0 }) < 4"),
      ),
      arw([@pair.thm("SND")]),
      sd_writes_tac(),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let z14_out = "sd_zh_14(\{xs},\{ys},\{has})"
  let _ = lemma(
    "sd_zh_14_shape",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ has : Word[32], " +
    "40960 <= LENGTH(xs) && LENGTH(ys) < 2147483648 → " +
    "LENGTH(SND(\{z14_out})) == LENGTH(xs) && " +
    "sd_at(SND(\{z14_out}),0) == sd_at(xs,0) && " +
    "sd_at(SND(\{z14_out}),4) == sd_at(xs,4)",
    seq([
      gen,
      @tactics.disch_then(@tactics.strip_assume_tac),
      rw([thm("sd_zh_14")]),
      @class.asm_cases_tac(tm("\{has} == word(0)")),
      arw([@pair.thm("SND")]),
      @tactics.try_tac(@logic.solve(seq([sd_writes_tac(), arw([])]))),
      @class.asm_cases_tac(tm("(word(adler32(\{ys})) : Word[32]) == word(sd_at(\{xs},8))")),
      arw([@pair.thm("SND")]),
      sd_fact("sd_dict_written", [xs, ys], @int.asm_arith_tac),
      sd_writes_tac(),
      sd_fact("sd_dict_after_at", [xs, ys, "0"], @int.asm_arith_tac),
      sd_fact("sd_dict_after_at", [xs, ys, "4"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let zh_out = "sd_zlib_hdr_out(\{xs},\{input},\{wi},\{wn},\{ys},\{has},\{eof})"
  let _ = lemma(
    "sd_zlib_hdr_shape",
    "∀ xs : \{bs}, ∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ ys : \{bs}, ∀ has : Word[32], ∀ eof : Word[32], " +
    "40960 <= LENGTH(xs) && val(n) < 2147483648 && LENGTH(ys) < 2147483648 && sd_at(xs,0) == 0 → " +
    "LENGTH(SND(\{zh_out})) == LENGTH(xs) && sd_at(SND(\{zh_out}),0) <= val(n) && sd_at(SND(\{zh_out}),4) == sd_at(xs,4)",
    seq([
      strip,
      rw([thm("sd_zlib_hdr_out")]),
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List([
          seq([
            sd_fact("sd_zh_12_shape", [xs, input, wi, wn, eof], arw([])),
            @tactics.thenl(
              @class.cond_cases_tac,
              @list.List([
                seq([rw([@pair.thm("SND")]), arw([])]),
                seq([
                  sd_fact(
                    "sd_zh_13_shape",
                    [
                      "FST(SND(SND(sd_zh_12(\{xs},\{input},\{wi},\{wn},\{eof}))))",
                      "SND(SND(SND(sd_zh_12(\{xs},\{input},\{wi},\{wn},\{eof}))))",
                      input,
                      wi,
                      wn,
                      eof,
                    ],
                    @int.asm_arith_tac,
                  ),
                  @tactics.thenl(
                    @class.cond_cases_tac,
                    @list.List([
                      seq([rw([@pair.thm("SND")]), arw([])]),
                      seq([
                        sd_fact(
                          "sd_zh_14_shape",
                          [
                            "SND(SND(sd_zh_13(FST(SND(SND(sd_zh_12(\{xs},\{input},\{wi},\{wn},\{eof})))),SND(SND(SND(sd_zh_12(xs,input,i,n,eof)))),input,i,n,eof)))",
                            ys,
                            has,
                          ],
                          @int.asm_arith_tac,
                        ),
                        arw([]),
                      ]),
                    ]),
                  ),
                ]),
              ]),
            ),
          ]),
          @tactics.thenl(
            @class.cond_cases_tac,
            @list.List([
              seq([
                sd_fact("sd_zh_13_shape", [xs, "0", input, wi, wn, eof], @int.asm_arith_tac),
                @tactics.thenl(
                  @class.cond_cases_tac,
                  @list.List([
                    seq([rw([@pair.thm("SND")]), arw([])]),
                    seq([
                      sd_fact(
                        "sd_zh_14_shape",
                        ["SND(SND(sd_zh_13(\{xs},0,\{input},\{wi},\{wn},\{eof})))", ys, has],
                        @int.asm_arith_tac,
                      ),
                      arw([]),
                    ]),
                  ]),
                ),
              ]),
              seq([
                sd_fact("sd_zh_14_shape", [xs, ys, has], @int.asm_arith_tac),
                arw([]),
                @int.asm_arith_tac,
              ]),
            ]),
          ),
        ]),
      ),
    ]),
  )
  let gh_out = "sd_gzip_hdr_out(\{xs},(chunk : \{bs}),word(0),(word(LENGTH(chunk)) : Word[32]),\{eof})"
  let gh_lr = "sd_gh_loop(5,\{xs},0,word(sd_at(xs,12)),word(sd_at(xs,120)),(chunk : \{bs}),word(0),word(LENGTH(chunk)))"
  let gh_xs1 = "FST(SND(\{gh_lr}))"
  let gh_pos1 = "FST(SND(SND(\{gh_lr})))"
  let gh_xs2 = "if 0 < \{gh_pos1} { sd_write(sd_write(\{gh_xs1},136,crc32_public(word(sd_at(\{gh_xs1},136)),take(\{gh_pos1},drop(val((word(0) : Word[32])),(chunk : \{bs}))))),0,word(\{gh_pos1})) } else { \{gh_xs1} }"
  let p20_xs2 = "(xs2 : \{bs})"
  let p20_pos = "(pos1 : Num)"
  let p20_k = "(if 2-sd_at(\{p20_xs2},124) <= LENGTH((chunk : \{bs}))-\{p20_pos} { 2-sd_at(\{p20_xs2},124) } else { LENGTH((chunk : \{bs}))-\{p20_pos} })"
  let p20_hcrc = "sd_gh_le2(take(\{p20_k},drop(val((word(0) : Word[32]))+\{p20_pos},(chunk : \{bs}))),sd_at(\{p20_xs2},124),word(sd_at(\{p20_xs2},128)))"
  let p20_xs0 = "sd_write(\{p20_xs2},0,word(\{p20_pos}+\{p20_k}))"
  let p20_save = "sd_write(sd_write(\{p20_xs0},124,word(sd_at(\{p20_xs2},124)+\{p20_k})),128,\{p20_hcrc})"
  let p20_clr = "sd_write(sd_write(\{p20_xs0},124,word(0)),128,word(0))"
  let p20_starv_rc = "(if \{eof} == word(0) { (word(1) : Word[32]) } else { word(4294967295) })"
  let p20_starv_ph = "(if \{eof} == word(0) { (word(20) : Word[32]) } else { word(11) })"
  let p20_res = "if sd_at(\{p20_xs2},124)+\{p20_k} < 2 { (\{p20_starv_rc},\{sd_publish(p20_save, p20_starv_ph, p20_starv_rc)}) } else if !(word_and(word(sd_at(\{p20_clr},136)),word(65535)) == \{p20_hcrc}) { (word(4294967289),\{sd_publish(p20_clr, "word(11)", "word(4294967289)")}) } else { (word(0),sd_write(\{p20_clr},12,word(2))) }"
  let _ = lemma(
    "sd_gzip_ph20_shape",
    "∀ xs2 : \{bs}, ∀ pos1 : Num, ∀ chunk : \{bs}, ∀ eof : Word[32], ∀ len0 : Num, ∀ a4 : Num, " +
    "LENGTH(xs2) == len0 && 140 <= len0 && sd_at(xs2,4) == a4 && pos1 <= LENGTH(chunk) && LENGTH(chunk) < 2147483648 → " +
    "LENGTH(SND(\{p20_res})) == len0 && sd_at(SND(\{p20_res}),0) <= LENGTH(chunk) && sd_at(SND(\{p20_res}),4) == a4",
    seq([
      gen,
      @tactics.disch_then(@tactics.strip_assume_tac),
      @logic.have("\{p20_pos}+\{p20_k} <= LENGTH((chunk : \{bs}))", seq([@class.cond_cases_tac, @int.asm_arith_tac])),
      @logic.have("val((word(\{p20_pos}+\{p20_k}) : Word[32])) == \{p20_pos}+\{p20_k}", seq([@tactics.match_mp_tac(thm("zval")), @int.asm_arith_tac])),
      @tactics.thenl(
        @class.asm_cases_tac(tm("sd_at(\{p20_xs2},124)+\{p20_k} < 2")),
        @list.List([
          seq([arw([@pair.thm("SND")]), sd_writes_tac(), arw([]), sd_num_arith()]),
          seq([
            arw([]),
            @class.asm_cases_tac(tm("word_and(word(sd_at(\{p20_clr},136)),word(65535)) == \{p20_hcrc}")),
            arw([@pair.thm("SND")]),
            sd_writes_tac(),
            arw([]),
            sd_num_arith(),
          ]),
        ]),
      ),
    ]),
  )
  let ph_w = word("ph")
  let pother_ph = "(if \{eof} == word(0) { \{ph_w} } else { word(11) })"
  let pother_res = "if \{ph_w} == word(2) { ((word(0) : Word[32]),sd_write(\{p20_xs2},12,word(2))) } else { (\{p20_starv_rc},\{sd_publish(p20_xs2, pother_ph, p20_starv_rc)}) }"
  let _ = lemma(
    "sd_gzip_ph_other_shape",
    "∀ xs2 : \{bs}, ∀ ph : Word[32], ∀ eof : Word[32], ∀ len0 : Num, ∀ lim : Num, ∀ a4 : Num, " +
    "LENGTH(xs2) == len0 && 140 <= len0 && sd_at(xs2,0) <= lim && sd_at(xs2,4) == a4 → " +
    "LENGTH(SND(\{pother_res})) == len0 && sd_at(SND(\{pother_res}),0) <= lim && sd_at(SND(\{pother_res}),4) == a4",
    seq([
      gen,
      @tactics.disch_then(@tactics.strip_assume_tac),
      @class.asm_cases_tac(tm("\{ph_w} == word(2)")),
      arw([@pair.thm("SND")]),
      sd_writes_tac(),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_gzip_hdr_shape",
    "∀ xs : \{bs}, ∀ chunk : \{bs}, ∀ eof : Word[32], " +
    "40960 <= LENGTH(xs) && LENGTH(chunk) < 2147483648 && sd_at(xs,0) == 0 → " +
    "LENGTH(SND(\{gh_out})) == LENGTH(xs) && sd_at(SND(\{gh_out}),0) <= LENGTH(chunk) && sd_at(SND(\{gh_out}),4) == sd_at(xs,4)",
    seq([
      gen,
      @tactics.disch_then(@tactics.strip_assume_tac),
      sd_fact("zval", ["LENGTH((chunk : \{bs}))"], @int.asm_arith_tac),
      sd_fact("sd_gh_loop_bounds", ["5", xs, "0", word("word(sd_at(\{xs},12))"), word("word(sd_at(\{xs},120))"), "(chunk : \{bs})", "(word(LENGTH((chunk : \{bs}))) : Word[32])"], @int.asm_arith_tac),
      rw([thm("sd_gzip_hdr_out")]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("FST(\{gh_lr})")),
        @list.List([
          seq([
            arw([@pair.thm("SND")]),
            @logic.have("sd_at(\{gh_xs1},0) == \{gh_pos1}", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
            sd_num_arith(),
          ]),
          seq([
            arw([]),
            @logic.have(
              "LENGTH(\{gh_xs2}) == LENGTH(\{xs}) && sd_at(\{gh_xs2},4) == sd_at(xs,4) && sd_at(\{gh_xs2},0) <= LENGTH((chunk : \{bs}))",
              @tactics.thenl(
                @class.asm_cases_tac(tm("0 < \{gh_pos1}")),
                @list.List([
                  seq([
                    arw([]),
                    sd_fact("zval", [gh_pos1], sd_num_arith()),
                    sd_writes_tac(),
                    arw([]),
                    sd_num_arith(),
                  ]),
                  seq([
                    arw([]),
                    @logic.have("sd_at(\{gh_xs1},0) == sd_at(\{xs},0)", seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), arw([])])),
                    arw([]),
                    sd_num_arith(),
                  ]),
                ]),
              ),
            ),
            @logic.split_conjs(),
            @tactics.thenl(
              @class.asm_cases_tac(tm("SND(SND(SND(\{gh_lr}))) == word(20)")),
              @list.List([
                seq([
                  @tactics.pop_assum(h => rw([h])),
                  @tactics.match_mp_tac(thm("sd_gzip_ph20_shape")),
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
                  sd_num_arith(),
                ]),
                seq([
                  @tactics.pop_assum(h => rw([h])),
                  @tactics.match_mp_tac(thm("sd_gzip_ph_other_shape")),
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
                  sd_num_arith(),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn sd_framed_trl_stmt(is_zlib : Bool) -> String {
  let fmt_k = if is_zlib { 1 } else { 2 }
  let trl_ph = if is_zlib { 21 } else { 22 }
  let call_s = if is_zlib {
    "sd_zcall(state,dopt,chunk,size,last,post)"
  } else {
    "sd_gcall(state,chunk,size,last,post)"
  }
  let trl_s = if is_zlib {
    "sd_zlib_trl_step(state,chunk,last)"
  } else {
    "sd_gzip_trl_step(state,chunk,last)"
  }
  "∀ state : \{bs}, " +
  (if is_zlib { "∀ dopt : Option[\{bs}], " } else { "" }) +
  "∀ chunk : \{bs}, ∀ size : Num, ∀ last : Bool, ∀ post : \{sd_cont}, " +
  "40960 <= LENGTH(state) && sd_valid(state) && sd_at(state,24) == \{fmt_k} && sd_at(state,12) == \{trl_ph} && " +
  "(LENGTH(chunk) < 2147483648 → post(val(FST(\{trl_s})),SND(\{trl_s}),take(sd_at(SND(\{trl_s}),0),chunk),NIL)) → \{call_s}"
}

///|
fn sd_framed_body_stmt(is_zlib : Bool) -> String {
  let tag = if is_zlib { "zlib" } else { "gzip" }
  let fmt_k = if is_zlib { 1 } else { 2 }
  let post_fn = "sd_\{tag}_post_raw"
  let call_s = if is_zlib {
    "sd_zcall(state,dopt,chunk,size,last,post)"
  } else {
    "sd_gcall(state,chunk,size,last,post)"
  }
  let xs_eof_l = "sd_write(\{sd_cleared(sd_state)},20,sd_eof_w(last))"
  let out_cl = "\{post_fn}(mid,word(0),y,chunk,word(0),word(LENGTH(chunk)),sd_eof_w(last),code)"
  "∀ state : \{bs}, " +
  (if is_zlib { "∀ dopt : Option[\{bs}], " } else { "" }) +
  "∀ v : StreamDecState, ∀ chunk : \{bs}, ∀ size : Num, ∀ last : Bool, ∀ post : \{sd_cont}, " +
  "40960 <= LENGTH(state) && sd_valid(state) && sd_at(state,24) == \{fmt_k} && " +
  "2 <= sd_at(state,12) && sd_at(state,12) <= 9 && sd_rep(state,v) && " +
  "(LENGTH(chunk) < 2147483648 → (∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, " +
  "sd_raw_answer(sd_rep,\{xs_eof_l},v,chunk,size,last,val(code),mid,x_raw,y) → " +
  "post(val(FST(\{out_cl})),SND(\{out_cl}),take(sd_at(SND(\{out_cl}),0),chunk),y))) → \{call_s}"
}

///|
fn sd_framed_hdr_stmt(is_zlib : Bool) -> String {
  let tag = if is_zlib { "zlib" } else { "gzip" }
  let fmt_k = if is_zlib { 1 } else { 2 }
  let lo_ph = if is_zlib { 12 } else { 15 }
  let hi_ph = if is_zlib { 14 } else { 20 }
  let post_fn = "sd_\{tag}_post_raw"
  let call_s = if is_zlib {
    "sd_zcall(state,dopt,chunk,size,last,post)"
  } else {
    "sd_gcall(state,chunk,size,last,post)"
  }
  let hdr_s = if is_zlib {
    "sd_zlib_hdr_step(state,dopt,chunk,last)"
  } else {
    "sd_gzip_hdr_step(state,chunk,last)"
  }
  let gh_extra = if is_zlib {
    ""
  } else {
    "sd_gh_valid(state,0,word(sd_at(state,12)),word(sd_at(state,120)),word(0)) && "
  }
  let out_cl = "\{post_fn}(mid,word(sd_at(SND(\{hdr_s}),0)),y,chunk,word(0),word(LENGTH(chunk)),sd_eof_w(last),code)"
  let hdr_len_cond = if is_zlib {
    "LENGTH(chunk) < 2147483648 && LENGTH(sd_opt_data(dopt)) < 2147483648"
  } else {
    "LENGTH(chunk) < 2147483648"
  }
  "∀ state : \{bs}, " +
  (if is_zlib { "∀ dopt : Option[\{bs}], " } else { "" }) +
  "∀ v : StreamDecState, ∀ chunk : \{bs}, ∀ size : Num, ∀ last : Bool, ∀ post : \{sd_cont}, " +
  "40960 <= LENGTH(state) && sd_valid(state) && sd_at(state,24) == \{fmt_k} && " +
  "\{lo_ph} <= sd_at(state,12) && sd_at(state,12) <= \{hi_ph} && \{gh_extra}" +
  "(\{hdr_len_cond} → " +
  "(FST(\{hdr_s}) == word(0) → sd_running_rep(SND(\{hdr_s}),v) && sd_at(SND(\{hdr_s}),0) <= LENGTH(chunk) && LENGTH(SND(\{hdr_s})) == LENGTH(state) && " +
  "(∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, " +
  "sd_raw_answer(sd_rep,SND(\{hdr_s}),v,drop(sd_at(SND(\{hdr_s}),0),chunk),size,last,val(code),mid,x_raw,y) → " +
  "post(val(FST(\{out_cl})),SND(\{out_cl}),take(sd_at(SND(\{out_cl}),0),chunk),y))) && " +
  "(!(FST(\{hdr_s}) == word(0)) → post(val(FST(\{hdr_s})),SND(\{hdr_s}),take(sd_at(SND(\{hdr_s}),0),chunk),NIL))) → \{call_s}"
}

///|
/// Lift all 6 framed step_body totals through export 14 (`inflate_step`) into
/// `sd_zcall` and `sd_gcall`.
fn sd_lift_framed_steps() -> Unit raise {
  let run_lift = (name : String, stmt : String, tac : @tactics.Tactic) => {
    let _ = lemma(name, stmt, tac, kind="theorem")
  }
  let env = ["(fs : List[Cl])", "s_tabs((s : Wstore))", inst]
  let regs = sd_regs.map(word)
  let args = values(sd_regs)
  let input_cells = sd_cells(sd_control_data(sd_state))
  let chunk = "(chunk : \{bs})"
  let dopt = "(dopt : Option[\{bs}])"
  let v = "(v : StreamDecState)"
  let size = "(size : Num)"
  let last = "(last : Bool)"
  let post = "(post : \{sd_cont})"
  let out = "APPEND(take(val(\{word("off")}),(dst0 : \{bs})),APPEND((y : \{bs}),drop(val(\{word("off")})+LENGTH((y : \{bs})),dst0)))"
  let payload = "∃ next : \{bs}, ∃ x : \{bs}, ∃ y : \{bs}, \{post}(val((status : Word[32])),next,x,y) && " +
    "sd_at(next,0) == LENGTH(x) && sd_at(next,4) == LENGTH(y) && LENGTH(x) <= val(\{word("n")}) && x == take(LENGTH(x),\{chunk}) && LENGTH(y) <= val(\{word("cap")}) && " +
    "LENGTH(next) == LENGTH(\{sd_state}) && (rs : \{regions}) == \{sd_buffers("next", out)}"
  let result_pred = "(status : Word[32]) => (rs : \{regions}) => \{payload}"
  let unfold = [
    thm("sd_image_cells"),
    thm("region_cons"),
    thm("sd_star_frame_pure"),
    thm("star_pure"),
    thm("star_pure_r"),
    @equal.gsym(thm("star_assoc")),
    @class.thm("ETA_AX"),
    @pair.thm("FST"),
    @pair.thm("SND"),
  ]
  let stars = sd_stars() + [thm("region_cons"), @pair.thm("FST"), @pair.thm("SND")]

  let lift_framed = (
    body_name : String,
    uses_step_spec : Bool,
    needs_crc_focus : Bool,
    has_v : Bool,
    extra_pre_tac : @tactics.Tactic,
    post_payload_tac : @tactics.Tactic,
  ) => {
    let g = if uses_step_spec { "sd_step_spec(\{inst})" } else { "sd_spec(\{inst})" }
    let table = @kernel.assume_rule(tm(native_fact))
    let specs = @bool.mp(
      at(if uses_step_spec { "sd_step_specs_ok" } else { "sd_module_specs" }, env),
      table,
    )
    let params = sd_regs.map(word) +
      [sd_state, "(input : \{bs})", "(dst0 : \{bs})", "(data : \{bs})", "(crc : \{bs})"] +
      (if has_v { [v] } else { [] }) +
      ["mem_length(\{sd_memory})", sd_heap_frame, "(args : List[Value])"]
    let native = at(body_name, env + params)
    let total = @bool.mp(native, table)
    let body = @bool.gen(tm("(args : List[Value])"), total)
    let cost = @kernel.rand(@kernel.concl(total))
    let sa_pre = parts(@kernel.concl(total))[5]
    let sa_post = parts(@kernel.concl(total))[7]
    let p_body = @basics.strip_abs(sa_pre).1
    let p_conj = @basics.conjuncts(p_body).to_array()
    let p_app = p_conj[p_conj.length() - 1]
    let p_fprop = @kernel.rator(@kernel.rator(@kernel.rator(@kernel.rator(p_app))))
    let p_mem = @basics.dest_conj(@basics.strip_abs(p_fprop).1).1
    let p_rty = @kernel.rator(@kernel.rator(@kernel.rator(p_mem)))
    let q_app = @basics.strip_abs(sa_post).1
    let q_fprop = @kernel.rator(@kernel.rator(@kernel.rator(@kernel.rator(q_app))))
    let forward = normal(
      @bool.ispecl(
        @list.List(([g] + env + regs).map(tm) + [p_rty, q_fprop, cost]),
        thm("sd_step_forward_total"),
      ),
    )
    let need = sd_fields(
      @kernel.assume_rule(@basics.dest_imp(@kernel.concl(forward)).0),
    )
    let arity = @tactics.prove(
      @kernel.concl(need[2]),
      seq([
        gen,
        @tactics.try_tac(@class.cond_cases_tac),
        strip,
        arw([@lists.thm("LENGTH")]),
      ]),
    )
    let load = sd_accept(forward, [specs, table, arity, normal(body)])
    let call = sd_spec_at(load, [
      @logic.sa_false,
      "(NIL : List[\{@logic.sassn}])",
      "(vs0 : List[Value])",
      "f_locs((f : Wframe))",
    ])
    let (safe, term) = @bool.conj_pair(
      @simp.pure_rewrite_rule(ths([thm("sl_total_g")]))(call),
    )
    let fields = parts(@kernel.concl(safe))
    let budget = @term_syntax.print_term(@kernel.rand(@kernel.concl(term)))
    let rule = at("sd_call_adequacy", [
      "16",
      env[0],
      inst,
      "(s : Wstore)",
      "(f : Wframe)",
      "(j : Num)",
      "(outside : \{heap})",
      "(vs0 : List[Value])",
      args,
      input_cells,
      result_pred,
      budget,
    ])
    let focus_tac = if needs_crc_focus {
      sd_rw_fact("crc_update_focus", [word("table"), "(crc : \{bs})"], arw([]))
    } else {
      @tactics.all_tac
    }
    let pre_tac = seq([
      rw([thm("sd_before")] + unfold),
      focus_tac,
      rw(stars),
      strip,
      @tactics.exists_tac(tm(args)),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      @tactics.try_tac(@logic.solve(extra_pre_tac)),
      @tactics.try_tac(@logic.solve(arw([]))),
      @tactics.try_tac(@logic.solve(arw(stars))),
    ])
    let post_tac = seq([
      rw([thm("sd_after")] + unfold),
      focus_tac,
      rw(stars),
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(@tactics.strip_assume_tac),
      post_payload_tac,
    ])
    let safety = seq([
      @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
      @tactics.exists_tac(tm(g)),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @tactics.accept_tac(specs),
          seq([
            @tactics.match_mp_tac(thm("sl_conseq_g")),
            @tactics.exists_tac(fields[5]),
            @tactics.exists_tac(fields[7]),
            @tactics.exists_tac(fields[8]),
            @tactics.thenl(
              @tactics.repeat_tac(@tactics.conj_tac),
              @list.List([
                pre_tac,
                @tactics.accept_tac(safe),
                post_tac,
                @tactics.refl_tac,
                seq([rw([@lists.thm("LENGTH")]), strip, @int.asm_arith_tac]),
              ]),
            ),
          ]),
        ]),
      ),
    ])
    let termination = seq([
      @tactics.match_mp_tac(thm("sl_term_pre")),
      @tactics.exists_tac(fields[5]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([pre_tac, @tactics.accept_tac(term)]),
      ),
    ])
    seq([
      sd_fact(
        "sd_borrowed_ranges",
        [sd_memory, "(outside : \{heap})", "(rest : \{regions})"] +
        sd_borrowed.map(pr => word(pr.0)) +
        sd_borrowed.map(pr => "(\{pr.1} : \{bs})"),
        arw([]),
      ),
      sd_fact("sd_chunk_len_eq", ["(input : \{bs})", word("i"), word("n")], arw([])),
      @logic.have("LENGTH(\{chunk}) == val(\{word("n")})", arw([])),
      @logic.have("LENGTH(\{chunk}) < 2147483648", @int.asm_arith_tac),
      @tactics.exists_tac(@kernel.rand(@kernel.concl(term))),
      @tactics.conv_tac(@simp.rewr_conv(thm("sd_execution"))),
      @tactics.match_mp_tac(rule),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          safety,
          @tactics.thenl(@tactics.conj_tac, @list.List([termination, arw([])])),
        ]),
      ),
    ])
  }

  // Split `lc == f_locs(f) && gs == gvals(s,f) && ms == mem_length(...) && (∃ status output_rs, ...)`.
  let split_sd_after = (inner : @tactics.Tactic) => {
    @tactics.thenl(
      @tactics.repeat_tac(@tactics.conj_tac),
      @list.List([arw([]), arw([]), arw([]), inner]),
    )
  }

  // Unified postcondition closer for both NIL-output (trailer / early header exit) and
  // raw-output (body / post-header raw) steps. Never rewrites `chunk` inside `post(...)`.
  let close_out = (
    orig_pair : String,
    norm_pair : String,
    y_is_nil : Bool,
    needs_focus : Bool,
    shape_3_tac : @tactics.Tactic,
    post_call_tac : @tactics.Tactic,
  ) => {
    let rc_w = "FST(\{orig_pair})"
    let next_buf = "SND(\{orig_pair})"
    let y_term = if y_is_nil { "(NIL : \{bs})" } else { "(y : \{bs})" }
    let foc = if needs_focus {
      sd_rw_fact("crc_update_focus", [word("table"), "(crc : \{bs})"], arw([]))
    } else {
      @tactics.all_tac
    }
    let img_rws = (if y_is_nil { [thm("sd_dst_nil")] } else { [] }) + unfold
    let conj8_tac = if y_is_nil {
      seq([
        rw([thm("sd_dst_nil")]),
        @tactics.undisch_tac(tm("LENGTH(SND(\{norm_pair})) == LENGTH(\{sd_state})")),
        @tactics.disch_then(u => rw([u])),
      ])
    } else {
      seq([
        @tactics.mp_tac(at("sd_dst_length", ["(dst0 : \{bs})", word("off"), word("cap"), "(y : \{bs})"])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            sd_num_arith(),
            @tactics.disch_then(u_dst => {
              seq([
                @tactics.undisch_tac(tm("LENGTH(SND(\{norm_pair})) == LENGTH(\{sd_state})")),
                @tactics.disch_then(u_len => rw([u_len, u_dst])),
              ])
            }),
          ]),
        ),
      ])
    }
    split_sd_after(
      seq([
        sd_witness([rc_w, sd_cells(sd_live_cells(next_buf, y_term))]),
        @tactics.thenl(
          @tactics.repeat_tac(@tactics.conj_tac),
          @list.List([
            arw([]),
            seq([
              @logic.beta_goal(),
              shape_3_tac,
              @tactics.undisch_tac(tm("\{orig_pair} == \{norm_pair}")),
              @tactics.disch_then(u => seq([rw([u]), @tactics.assume_tac(u)])),
              sd_fact("length_take", [chunk, "sd_at(SND(\{norm_pair}),0)"], sd_num_arith()),
              sd_witness(["SND(\{norm_pair})", "take(sd_at(SND(\{norm_pair}),0),\{chunk})", y_term]),
              @tactics.thenl(
                @tactics.repeat_tac(@tactics.conj_tac),
                @list.List([
                  post_call_tac,
                  sd_num_arith(),
                  seq([rw([@lists.thm("LENGTH")]), sd_num_arith()]),
                  sd_num_arith(),
                  seq([
                    @tactics.undisch_tac(tm("LENGTH(take(sd_at(SND(\{norm_pair}),0),\{chunk})) == sd_at(SND(\{norm_pair}),0)")),
                    @tactics.disch_then(u => rw([u])),
                  ]),
                  seq([rw([@lists.thm("LENGTH")]), sd_num_arith()]),
                  sd_num_arith(),
                  conj8_tac,
                ]),
              ),
            ]),
            seq([
              rw(img_rws),
              foc,
              rw(stars),
              @tactics.first_assum(u => @tactics.accept_tac(u)),
            ]),
          ]),
        ),
      ]),
    )
  }

  let eof_eq_arw = (extra : Array[@kernel.Thm]) => {
    seq([
      @tactics.mp_tac(at("sd_eof_eq", [word("eof"), last])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([]),
          @tactics.disch_then(ue => {
            seq([
              @tactics.undisch_tac(tm("\{last} == (val(\{word("eof")}) == 1)")),
              @tactics.disch_then(_ => seq([arw([@words.thm("WORD_VAL")] + extra), arw([ue, @words.thm("WORD_VAL")] + extra)])),
            ])
          }),
        ]),
      ),
    ])
  }

  // 1 & 2: Zlib & Gzip trailer step totals
  for is_zlib in [true, false] {
    let tag = if is_zlib { "zlib" } else { "gzip" }
    let step_fn = "sd_\{tag}_trl_step"
    let trl_s = if is_zlib {
      "sd_zlib_trl_step(state,chunk,last)"
    } else {
      "sd_gzip_trl_step(state,chunk,last)"
    }
    let xs_eof = "sd_write(\{sd_cleared(sd_state)},20,\{word("eof")})"
    let raw_trl = "sd_trailer_\{tag}_out(\{xs_eof},(input : \{bs}),\{word("i")},\{word("n")},\{word("eof")})"
    run_lift(
      "sd_\{tag}_trailer_step_total",
      sd_framed_trl_stmt(is_zlib),
      seq([
        rw([thm(if is_zlib { "sd_zcall" } else { "sd_gcall" })]),
        strip,
        lift_framed(
          "sd_step_\{tag}_trailer_body_total",
          false,
          false,
          false,
          @tactics.all_tac,
          seq([
            sd_fact("sd_eof_preserves_hdr", [sd_state, word("eof")], @logic.solve(@int.asm_arith_tac)),
            sd_fact("sd_trailer_\{tag}_slice", [xs_eof, "(input : \{bs})", word("i"), word("n"), word("eof")], @logic.solve(@int.asm_arith_tac)),
            @logic.have(
              "\{raw_trl} == \{trl_s}",
              @logic.solve(seq([rw([thm(step_fn)]), eof_eq_arw([])])),
            ),
            @logic.have(
              "\{post}(val(FST(\{trl_s})),SND(\{trl_s}),take(sd_at(SND(\{trl_s}),0),\{chunk}),NIL)",
              @logic.solve(seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
            ),
            close_out(
              raw_trl,
              trl_s,
              true,
              false,
              seq([
                @logic.have(
                  "LENGTH(SND(\{trl_s})) == LENGTH(\{sd_state}) && sd_at(SND(\{trl_s}),0) <= val(\{word("n")}) && sd_at(SND(\{trl_s}),4) == 0",
                  seq([
                    sd_fact("sd_trailer_\{tag}_shape", [xs_eof, "(input : \{bs})", word("i"), word("n"), word("eof")], @int.asm_arith_tac),
                    @tactics.undisch_tac(tm("\{raw_trl} == \{trl_s}")),
                    @tactics.disch_then(u => rw([@equal.gsym(u)])),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.split_conjs(),
              ]),
              @tactics.first_assum(u => @tactics.accept_tac(u)),
            ),
          ]),
        ),
      ]),
    )
  }

  // 3 & 4: Zlib & Gzip body step totals
  for is_zlib in [true, false] {
    let tag = if is_zlib { "zlib" } else { "gzip" }
    let post_fn = "sd_\{tag}_post_raw"
    let xs_eof_l = "sd_write(\{sd_cleared(sd_state)},20,sd_eof_w(last))"
    let out_cl = "\{post_fn}(mid,word(0),y,chunk,word(0),word(LENGTH(chunk)),sd_eof_w(last),code)"
    let out_raw = "\{post_fn}((next : \{bs}),word(0),(y : \{bs}),(input : \{bs}),\{word("i")},\{word("n")},\{word("eof")},(code : Word[32]))"
    let out_norm = "\{post_fn}((next : \{bs}),word(0),(y : \{bs}),\{chunk},word(0),word(LENGTH(\{chunk})),sd_eof_w(\{last}),(code : Word[32]))"
    run_lift(
      "sd_\{tag}_body_step_total",
      sd_framed_body_stmt(is_zlib),
      seq([
        rw([thm(if is_zlib { "sd_zcall" } else { "sd_gcall" })]),
        strip,
        lift_framed(
          "sd_step_\{tag}_body_body_total",
          true,
          !is_zlib,
          true,
          @tactics.all_tac,
          seq([
            @logic.have(
              "∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, " +
              "sd_raw_answer(sd_rep,\{xs_eof_l},\{v},\{chunk},\{size},\{last},val(code),mid,x_raw,y) → " +
              "\{post}(val(FST(\{out_cl})),SND(\{out_cl}),take(sd_at(SND(\{out_cl}),0),\{chunk}),y)",
              seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])]),
            ),
            @logic.have(
              "LENGTH((next : \{bs})) == LENGTH(\{sd_state}) && sd_at(next,0) == LENGTH((x : \{bs})) && sd_at(next,4) == LENGTH((y : \{bs})) && LENGTH(x) <= LENGTH(\{chunk}) && LENGTH(y) <= val(\{word("cap")})",
              seq([
                @tactics.first_x_assum(u => {
                  if @logic.head_name(@kernel.concl(u)) == "sd_raw_answer" {
                    @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_raw_answer")]))(u))
                  } else {
                    @tactics.no_tac
                  }
                }),
                sd_fact("sd_eof_preserves_hdr", [sd_state, word("eof")], @int.asm_arith_tac),
                @int.asm_arith_tac,
              ]),
            ),
            @logic.split_conjs(),
            sd_fact("sd_\{tag}_post_raw_slice", ["(next : \{bs})", word("word(0)"), "(y : \{bs})", "(input : \{bs})", word("i"), word("n"), word("eof"), "(code : Word[32])"], seq([rw([@words.thm("VAL_WORD_0")]), @int.asm_arith_tac])),
            @logic.have(
              "\{out_raw} == \{out_norm}",
              @logic.solve(eof_eq_arw([])),
            ),
            close_out(
              out_raw,
              out_norm,
              false,
              !is_zlib,
              seq([
                @logic.have(
                  "LENGTH(SND(\{out_norm})) == LENGTH(\{sd_state}) && sd_at(SND(\{out_norm}),0) <= val(\{word("n")}) && sd_at(SND(\{out_norm}),4) == LENGTH((y : \{bs}))",
                  seq([
                    sd_fact("sd_\{tag}_post_raw_shape", ["(next : \{bs})", word("word(0)"), "(y : \{bs})", "(input : \{bs})", word("i"), word("n"), word("eof"), "(code : Word[32])"], seq([rw([@words.thm("VAL_WORD_0")]), @int.asm_arith_tac])),
                    @tactics.undisch_tac(tm("\{out_raw} == \{out_norm}")),
                    @tactics.disch_then(u => rw([@equal.gsym(u)])),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.split_conjs(),
              ]),
              seq([
                @tactics.first_assum(u => @tactics.match_mp_tac(u)),
                @tactics.exists_tac(tm("(x : \{bs})")),
                @tactics.mp_tac(at("sd_eof_eq", [word("eof"), last])),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    arw([]),
                    @tactics.disch_then(ue => {
                      seq([
                        @tactics.undisch_tac(tm("\{chunk} == take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))")),
                        @tactics.undisch_tac(tm("\{size} == val(\{word("cap")})")),
                        @tactics.undisch_tac(tm("\{last} == (val(\{word("eof")}) == 1)")),
                        @tactics.disch_then(u3 => {
                          @tactics.disch_then(u2 => {
                            @tactics.disch_then(u1 => {
                              seq([
                                rw([@equal.gsym(ue)]),
                                rw([u1, u2, u3]),
                                @tactics.first_assum(u => @tactics.accept_tac(u)),
                              ])
                            })
                          })
                        }),
                      ])
                    }),
                  ]),
                ),
              ]),
            ),
          ]),
        ),
      ]),
    )
  }

  // 5 & 6: Zlib & Gzip header step totals
  for is_zlib in [true, false] {
    let tag = if is_zlib { "zlib" } else { "gzip" }
    let post_fn = "sd_\{tag}_post_raw"
    let hdr_s = if is_zlib {
      "sd_zlib_hdr_step(state,dopt,chunk,last)"
    } else {
      "sd_gzip_hdr_step(state,chunk,last)"
    }
    let xs_eof = "sd_write(\{sd_cleared(sd_state)},20,\{word("eof")})"
    let hdr_raw = if is_zlib {
      "sd_zlib_hdr_out(\{xs_eof},(input : \{bs}),\{word("i")},\{word("n")},(data : \{bs}),\{word("has")},\{word("eof")})"
    } else {
      "sd_gzip_hdr_out(\{xs_eof},(input : \{bs}),\{word("i")},\{word("n")},\{word("eof")})"
    }
    let out_cl = "\{post_fn}(mid,word(sd_at(SND(\{hdr_s}),0)),y,chunk,word(0),word(LENGTH(chunk)),sd_eof_w(last),code)"
    let out_raw = "\{post_fn}((next : \{bs}),word(sd_at(SND(\{hdr_raw}),0)),(y : \{bs}),(input : \{bs}),\{word("i")},\{word("n")},\{word("eof")},(code : Word[32]))"
    let out_norm = "\{post_fn}((next : \{bs}),word(sd_at(SND(\{hdr_s}),0)),(y : \{bs}),\{chunk},word(0),word(LENGTH(\{chunk})),sd_eof_w(\{last}),(code : Word[32]))"
    let zval_hdr_eq = "val((word(sd_at(SND(\{hdr_raw}),0)) : Word[32])) == sd_at(SND(\{hdr_raw}),0)"
    let hdr_eq_tac = seq([
      if is_zlib {
        sd_fact("sd_zlib_hdr_slice", [xs_eof, "(input : \{bs})", word("i"), word("n"), "(data : \{bs})", word("has"), word("eof"), dopt], arw([]))
      } else {
        seq([
          sd_fact("sd_eof_preserves_hdr", [sd_state, word("eof")], @int.asm_arith_tac),
          sd_fact("sd_gzip_hdr_slice", [xs_eof, "(input : \{bs})", word("i"), word("n"), word("eof")], @int.asm_arith_tac),
        ])
      },
      @logic.have(
        "\{hdr_raw} == \{hdr_s}",
        @logic.solve(seq([rw([thm("sd_\{tag}_hdr_step")]), eof_eq_arw([])])),
      ),
    ])
    let opt_data_lt_tac = if is_zlib {
      @logic.have(
        "LENGTH(sd_opt_data(\{dopt})) < 2147483648",
        @logic.solve(
          @tactics.thenl(
            @tactics.strip_assume_tac(@bool.ispec(tm(dopt), @ind_types.cases("option"))),
            @list.List([
              seq([@tactics.pop_assum(h => rw([h, thm("sd_opt_data"), @lists.thm("LENGTH")])), @int.arith_tac]),
              @tactics.pop_assum(hd => {
                let a_tm = @kernel.rand(@equal.rhs(@kernel.concl(hd)))
                seq([
                  rw([hd, thm("sd_opt_data")]),
                  @tactics.first_assum(imp => {
                    if @basics.is_forall(@kernel.concl(imp)) && @basics.is_imp(@basics.dest_forall(@kernel.concl(imp)).1) {
                      let eq_da = @bool.mp(@bool.ispec(a_tm, imp), hd)
                      arw([@equal.gsym(eq_da)])
                    } else {
                      @tactics.no_tac
                    }
                  }),
                ])
              }),
            ]),
          ),
        ),
      )
    } else {
      @tactics.all_tac
    }
    run_lift(
      "sd_\{tag}_header_step_total",
      sd_framed_hdr_stmt(is_zlib),
      seq([
        rw([thm(if is_zlib { "sd_zcall" } else { "sd_gcall" })]),
        strip,
        lift_framed(
          "sd_step_\{tag}_header_body_total",
          true,
          !is_zlib,
          true,
          (g => {
            if !is_zlib && @logic.head_name(g.1) == "sd_gh_valid" {
              seq([
                @tactics.undisch_tac(tm("sd_gh_valid(\{sd_state},0,word(sd_at(\{sd_state},12)),word(sd_at(\{sd_state},120)),word(0))")),
                rw([thm("sd_gh_valid"), @arith.thm("LE_0")]),
              ])(g)
            } else if @basics.is_imp(g.1) {
              seq([
                opt_data_lt_tac,
                hdr_eq_tac,
                @logic.have(
                  "(FST(\{hdr_s}) == word(0) → sd_running_rep(SND(\{hdr_s}),\{v}) && sd_at(SND(\{hdr_s}),0) <= LENGTH(\{chunk}) && LENGTH(SND(\{hdr_s})) == LENGTH(\{sd_state}) && " +
                  "(∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, " +
                  "sd_raw_answer(sd_rep,SND(\{hdr_s}),\{v},drop(sd_at(SND(\{hdr_s}),0),\{chunk}),\{size},\{last},val(code),mid,x_raw,y) → " +
                  "\{post}(val(FST(\{out_cl})),SND(\{out_cl}),take(sd_at(SND(\{out_cl}),0),\{chunk}),y))) && " +
                  "(!(FST(\{hdr_s}) == word(0)) → \{post}(val(FST(\{hdr_s})),SND(\{hdr_s}),take(sd_at(SND(\{hdr_s}),0),\{chunk}),NIL))",
                  seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])]),
                ),
                @logic.split_conjs(),
                @tactics.disch_tac,
                @logic.have(
                  "FST(\{hdr_s}) == word(0)",
                  seq([
                    @tactics.undisch_tac(tm("FST(\{hdr_raw}) == word(0)")),
                    @tactics.undisch_tac(tm("\{hdr_raw} == \{hdr_s}")),
                    @tactics.disch_then(uh => seq([rw([uh]), @tactics.disch_then(u => @tactics.accept_tac(u))])),
                  ]),
                ),
                @logic.have(
                  "sd_running_rep(SND(\{hdr_s}),\{v}) && sd_at(SND(\{hdr_s}),0) <= LENGTH(\{chunk}) && LENGTH(SND(\{hdr_s})) == LENGTH(\{sd_state}) && " +
                  "(∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, " +
                  "sd_raw_answer(sd_rep,SND(\{hdr_s}),\{v},drop(sd_at(SND(\{hdr_s}),0),\{chunk}),\{size},\{last},val(code),mid,x_raw,y) → " +
                  "\{post}(val(FST(\{out_cl})),SND(\{out_cl}),take(sd_at(SND(\{out_cl}),0),\{chunk}),y))",
                  seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), @tactics.first_assum(u => @tactics.accept_tac(u))]),
                ),
                @logic.split_conjs(),
                @tactics.undisch_tac(tm("\{hdr_raw} == \{hdr_s}")),
                @tactics.disch_then(uh => rw([uh])),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
                sd_num_arith(),
              ])(g)
            } else {
              @tactics.no_tac(g)
            }
          }),
          seq([
            opt_data_lt_tac,
            @logic.have(
              "(FST(\{hdr_s}) == word(0) → sd_running_rep(SND(\{hdr_s}),\{v}) && sd_at(SND(\{hdr_s}),0) <= LENGTH(\{chunk}) && LENGTH(SND(\{hdr_s})) == LENGTH(\{sd_state}) && " +
              "(∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, " +
              "sd_raw_answer(sd_rep,SND(\{hdr_s}),\{v},drop(sd_at(SND(\{hdr_s}),0),\{chunk}),\{size},\{last},val(code),mid,x_raw,y) → " +
              "\{post}(val(FST(\{out_cl})),SND(\{out_cl}),take(sd_at(SND(\{out_cl}),0),\{chunk}),y))) && " +
              "(!(FST(\{hdr_s}) == word(0)) → \{post}(val(FST(\{hdr_s})),SND(\{hdr_s}),take(sd_at(SND(\{hdr_s}),0),\{chunk}),NIL))",
              seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])]),
            ),
            @logic.split_conjs(),
            hdr_eq_tac,
            @tactics.thenl(
              @class.asm_cases_tac(tm("FST(\{hdr_raw}) == word(0)")),
              @list.List([
                seq([
                  // Case FST(hdr_raw) == word(0)
                  @tactics.pop_assum(h_cond => {
                    @tactics.first_x_assum(u => {
                      if @logic.head_name(@kernel.concl(u)) == "COND" {
                        seq([
                          @tactics.strip_assume_tac(@simp.rewrite_rule(ths([h_cond]))(u)),
                          @tactics.assume_tac(h_cond),
                        ])
                      } else {
                        @tactics.no_tac
                      }
                    })
                  }),
                  @logic.have(
                    "FST(\{hdr_s}) == word(0)",
                    seq([
                      @tactics.undisch_tac(tm("FST(\{hdr_raw}) == word(0)")),
                      @tactics.undisch_tac(tm("\{hdr_raw} == \{hdr_s}")),
                      @tactics.disch_then(uh => seq([rw([uh]), @tactics.disch_then(u => @tactics.accept_tac(u))])),
                    ]),
                  ),
                  @logic.have(
                    "sd_running_rep(SND(\{hdr_s}),\{v}) && sd_at(SND(\{hdr_s}),0) <= LENGTH(\{chunk}) && LENGTH(SND(\{hdr_s})) == LENGTH(\{sd_state}) && " +
                    "(∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, " +
                    "sd_raw_answer(sd_rep,SND(\{hdr_s}),\{v},drop(sd_at(SND(\{hdr_s}),0),\{chunk}),\{size},\{last},val(code),mid,x_raw,y) → " +
                    "\{post}(val(FST(\{out_cl})),SND(\{out_cl}),take(sd_at(SND(\{out_cl}),0),\{chunk}),y))",
                    seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), @tactics.first_assum(u => @tactics.accept_tac(u))]),
                  ),
                  @logic.split_conjs(),
                  @logic.have(
                    "LENGTH((next : \{bs})) == LENGTH(\{sd_state}) && sd_at(next,0) == LENGTH((x : \{bs})) && sd_at(next,4) == LENGTH((y : \{bs})) && LENGTH(x) <= LENGTH(\{chunk})-sd_at(SND(\{hdr_s}),0) && LENGTH(y) <= val(\{word("cap")})",
                    seq([
                      @tactics.first_x_assum(u => {
                        if @logic.head_name(@kernel.concl(u)) == "sd_raw_answer" {
                          @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_raw_answer")]))(u))
                        } else {
                          @tactics.no_tac
                        }
                      }),
                      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("length_drop")]))),
                      @tactics.first_x_assum(u => {
                        if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(hdr_raw)) {
                          seq([
                            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))),
                            @tactics.assume_tac(u),
                          ])
                        } else {
                          @tactics.no_tac
                        }
                      }),
                      sd_num_arith(),
                    ]),
                  ),
                  @logic.split_conjs(),
                  sd_fact(
                    "zval",
                    ["sd_at(SND(\{hdr_raw}),0)"],
                    seq([
                      @tactics.undisch_tac(tm("\{hdr_raw} == \{hdr_s}")),
                      @tactics.disch_then(uh => rw([uh])),
                      sd_num_arith(),
                    ]),
                  ),
                  sd_fact(
                    "sd_\{tag}_post_raw_slice",
                    ["(next : \{bs})", word("word(sd_at(SND(\{hdr_raw}),0))"), "(y : \{bs})", "(input : \{bs})", word("i"), word("n"), word("eof"), "(code : Word[32])"],
                    seq([
                      @tactics.undisch_tac(tm(zval_hdr_eq)),
                      @tactics.undisch_tac(tm("\{hdr_raw} == \{hdr_s}")),
                      @tactics.disch_then(uh => @tactics.disch_then(uz => rw([uz, uh]))),
                      sd_num_arith(),
                    ]),
                  ),
                  @logic.have(
                    "\{out_raw} == \{out_norm}",
                    @logic.solve(
                      seq([
                        @tactics.mp_tac(at("sd_eof_eq", [word("eof"), last])),
                        @tactics.thenl(
                          @tactics.ants_tac,
                          @list.List([
                            arw([]),
                            @tactics.disch_then(ue => {
                              seq([
                                @tactics.undisch_tac(tm("\{last} == (val(\{word("eof")}) == 1)")),
                                @tactics.undisch_tac(tm("\{hdr_raw} == \{hdr_s}")),
                                @tactics.disch_then(uh => {
                                  @tactics.disch_then(_ => {
                                    seq([
                                      @tactics.first_assum(u => {
                                        if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(out_raw)) {
                                          rw([u])
                                        } else {
                                          @tactics.no_tac
                                        }
                                      }),
                                      rw([uh]),
                                      arw([ue, @words.thm("WORD_VAL")]),
                                    ])
                                  })
                                }),
                              ])
                            }),
                          ]),
                        ),
                      ]),
                    ),
                  ),
                  close_out(
                    out_raw,
                    out_norm,
                    false,
                    !is_zlib,
                    seq([
                      @logic.have(
                        "LENGTH(SND(\{out_norm})) == LENGTH(\{sd_state}) && sd_at(SND(\{out_norm}),0) <= val(\{word("n")}) && sd_at(SND(\{out_norm}),4) == LENGTH((y : \{bs}))",
                        seq([
                          sd_fact(
                            "sd_\{tag}_post_raw_shape",
                            ["(next : \{bs})", word("word(sd_at(SND(\{hdr_raw}),0))"), "(y : \{bs})", "(input : \{bs})", word("i"), word("n"), word("eof"), "(code : Word[32])"],
                            seq([
                              @tactics.undisch_tac(tm(zval_hdr_eq)),
                              @tactics.undisch_tac(tm("\{hdr_raw} == \{hdr_s}")),
                              @tactics.disch_then(uh => @tactics.disch_then(uz => rw([uz, uh]))),
                              sd_num_arith(),
                            ]),
                          ),
                          @tactics.undisch_tac(tm("\{out_raw} == \{out_norm}")),
                          @tactics.disch_then(u => rw([@equal.gsym(u)])),
                          sd_num_arith(),
                        ]),
                      ),
                      @logic.split_conjs(),
                    ]),
                    seq([
                      @tactics.first_assum(u => @tactics.match_mp_tac(u)),
                      @tactics.exists_tac(tm("(x : \{bs})")),
                      @tactics.undisch_tac(tm("\{hdr_raw} == \{hdr_s}")),
                      @tactics.undisch_tac(tm("\{chunk} == take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))")),
                      @tactics.undisch_tac(tm("\{size} == val(\{word("cap")})")),
                      @tactics.undisch_tac(tm("\{last} == (val(\{word("eof")}) == 1)")),
                      @tactics.disch_then(u3 => {
                        @tactics.disch_then(u2 => {
                          @tactics.disch_then(u1 => {
                            @tactics.disch_then(uh => {
                              seq([
                                rw([@equal.gsym(uh)]),
                                rw([u1, u2, u3]),
                                @tactics.first_assum(u => @tactics.accept_tac(u)),
                              ])
                            })
                          })
                        })
                      }),
                    ]),
                  ),
                ]),
                seq([
                  // Case !(FST(hdr_raw) == word(0))
                  @tactics.pop_assum(h_cond => {
                    @tactics.first_x_assum(u => {
                      if @logic.head_name(@kernel.concl(u)) == "COND" {
                        seq([
                          @tactics.strip_assume_tac(@simp.rewrite_rule(ths([h_cond]))(u)),
                          @tactics.assume_tac(h_cond),
                        ])
                      } else {
                        @tactics.no_tac
                      }
                    })
                  }),
                  @logic.have(
                    "!(FST(\{hdr_s}) == word(0))",
                    seq([
                      @tactics.undisch_tac(tm("!(FST(\{hdr_raw}) == word(0))")),
                      @tactics.undisch_tac(tm("\{hdr_raw} == \{hdr_s}")),
                      @tactics.disch_then(uh => seq([rw([uh]), @tactics.disch_then(u => @tactics.accept_tac(u))])),
                    ]),
                  ),
                  @logic.have(
                    "\{post}(val(FST(\{hdr_s})),SND(\{hdr_s}),take(sd_at(SND(\{hdr_s}),0),\{chunk}),NIL)",
                    seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), @tactics.first_assum(u => @tactics.accept_tac(u))]),
                  ),
                  close_out(
                    hdr_raw,
                    hdr_s,
                    true,
                    !is_zlib,
                    seq([
                      @logic.have(
                        "LENGTH(SND(\{hdr_s})) == LENGTH(\{sd_state}) && sd_at(SND(\{hdr_s}),0) <= val(\{word("n")}) && sd_at(SND(\{hdr_s}),4) == 0",
                        seq([
                          sd_fact("sd_eof_preserves_hdr", [sd_state, word("eof")], sd_num_arith()),
                          if is_zlib {
                            seq([
                              sd_fact("sd_zlib_hdr_shape", [xs_eof, "(input : \{bs})", word("i"), word("n"), "(data : \{bs})", word("has"), word("eof")], sd_num_arith()),
                              @tactics.undisch_tac(tm("\{hdr_raw} == \{hdr_s}")),
                              @tactics.disch_then(uh => rw([@equal.gsym(uh)])),
                              sd_num_arith(),
                            ])
                          } else {
                            seq([
                              sd_fact("sd_gzip_hdr_shape", [xs_eof, chunk, word("eof")], sd_num_arith()),
                              @logic.have(
                                "sd_gzip_hdr_out(\{xs_eof},\{chunk},word(0),word(LENGTH(\{chunk})),\{word("eof")}) == \{hdr_s}",
                                seq([rw([thm("sd_gzip_hdr_step")]), eof_eq_arw([])]),
                              ),
                              @tactics.undisch_tac(tm("sd_gzip_hdr_out(\{xs_eof},\{chunk},word(0),word(LENGTH(\{chunk})),\{word("eof")}) == \{hdr_s}")),
                              @tactics.disch_then(ug => rw([@equal.gsym(ug)])),
                              sd_num_arith(),
                            ])
                          },
                        ]),
                      ),
                      @logic.split_conjs(),
                    ]),
                    @tactics.first_assum(u => @tactics.accept_tac(u)),
                  ),
                ]),
              ]),
            ),
          ]),
        ),
      ]),
    )
  }
}

///|
/// Shared pure-HOL framing bridge helpers (for both Zlib and Gzip drivers):
/// write preservation up to offset 40, `sd_common`/`sd_private`/`sd_rep` write
/// lemmas, queue/rank lemmas, Adler-32 properties, and fixed-length shift lemmas.
fn sd_framed_shared_bridge() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let s = "(state : \{bs})"
  let aa = "(a : Num)"
  let xw = word("x")
  let write = "sd_write(\{s},\{aa},\{xw})"
  let env = "∀ state : \{bs}, ∀ a : Num, ∀ x : Word[32], "
  let safe40 = "120 <= LENGTH(state) && a+4 <= 40"

  let _ = lemma(
    "sd_write_high_bits_40",
    "∀ n : Num, " + env + "∀ p : Num, \{safe40} && 8*40 <= p → le_bits(\{write},p,n) == le_bits(state,p,n)",
    seq([
      @nums.induct_tac,
      rw([thm("le_bits")]),
      gen,
      @tactics.disch_then(@tactics.strip_assume_tac),
      @logic.have(
        "8*40 <= (p : Num)+1 && \{aa}+4 <= DIV(p,8)",
        seq([
          @tactics.mp_tac(@bool.ispecl(@list.List([tm("(p : Num)"), tm("8")]), a("DIVISION"))),
          rw([arith("!(8 == 0)")]),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.split_conjs(),
      sd_fact("sd_write_later", [s, aa, xw, "DIV((p : Num),8)"], @int.asm_arith_tac),
      @simp.asm_simp_tac(ths([thm("stream_bit")])),
    ]),
  )
  let _ = lemma(
    "sd_write_ring_40",
    env + "\{safe40} → sd_ring(\{write}) == sd_ring(state)",
    seq([
      gen,
      @tactics.disch_tac,
      rw([@class.thm("FUN_EQ_THM"), thm("sd_ring")]),
      gen,
      @tactics.match_mp_tac(thm("sd_write_later")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_write_widths_40",
    env + "∀ base : Num, \{safe40} && 256 <= base → (∀ lens : \{sd_ns}, sd_widths(\{write},base,lens) == sd_widths(state,base,lens))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.have(
        "∀ i : Num, EL((base : Num)+i,\{write}) == EL(base+i,state)",
        seq([gen, @tactics.match_mp_tac(thm("sd_write_later")), @int.asm_arith_tac]),
      ),
      arw([thm("sd_widths"), thm("zbyte")]),
    ]),
  )
  let _ = lemma(
    "sd_write_tree_40",
    env + "∀ base : Num, \{safe40} && 640 <= base → (∀ lens : \{sd_ns}, ∀ limit : Num, sd_canonical(\{write},base,lens,limit) == sd_canonical(state,base,lens,limit))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.have(
        "∀ i : Num, ∀ n : Num, le_bits(\{write},8*((base : Num)+i),n) == le_bits(state,8*(base+i),n)",
        seq([gen, @tactics.match_mp_tac(thm("sd_write_high_bits_40")), @int.asm_arith_tac]),
      ),
      @logic.have(
        "le_bits(\{write},8*(base : Num),32) == le_bits(state,8*base,32)",
        seq([@tactics.match_mp_tac(thm("sd_write_high_bits_40")), @int.asm_arith_tac]),
      ),
      arw([thm("sd_canonical"), thm("sd_at"), @equal.gsym(a("ADD_ASSOC"))]),
    ]),
  )

  let cp_cells = [12, 16, 20, 24, 28, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 108, 116]
  let _ = lemma(
    "sd_common_private_write",
    env +
    "140 <= LENGTH(state) && !(sd_at(state,24) == 0) && " +
    "(a == 0 || a == 4 || a == 8 || a == 32 || a == 36 || a == 120 || a == 124 || a == 128 || a == 132 || a == 136) → " +
    "sd_common(\{write}) == sd_common(state) && sd_private(\{write}) == sd_private(state)",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      seq(cp_cells.map(c => sd_fact("sd_write_other32", [s, aa, xw, c.to_string()], @int.asm_arith_tac))),
      arw([thm("sd_common"), thm("sd_private")]),
    ]),
  )
  let cp_close = seq([
    @tactics.undisch_tac(tm("sd_common(\{s})")),
    @tactics.undisch_tac(tm("sd_private(\{s})")),
    arw([thm("sd_common"), thm("sd_private")]),
    @tactics.disch_tac,
    @logic.split_conjs(),
    @tactics.disch_tac,
    @logic.split_conjs(),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
    @tactics.try_tac(@logic.solve(arw([]))),
    @int.asm_arith_tac,
  ])
  let _ = lemma(
    "sd_common_private_write12",
    "∀ state : \{bs}, ∀ x : Word[32], 140 <= LENGTH(state) && sd_common(state) && sd_private(state) && 1 <= val(x) && val(x) <= 22 → " +
    "sd_common(sd_write(state,12,x)) && sd_private(sd_write(state,12,x))",
    seq([
      strip,
      sd_fact("sd_write_view", [s, "12", xw], @int.asm_arith_tac),
      seq(
        ([8, 16, 20, 24, 28, 36, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 108, 116]).map(c => {
          sd_fact("sd_write_other32", [s, "12", xw, c.to_string()], @int.asm_arith_tac)
        }),
      ),
      cp_close,
    ]),
  )
  let _ = lemma(
    "sd_common_private_write20",
    "∀ state : \{bs}, ∀ x : Word[32], 140 <= LENGTH(state) && sd_common(state) && sd_private(state) && val(x) <= 1 → " +
    "sd_common(sd_write(state,20,x)) && sd_private(sd_write(state,20,x))",
    seq([
      strip,
      sd_fact("sd_write_view", [s, "20", xw], @int.asm_arith_tac),
      seq(
        ([8, 12, 16, 24, 28, 36, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 108, 116]).map(c => {
          sd_fact("sd_write_other32", [s, "20", xw, c.to_string()], @int.asm_arith_tac)
        }),
      ),
      cp_close,
    ]),
  )
  let _ = lemma(
    "sd_common_private_write44",
    "∀ state : \{bs}, ∀ x : Word[32], 140 <= LENGTH(state) && sd_common(state) && sd_private(state) && sd_at(state,24) == 1 && 1 <= val(x) && val(x) <= 32768 → " +
    "sd_common(sd_write(state,44,x)) && sd_private(sd_write(state,44,x))",
    seq([
      strip,
      sd_fact("sd_write_view", [s, "44", xw], @int.asm_arith_tac),
      seq(
        ([8, 12, 16, 20, 24, 28, 36, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 108, 116]).map(c => {
          sd_fact("sd_write_other32", [s, "44", xw, c.to_string()], @int.asm_arith_tac)
        }),
      ),
      cp_close,
    ]),
  )

  let rep_cells = [12, 16, 24, 32, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116]
  let res_deps = [
    "sd_residual", "sd_history", "sd_command",
    "sd_header_prefix", "sd_token_prefix", "sd_distance_prefix", "sd_alphabets",
    "sd_stored_prefix", "sd_dynamic_prefix", "sd_rle_prefix", "sd_field_prefix",
    "sd_code_prefix",
  ].map(thm)
  let _ = lemma(
    "sd_residual_write_0_36",
    "∀ state : \{bs}, ∀ v : StreamDecState, ∀ seed : \{bs}, ∀ c : \{bs}, ∀ out : \{bs}, ∀ a : Num, ∀ x : Word[32], " +
    "120 <= LENGTH(state) && (a == 0 || a == 36) → " +
    "(sd_residual(sd_write(state,a,x),v,seed,c,out) == sd_residual(state,v,seed,c,out))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      seq(rep_cells.map(c => sd_fact("sd_write_other32", [s, aa, xw, c.to_string()], @int.asm_arith_tac))),
      sd_fact("sd_write_ring_40", [s, aa, xw], @int.asm_arith_tac),
      sd_fact("sd_write_widths_40", [s, aa, xw, "256"], @int.asm_arith_tac),
      sd_fact("sd_write_widths_40", [s, aa, xw, "576"], @int.asm_arith_tac),
      sd_fact("sd_write_tree_40", [s, aa, xw, "640"], @int.asm_arith_tac),
      sd_fact("sd_write_tree_40", [s, aa, xw, "4096"], @int.asm_arith_tac),
      sd_fact("sd_write_tree_40", [s, aa, xw, "5120"], @int.asm_arith_tac),
      arw(res_deps),
    ]),
  )
  let _ = lemma(
    "sd_rep_write_0_36",
    "∀ state : \{bs}, ∀ v : StreamDecState, ∀ a : Num, ∀ x : Word[32], " +
    "sd_rep(state,v) && !(sd_at(state,24) == 0) && (a == 0 || a == 36) → sd_rep(sd_write(state,a,x),v)",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      @tactics.first_x_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_rep" {
          let cs = sd_fields(@simp.rewrite_rule(ths([thm("sd_rep")]))(u))
          seq(cs[:cs.length() - 1].to_owned().map(t => @tactics.assume_tac(t)) + [@tactics.strip_assume_tac(cs[cs.length() - 1])])
        } else {
          @tactics.no_tac
        }
      }),
      sd_fact("sd_write_view", [s, aa, xw], @int.asm_arith_tac),
      sd_fact("sd_common_private_write", [s, aa, xw], @int.asm_arith_tac),
      seq(rep_cells.map(c => sd_fact("sd_write_other32", [s, aa, xw, c.to_string()], @int.asm_arith_tac))),
      @logic.have("!(sd_at(\{s},12) == 1) && !(sd_at(state,12) == 10) && !(sd_at(state,12) == 11)", @int.asm_arith_tac),
      @logic.split_conjs(),
      @logic.have(
        "sd_valid(sd_write(\{s},\{aa},\{xw}))",
        seq([
          @tactics.undisch_tac(tm("sd_valid(\{s})")),
          arw([thm("sd_valid")]),
          @tactics.disch_then(u => @tactics.accept_tac(u)),
        ]),
      ),
      rw([thm("sd_rep")]),
      arw([]),
      @tactics.first_x_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_residual" {
          let ps = parts(@kernel.concl(u))
          let w_seed = ps[2]
          let w_c = ps[3]
          let w_out = ps[4]
          seq([
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([tm(s), tm("(v : StreamDecState)"), w_seed, w_c, w_out, tm(aa), tm(xw)]),
                thm("sd_residual_write_0_36"),
              ),
            ),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                @int.asm_arith_tac,
                @tactics.disch_then(eq_res => {
                  seq([
                    @tactics.exists_tac(w_seed),
                    @tactics.exists_tac(w_c),
                    @tactics.exists_tac(w_out),
                    rw([eq_res]),
                    @tactics.accept_tac(u),
                  ])
                }),
              ]),
            ),
          ])
        } else {
          @tactics.no_tac
        }
      }),
    ]),
    kind="lemma",
  )

  let _ = lemma(
    "sd_take_add",
    "∀ m : Num, ∀ n : Num, ∀ xs : \{bs}, APPEND(take(m,xs),take(n,drop(m,xs))) == take(m+n,xs)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([@wasm.thm("take"), @wasm.thm("drop"), l("APPEND"), a("ADD_CLAUSES")]),
        seq([
          gen,
          @tactics.struct_cases_tac(@bool.ispec(tm("(xs : \{bs})"), @ind_types.cases("list"))),
          rw([@wasm.thm("take"), @wasm.thm("drop"), thm("sd_take_nil"), l("APPEND"), a("ADD_CLAUSES")]),
          arw([@wasm.thm("take"), @wasm.thm("drop"), l("APPEND"), a("ADD_CLAUSES")]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_take_all",
    "∀ xs : \{bs}, take(LENGTH(xs),xs) == xs",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([l("LENGTH"), @wasm.thm("take")]),
        seq([gen, arw([l("LENGTH"), @wasm.thm("take")])]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_eof_w_props",
    "∀ last : Bool, val(sd_eof_w(last)) <= 1 && (sd_eof_w(last) == word(0) == !last) && val(sd_eof_w(last)) == (if last { 1 } else { 0 })",
    seq([
      gen,
      @class.bool_cases_tac(tm("(last : Bool)")),
      rw([thm("sd_eof_w")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "sd_append_chunk",
    "∀ c : \{bs}, ∀ ch : \{bs}, ∀ xp : \{bs}, ∀ sl : \{bs}, ∀ rhs : \{bs}, " +
    "ch == APPEND(xp,sl) && APPEND(c,xp) == rhs → APPEND(c,ch) == APPEND(rhs,sl)",
    seq([strip, arw([l("APPEND_ASSOC")])]),
  )
  let cs = "(cs : \{sd_queue})"
  let _ = lemma(
    "sd_queue_starve_lt",
    "∀ cs : \{sd_queue}, ∀ last : Bool, sd_legal(cs,last) && !last → " +
    "!(cs == NIL) && LENGTH(stream_queue(cs,false,LENGTH(dec_offer(cs)))) < LENGTH(cs) && " +
    "LENGTH(stream_flat(stream_queue(cs,false,LENGTH(dec_offer(cs))))) <= LENGTH(stream_flat(cs))",
    seq([
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm(cs), @ind_types.cases("list"))),
      rw([
        thm("sd_legal"),
        thm("stream_queue"),
        thm("stream_flat"),
        l("LENGTH"),
        l("TL"),
        l("NOT_CONS_NIL"),
        l("LENGTH_APPEND"),
      ]),
      strip,
      @tactics.try_tac(@logic.solve(seq([@tactics.undisch_tac(tm("(last : Bool)")), arw([])]))),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_queue_true_le",
    "∀ cs : \{sd_queue}, ∀ k : Num, " +
    "LENGTH(stream_queue(cs,true,k)) <= LENGTH(cs) && " +
    "LENGTH(stream_flat(stream_queue(cs,true,k))) <= LENGTH(stream_flat(cs)) && " +
    "(k <= LENGTH(dec_offer(cs)) → LENGTH(stream_flat(stream_queue(cs,true,k)))+k == LENGTH(stream_flat(cs)))",
    seq([
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm(cs), @ind_types.cases("list"))),
      rw([
        thm("stream_queue"),
        thm("stream_flat"),
        thm("dec_offer"),
        l("LENGTH"),
        l("HD"),
        l("TL"),
        l("NOT_CONS_NIL"),
        l("LENGTH_APPEND"),
        thm("length_drop"),
      ]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_queue_eof_nil",
    "∀ cs : \{sd_queue}, ∀ last : Bool, sd_legal(cs,last) && last → stream_flat(stream_queue(cs,true,LENGTH(dec_offer(cs)))) == NIL",
    seq([rw([thm("sd_legal")]), strip, @tactics.first_assum(@tactics.match_mp_tac), arw([])]),
  )
  let _ = lemma(
    "sd_raw_from_hdr_rank",
    "∀ seed : \{bs}, ∀ win : Num, ∀ cs : \{sd_queue}, ∀ last : Bool, ∀ size : Num, ∀ rc : Num, " +
    "∀ x_hdr : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, " +
    "sd_legal(cs,last) && 0 < size && LENGTH(x_hdr) <= LENGTH(dec_offer(cs)) && x_hdr == take(LENGTH(x_hdr),dec_offer(cs)) && " +
    "dec_step(dec_start_win(seed,win),drop(LENGTH(x_hdr),dec_offer(cs)),size,last,rc,x_raw,y,t) && (rc == 1 || rc == 2) → " +
    "APPEND(APPEND(x_hdr,x_raw),stream_flat(stream_queue(cs,rc == 2,LENGTH(APPEND(x_hdr,x_raw))))) == stream_flat(cs) && " +
    "dec_rank(t,stream_queue(cs,rc == 2,LENGTH(APPEND(x_hdr,x_raw)))) <= LENGTH(cs)+2064*LENGTH(stream_flat(cs))",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      @tactics.first_x_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "dec_step" {
          seq(
            sd_fields(
              @simp.rewrite_rule(ths([thm("dec_step"), thm("dec_update"), thm("dec_start_win"), thm("dec_credit")]))(u),
            ).map(t => @tactics.assume_tac(t)),
          )
        } else {
          @tactics.no_tac
        }
      }),
      @logic.have(
        "LENGTH(APPEND((x_hdr : \{bs}),(x_raw : \{bs}))) == LENGTH(x_hdr)+LENGTH(x_raw) && LENGTH(x_hdr)+LENGTH(x_raw) <= LENGTH(dec_offer(\{cs}))",
        @logic.solve(
          seq([rw([l("LENGTH_APPEND")]), @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("length_drop")]))), @int.asm_arith_tac]),
        ),
      ),
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.first_x_assum(u => {
          if @basics.aconv(@kernel.concl(u), tm("(rc : Num) == 1 || rc == 2")) {
            @tactics.disj_cases_tac(u)
          } else {
            @tactics.no_tac
          }
        }),
        @list.List([
          // Branch 1: rc == 1
          seq([
            @tactics.first_x_assum(u => {
              if @basics.aconv(@kernel.concl(u), tm("(rc : Num) == 1")) {
                seq([
                  @tactics.rule_assum_tac(@simp.rewrite_rule(ths([u, arith("!(1 == 2) && !(1 == 0) && !(1 == 4294967295)")]))),
                  @tactics.assume_tac(u),
                ])
              } else {
                @tactics.no_tac
              }
            }),
            @logic.split_conjs(),
            @logic.have(
              "!((rc : Num) == 2)",
              @logic.solve(@int.asm_arith_tac),
            ),
            @logic.have(
              "APPEND((x_hdr : \{bs}),(x_raw : \{bs})) == dec_offer(\{cs})",
              @logic.solve(
                seq([
                  @tactics.first_assum(u => {
                    if @basics.aconv(@kernel.concl(u), tm("(x_hdr : \{bs}) == take(LENGTH(x_hdr),dec_offer(\{cs}))")) {
                      @tactics.subst1_tac(u)
                    } else {
                      @tactics.no_tac
                    }
                  }),
                  arw([thm("bulk_join")]),
                ]),
              ),
            ),
            @logic.have(
              "LENGTH((x_hdr : \{bs}))+LENGTH((x_raw : \{bs})) == LENGTH(dec_offer(\{cs}))",
              @logic.solve(seq([rw([@equal.gsym(l("LENGTH_APPEND"))]), @tactics.ap_term_tac, @tactics.first_assum(h => @tactics.accept_tac(h))])),
            ),
            sd_fact("sd_queue_starve_lt", [cs, "(last : Bool)"], arw([])),
            @tactics.mp_tac(at("sd_queue_input", [cs])),
            @tactics.disch_then(u => {
              seq([
                @logic.have(
                  "LENGTH(dec_offer(\{cs}))+LENGTH(stream_flat(stream_queue(\{cs},false,LENGTH(dec_offer(\{cs}))))) == LENGTH(stream_flat(\{cs}))",
                  @logic.solve(rw([@equal.gsym(u), l("LENGTH_APPEND")])),
                ),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    seq([arw([u])]),
                    seq([arw([thm("dec_rank")]), @int.asm_arith_tac]),
                  ]),
                ),
              ])
            }),
          ]),
          // Branch 2: rc == 2
          seq([
            @tactics.first_x_assum(u => {
              if @basics.aconv(@kernel.concl(u), tm("(rc : Num) == 2")) {
                seq([
                  @tactics.rule_assum_tac(@simp.rewrite_rule(ths([u, arith("!(2 == 1) && !(2 == 0) && !(2 == 4294967295)")]))),
                  @tactics.assume_tac(u),
                ])
              } else {
                @tactics.no_tac
              }
            }),
            @logic.split_conjs(),
            @logic.have(
              "APPEND((x_hdr : \{bs}),(x_raw : \{bs})) == take(LENGTH(x_hdr)+LENGTH(x_raw),dec_offer(\{cs}))",
              @logic.solve(
                seq([
                  @tactics.mp_tac(at("sd_take_add", ["LENGTH((x_hdr : \{bs}))", "LENGTH((x_raw : \{bs}))", "dec_offer(\{cs})"])),
                  arw([]),
                  @tactics.disch_then(u => rw([@equal.gsym(u)])),
                  @tactics.ap_thm_tac,
                  @tactics.ap_term_tac,
                  @tactics.first_assum(h => @tactics.accept_tac(h)),
                ]),
              ),
            ),
            @tactics.mp_tac(at("sd_queue_true_le", [cs, "LENGTH((x_hdr : \{bs}))+LENGTH((x_raw : \{bs}))"])),
            @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
            @logic.have(
              "LENGTH(stream_flat(stream_queue(\{cs},true,LENGTH((x_hdr : \{bs}))+LENGTH((x_raw : \{bs})))))+(LENGTH(x_hdr)+LENGTH(x_raw)) == LENGTH(stream_flat(cs))",
              @logic.solve(seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
            ),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([arw([thm("sd_queue_suffix")])]),
                seq([arw([thm("dec_rank")]), @int.asm_arith_tac]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )

  let _ = lemma(
    "sd_adler32_props",
    "adler32(NIL) == 1 && (∀ xs : \{bs}, adler32(xs) < 4294967296) && " +
    "(∀ xs : \{bs}, ∀ ys : \{bs}, adler32_seed_update(adler32(xs),ys) == adler32(APPEND(xs,ys)))",
    seq([
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(seq([rw([thm("adler32"), thm("adler_chunk"), @pair.thm("FST"), @pair.thm("SND")]), calc, rw([])]))),
      @tactics.try_tac(
        @logic.solve(
          seq([
            gen,
            @tactics.mp_tac(at("adler_reduced", ["(xs : \{bs})", "1", "0"])),
            rw([thm("adler32")]),
            @int.arith_tac,
          ]),
        ),
      ),
      gen,
      rw([@equal.gsym(thm("adler32_seed_one")), @equal.gsym(thm("adler32_seed_append"))]),
    ]),
  )
  let len_zero = lemma(
    "sd_len_zero",
    "∀ xs : \{bs}, LENGTH(xs) == 0 → xs == NIL",
    seq([
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm("(xs : \{bs})"), @ind_types.cases("list"))),
      rw([l("LENGTH"), @nums.thm("NOT_SUC")]),
    ]),
  )
  let len_suc = lemma(
    "sd_len_suc",
    "∀ n : Num, ∀ xs : \{bs}, LENGTH(xs) == SUC(n) → (∃ h : Word[8], ∃ t : \{bs}, xs == CONS(h,t) && LENGTH(t) == n)",
    seq([
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm("(xs : \{bs})"), @ind_types.cases("list"))),
      rw([l("LENGTH"), @nums.thm("SUC_INJ")]),
      @tactics.try_tac(@logic.solve(@int.arith_tac)),
      strip,
      @tactics.exists_tac(tm("(a0 : Word[8])")),
      @tactics.exists_tac(tm("(a1 : \{bs})")),
      arw([]),
    ]),
  )
  let destruct_len = (n : Int) => {
    let mut t = @tactics.all_tac
    for _ in 0..<n {
      t = seq([
        t,
        @tactics.first_x_assum(u => {
          seq([
            @tactics.mp_tac(@drule.match_mp(len_suc)(u)),
            @tactics.disch_then(@tactics.strip_assume_tac),
          ])
        }),
      ])
    }
    seq([
      t,
      @tactics.first_x_assum(u => @tactics.assume_tac(@drule.match_mp(len_zero)(u))),
      @logic.subst_vars(),
    ])
  }
  let _ = lemma(
    "sd_be_shift_len4",
    "∀ xs : \{bs}, LENGTH(xs) == 4 → val(sd_be_shift(xs,word(0))) == adler_trailer(xs,0)",
    seq([
      gen,
      rw([arith("4 == SUC(SUC(SUC(SUC(0))))")]),
      @tactics.disch_tac,
      destruct_len(4),
      rw([thm("sd_be_shift_4")]),
    ]),
  )
  let _ = lemma(
    "sd_le_shift_len8",
    "∀ xs : \{bs}, LENGTH(xs) == 8 → FST(sd_le_shift(xs,0,word(0),word(0))) == gzip_le32(xs,0) && SND(sd_le_shift(xs,0,word(0),word(0))) == gzip_le32(xs,4)",
    seq([
      gen,
      rw([arith("8 == SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(0))))))))")]),
      @tactics.disch_tac,
      destruct_len(8),
      rw([thm("sd_le_shift_8")]),
    ]),
  )
  let _ = lemma(
    "sd_gh_le2_len2",
    "∀ xs : \{bs}, ∀ acc : Word[32], LENGTH(xs) == 2 → val(sd_gh_le2(xs,0,acc)) == gzip_le16(xs,0) && val(sd_gh_le2(xs,0,acc)) <= 65535",
    seq([
      gen,
      rw([arith("2 == SUC(SUC(0))")]),
      @tactics.disch_tac,
      destruct_len(2),
      rw([thm("sd_gh_le2_pair"), thm("sd_gh_le2_bound")]),
    ]),
  )
  let _ = lemma(
    "sd_word_shr_byte",
    "∀ b : Word[8], ∀ k : Num, k < 8 → val(word_jshr((word_zx(b) : Word[32]),word(k))) == DIV(val(b),EXP(2,k))",
    seq([
      strip,
      @tactics.assume_tac(at("val_byte_bound", ["(b : Word[8])"])),
      @logic.have(
        "DIV(val((b : Word[8])),EXP(2,(k : Num))) <= val(b) && k < 32",
        seq([rw([a("DIV_LE")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @logic.have(
        "val((word_zx((b : Word[8])) : Word[32])) == val(b) && val((word((k : Num)) : Word[32])) == k && val((word(DIV(val(b),EXP(2,k))) : Word[32])) == DIV(val(b),EXP(2,k))",
        seq([
          rw([thm("sd_val_zx8")]),
          sd_fact("zval", ["(k : Num)"], @int.asm_arith_tac),
          sd_fact("zval", ["DIV(val((b : Word[8])),EXP(2,(k : Num)))"], @int.asm_arith_tac),
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      @logic.have(
        "ival((word_zx((b : Word[8])) : Word[32])) == int_of_num(val(b)) && ival((word(DIV(val(b),EXP(2,(k : Num)))) : Word[32])) == int_of_num(DIV(val(b),EXP(2,k)))",
        seq([
          rw([w("ival"), w("DIMINDEX_32")]),
          calc,
          arw([]),
          @tactics.repeat_tac(seq([@class.cond_cases_tac, @int.asm_arith_tac])),
        ]),
      ),
      @logic.split_conjs(),
      @logic.have(
        "word_jshr((word_zx((b : Word[8])) : Word[32]),word((k : Num))) == word(DIV(val(b),EXP(2,k)))",
        seq([
          rw([@equal.gsym(w("IVAL_EQ")), w("word_jshr"), w("IVAL_WORD_ISHR"), w("DIMINDEX_32")]),
          calc,
          @simp.asm_simp_tac(ths([a("MOD_LT"), @int.thm("INT_OF_NUM_POW"), @int.thm("INT_OF_NUM_DIV")])),
        ]),
      ),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_zlib_cmf_word",
    "∀ b : Word[8], " +
    "((word_and((word_zx(b) : Word[32]),word(15)) == word(8)) == (MOD(val(b),16) == 8)) && " +
    "val(word_jshr((word_zx(b) : Word[32]),word(4))) == DIV(val(b),16) && " +
    "(word_igt(word_jshr((word_zx(b) : Word[32]),word(4)),word(7)) == (7 < DIV(val(b),16)))",
    seq([
      gen,
      @tactics.assume_tac(at("val_byte_bound", ["(b : Word[8])"])),
      sd_fact("sd_word_shr_byte", ["(b : Word[8])", "4"], @int.arith_tac),
      @tactics.rule_assum_tac(u => @equal.conv_rule(@calc_num.num_reduce_conv, u)),
      @logic.have(
        "DIV(val((b : Word[8])),16) <= val(b)",
        rw([a("DIV_LE")]),
      ),
      sd_fact("sd_igt_word_num", ["word_jshr((word_zx((b : Word[8])) : Word[32]),word(4))", "7"], @int.asm_arith_tac),
      @logic.have(
        "word_and((word_zx((b : Word[8])) : Word[32]),word(15)) == word(MOD(val(b),16))",
        seq([
          @tactics.mp_tac(
            @equal.conv_rule(
              @calc_num.num_reduce_conv,
              @bool.ispecl(@list.List([tm("(word_zx((b : Word[8])) : Word[32])"), tm("4")]), @bool.conjunct1(w("WORD_AND_MASK_WORD"))),
            ),
          ),
          rw([thm("sd_val_zx8")]),
          @tactics.disch_then(u => rw([u])),
        ]),
      ),
      @logic.have("MOD(val((b : Word[8])),16) < 16", seq([rw([a("MOD_LT_EQ")]), @int.arith_tac])),
      sd_fact("sd_eq_num", ["MOD(val((b : Word[8])),16)", "8"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_zlib_win_word",
    "∀ b : Word[8], DIV(val(b),16) <= 7 → " +
    "val(word_jshl((word(1) : Word[32]),word_add(word_jshr((word_zx(b) : Word[32]),word(4)),word(8)))) == EXP(2,DIV(val(b),16)+8) && " +
    "256 <= EXP(2,DIV(val(b),16)+8) && EXP(2,DIV(val(b),16)+8) <= 32768",
    seq([
      strip,
      sd_fact("sd_word_shr_byte", ["(b : Word[8])", "4"], @int.arith_tac),
      @tactics.rule_assum_tac(u => @equal.conv_rule(@calc_num.num_reduce_conv, u)),
      @logic.have("word_jshr((word_zx((b : Word[8])) : Word[32]),word(4)) == word(DIV(val(b),16))", seq([rw([@equal.gsym(w("VAL_EQ"))]), sd_fact("zval", ["DIV(val((b : Word[8])),16)"], @int.asm_arith_tac), arw([])])),
      @logic.have("EXP(2,8) <= EXP(2,DIV(val((b : Word[8])),16)+8) && EXP(2,DIV(val(b),16)+8) <= EXP(2,15)", seq([rw([a("LE_EXP")]), @int.asm_arith_tac])),
      @tactics.rule_assum_tac(u => @equal.conv_rule(@calc_num.num_reduce_conv, u)),
      @logic.split_conjs(),
      arw([@equal.gsym(w("WORD_ADD")), w("word_jshl"), w("WORD_SHL_WORD"), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      @logic.have("DIV(val((b : Word[8])),16)+8 < 32 && DIV(val(b),16)+8 < 4294967296 && EXP(2,DIV(val(b),16)+8) < 4294967296 && 1*EXP(2,DIV(val(b),16)+8) < 4294967296", @int.asm_arith_tac),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([a("MOD_LT"), a("MULT_CLAUSES")])),
    ]),
  )
  let bit5_bb = @words.bitblast_rule(
    tm("(word_and((x : Word[32]),word(32)) == word(0)) == (word_and(word_ushr(x,5),word(1)) == word(0))"),
  )
  let _ = lemma(
    "sd_zlib_flg_word",
    "∀ b0 : Word[8], ∀ b1 : Word[8], " +
    "((word_jrem(word_or(word_jshl((word_zx(b0) : Word[32]),word(8)),word_zx(b1)),word(31)) == word(0)) == (MOD(256*val(b0)+val(b1),31) == 0)) && " +
    "((word_and((word_zx(b1) : Word[32]),word(32)) == word(0)) == !(MOD(DIV(val(b1),32),2) == 1))",
    seq([
      gen,
      @tactics.assume_tac(at("val_byte_bound", ["(b0 : Word[8])"])),
      @tactics.assume_tac(at("val_byte_bound", ["(b1 : Word[8])"])),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            // Part 1: word_jrem(b0<<8 | b1, 31) == 0 <=> (256*b0 + b1) MOD 31 == 0
            @logic.have(
              "word_or(word_jshl((word_zx((b0 : Word[8])) : Word[32]),word(8)),word_zx((b1 : Word[8]))) == word(256*val(b0)+val(b1))",
              seq([
                rw([w("word_jshl"), w("VAL_WORD"), w("DIMINDEX_32")]),
                calc,
                sd_fact("sd_or_shl_add_8", ["(word_zx((b0 : Word[8])) : Word[32])", "(word_zx((b1 : Word[8])) : Word[32])"], seq([rw([thm("sd_val_zx8")]), @int.asm_arith_tac])),
                arw([w("word_zx"), w("WORD_SHL_WORD"), @equal.gsym(w("WORD_ADD"))]),
                calc,
                @tactics.ap_term_tac,
                @int.arith_tac,
              ]),
            ),
            @logic.have("MOD(256*val((b0 : Word[8]))+val((b1 : Word[8])),31) < 31", seq([rw([a("MOD_LT_EQ")]), @int.arith_tac])),
            @logic.have(
              "256*val((b0 : Word[8]))+val((b1 : Word[8])) < 4294967296 && MOD(256*val(b0)+val(b1),31) < 4294967296 && " +
              "DIV(256*val(b0)+val(b1),31) <= 256*val(b0)+val(b1) && " +
              "DIV(256*val(b0)+val(b1),31)*31 <= 256*val(b0)+val(b1) && 256*val(b0)+val(b1)-DIV(256*val(b0)+val(b1),31)*31 == MOD(256*val(b0)+val(b1),31)",
              seq([
                @tactics.mp_tac(@bool.ispecl(@list.List([tm("256*val((b0 : Word[8]))+val((b1 : Word[8]))"), tm("31")]), a("DIVISION"))),
                @int.asm_arith_tac,
              ]),
            ),
            @logic.split_conjs(),
            @logic.have(
              "val((word(256*val((b0 : Word[8]))+val((b1 : Word[8]))) : Word[32])) == 256*val(b0)+val(b1) && " +
              "val((word(31) : Word[32])) == 31 && " +
              "val((word(DIV(256*val(b0)+val(b1),31)) : Word[32])) == DIV(256*val(b0)+val(b1),31) && " +
              "val((word(DIV(256*val(b0)+val(b1),31)*31) : Word[32])) == DIV(256*val(b0)+val(b1),31)*31 && " +
              "val((word(MOD(256*val(b0)+val(b1),31)) : Word[32])) == MOD(256*val(b0)+val(b1),31)",
              seq([
                rw([w("VAL_WORD"), w("DIMINDEX_32")]),
                calc,
                @logic.have("DIV(256*val((b0 : Word[8]))+val((b1 : Word[8])),31) < 4294967296 && DIV(256*val(b0)+val(b1),31)*31 < 4294967296", @int.asm_arith_tac),
                @logic.split_conjs(),
                @simp.asm_simp_tac(ths([a("MOD_LT")])),
              ]),
            ),
            @logic.split_conjs(),
            @logic.have(
              "ival((word(256*val((b0 : Word[8]))+val((b1 : Word[8]))) : Word[32])) == int_of_num(256*val(b0)+val(b1)) && " +
              "ival((word(31) : Word[32])) == int_of_num(31) && " +
              "ival((word(DIV(256*val(b0)+val(b1),31)) : Word[32])) == int_of_num(DIV(256*val(b0)+val(b1),31))",
              seq([
                rw([w("ival"), w("DIMINDEX_32")]),
                calc,
                arw([]),
                @tactics.repeat_tac(seq([@class.cond_cases_tac, @int.asm_arith_tac])),
              ]),
            ),
            @logic.split_conjs(),
            @logic.have(
              "word_jdiv((word(256*val((b0 : Word[8]))+val((b1 : Word[8]))) : Word[32]),word(31)) == word(DIV(256*val(b0)+val(b1),31))",
              seq([
                rw([@equal.gsym(w("IVAL_EQ")), w("word_jdiv"), w("imodular")]),
                @logic.beta_goal(),
                arw([]),
                @logic.have(
                  "abs(int_of_num(256*val((b0 : Word[8]))+val((b1 : Word[8])))) == int_of_num(256*val(b0)+val(b1)) && abs(int_of_num(31)) == int_of_num(31) && int_sgn(int_of_num(31)) == int_of_num(1)",
                  seq([rw([@int.thm("INT_SGN")]), @int.int_arith_tac]),
                ),
                @logic.split_conjs(),
                arw([@int.thm("INT_OF_NUM_DIV")]),
                @logic.have(
                  "int_sgn(int_of_num(256*val((b0 : Word[8]))+val((b1 : Word[8]))))*(int_of_num(1)*int_of_num(DIV(256*val(b0)+val(b1),31))) == int_of_num(DIV(256*val(b0)+val(b1),31))",
                  seq([
                    @tactics.thenl(
                      @class.asm_cases_tac(tm("256*val((b0 : Word[8]))+val((b1 : Word[8])) == 0")),
                      @list.List([
                        seq([arw([]), calc, rw([@int.thm("INT_SGN")]), @int.int_arith_tac]),
                        seq([
                          @logic.have("int_of_num(0) < int_of_num(256*val((b0 : Word[8]))+val((b1 : Word[8])))", seq([rw([@int.thm("INT_OF_NUM_LT")]), @int.asm_arith_tac])),
                          arw([@int.thm("INT_SGN")]),
                          @int.int_arith_tac,
                        ]),
                      ]),
                    ),
                  ]),
                ),
                arw([]),
                @tactics.match_mp_tac(w("IVAL_IWORD")),
                rw([w("DIMINDEX_32")]),
                calc,
                rw([@equal.gsym(@int.thm("INT_OF_NUM_POW"))]),
                calc,
                @logic.have("int_of_num(DIV(256*val((b0 : Word[8]))+val((b1 : Word[8])),31)) < int_of_num(2147483648)", seq([rw([@int.thm("INT_OF_NUM_LT")]), @int.asm_arith_tac])),
                @tactics.pop_assum(u => seq([@tactics.mp_tac(u), @int.int_arith_tac])),
              ]),
            ),
            @logic.have(
              "word_jrem((word(256*val((b0 : Word[8]))+val((b1 : Word[8]))) : Word[32]),word(31)) == word(MOD(256*val(b0)+val(b1),31))",
              seq([
                arw([w("word_jrem"), @equal.gsym(w("WORD_MUL"))]),
                rw([@equal.gsym(w("VAL_EQ"))]),
                sd_fact(
                  "val_sub_nowrap",
                  [
                    "(word(256*val((b0 : Word[8]))+val((b1 : Word[8]))) : Word[32])",
                    "(word(DIV(256*val((b0 : Word[8]))+val((b1 : Word[8])),31)*31) : Word[32])",
                  ],
                  @int.asm_arith_tac,
                ),
                arw([]),
              ]),
            ),
            sd_fact("sd_eq_num", ["MOD(256*val((b0 : Word[8]))+val((b1 : Word[8])),31)", "0"], @int.asm_arith_tac),
            arw([]),
          ]),
          seq([
            // Part 2: (b1 & 32 == 0) <=> !(DIV(b1, 32) MOD 2 == 1)
            rw([@bool.gen_all(bit5_bb)]),
            @logic.have(
              "val(word_ushr((word_zx((b1 : Word[8])) : Word[32]),5)) == DIV(val(b1),32)",
              seq([
                rw([w("word_ushr"), thm("sd_val_zx8"), w("VAL_WORD"), w("DIMINDEX_32")]),
                calc,
                @logic.have("DIV(val((b1 : Word[8])),32) <= val(b1)", rw([a("DIV_LE")])),
                @tactics.match_mp_tac(a("MOD_LT")),
                @int.asm_arith_tac,
              ]),
            ),
            @logic.have(
              "word_and(word_ushr((word_zx((b1 : Word[8])) : Word[32]),5),word(1)) == word(MOD(DIV(val(b1),32),2))",
              seq([
                @tactics.mp_tac(
                  @equal.conv_rule(
                    @calc_num.num_reduce_conv,
                    @bool.ispecl(@list.List([tm("word_ushr((word_zx((b1 : Word[8])) : Word[32]),5)"), tm("1")]), @bool.conjunct1(w("WORD_AND_MASK_WORD"))),
                  ),
                ),
                arw([]),
              ]),
            ),
            @logic.have("MOD(DIV(val((b1 : Word[8])),32),2) < 2", seq([rw([a("MOD_LT_EQ")]), @int.arith_tac])),
            sd_fact("sd_eq_num", ["MOD(DIV(val((b1 : Word[8])),32),2)", "0"], @int.asm_arith_tac),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )


  // Clean raw-engine invariant shared by both Zlib (12..14) and Gzip (15..20) header phases.
  let clean_offs = [16, 40, 48, 52, 56, 60, 64, 68, 76, 104, 108]
  let clean_eqs = clean_offs.map(i => "sd_at(state,\{i}) == 0").join(" && ")
  def(
    "sd_hdr_clean",
    "sd_hdr_clean(\{s}) == (40960 <= LENGTH(state) && sd_common(state) && sd_private(state) && \{clean_eqs})",
  )
  let _ = lemma(
    "sd_hdr_clean_from_valid",
    "∀ state : \{bs}, 40960 <= LENGTH(state) && sd_valid(state) && 12 <= sd_at(state,12) && sd_at(state,12) <= 20 && sd_at(state,104) == 0 → sd_hdr_clean(state)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "!(sd_at(\{s},12) == 1) && !(sd_at(state,12) == 10) && !(sd_at(state,12) == 11) && !(sd_at(state,12) <= 9) && !(sd_at(state,12) == 21) && !(sd_at(state,12) == 22)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @tactics.undisch_tac(tm("sd_valid(\{s})")),
      arw([thm("sd_valid")]),
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      @logic.have(
        "sd_at(\{s},48) == 0 && sd_at(state,60) == 0 && sd_at(state,64) == 0",
        seq([
          @tactics.first_assum(u => {
            if @logic.head_name(@kernel.concl(u)) == "sd_common" {
              seq(sd_fields(@simp.rewrite_rule(ths([thm("sd_common")]))(u)).map(t => @tactics.assume_tac(t)))
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.first_assum(u => {
            if @logic.head_name(@kernel.concl(u)) == "sd_private" {
              seq(sd_fields(@simp.rewrite_rule(ths([thm("sd_private")]))(u)).map(t => @tactics.assume_tac(t)))
            } else {
              @tactics.no_tac
            }
          }),
          @logic.have(
            "sd_at(\{s},48) < EXP(2,0) && sd_at(state,64) < EXP(2,0) && sd_at(state,60) == sd_at(state,56)",
            seq([
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.try_tac(@logic.solve(seq([@tactics.undisch_tac(tm("sd_at(\{s},48) < EXP(2,sd_at(\{s},52))")), arw([])]))),
              @tactics.try_tac(@logic.solve(seq([@tactics.undisch_tac(tm("sd_at(\{s},64) < EXP(2,sd_at(\{s},68))")), arw([])]))),
              seq([@tactics.first_assum(@tactics.match_mp_tac), arw([]), @int.arith_tac]),
            ]),
          ),
          @logic.split_conjs(),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([arith("EXP(2,0) == 1")]))),
          sd_num_arith(),
        ]),
      ),
      arw([thm("sd_hdr_clean")]),
    ]),
  )
  let _ = lemma(
    "sd_hdr_clean_write",
    env +
    "sd_hdr_clean(state) && !(sd_at(state,24) == 0) && " +
    "(a == 0 || a == 4 || a == 8 || a == 32 || a == 36 || a == 120 || a == 124 || a == 128 || a == 132 || a == 136) → " +
    "sd_hdr_clean(\{write})",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      @tactics.first_x_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" {
          seq(sd_fields(@simp.rewrite_rule(ths([thm("sd_hdr_clean")]))(u)).map(t => @tactics.assume_tac(t)))
        } else {
          @tactics.no_tac
        }
      }),
      sd_fact("sd_write_view", [s, aa, xw], @int.asm_arith_tac),
      sd_fact("sd_common_private_write", [s, aa, xw], @int.asm_arith_tac),
      seq(clean_offs.map(c => sd_fact("sd_write_other32", [s, aa, xw, c.to_string()], @int.asm_arith_tac))),
      arw([thm("sd_hdr_clean")]),
    ]),
  )
  for (suf, off, cond_s) in [
    ("12", "12", "1 <= val(x) && val(x) <= 22"),
    ("20", "20", "val(x) <= 1"),
    ("44", "44", "sd_at(state,24) == 1 && 1 <= val(x) && val(x) <= 32768"),
  ] {
    let _ = lemma(
      "sd_hdr_clean_write\{suf}",
      "∀ state : \{bs}, ∀ x : Word[32], sd_hdr_clean(state) && \{cond_s} → sd_hdr_clean(sd_write(state,\{off},x))",
      seq([
        gen,
        @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
        @tactics.first_x_assum(u => {
          if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" {
            seq(sd_fields(@simp.rewrite_rule(ths([thm("sd_hdr_clean")]))(u)).map(t => @tactics.assume_tac(t)))
          } else {
            @tactics.no_tac
          }
        }),
        sd_fact("sd_write_view", [s, off, xw], @int.asm_arith_tac),
        sd_fact("sd_common_private_write\{suf}", [s, xw], seq([arw([]), @int.asm_arith_tac])),
        seq(clean_offs.map(c => sd_fact("sd_write_other32", [s, off, xw, c.to_string()], @int.asm_arith_tac))),
        arw([thm("sd_hdr_clean")]),
      ]),
    )
  }
  let _ = lemma(
    "sd_hdr_running_nil",
    "∀ state : \{bs}, sd_hdr_clean(state) && sd_at(state,12) == 2 → sd_running_rep(state,dec_start_win(NIL,sd_at(state,44)))",
    seq([
      strip,
      @tactics.first_x_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" {
          seq(sd_fields(@simp.rewrite_rule(ths([thm("sd_hdr_clean")]))(u)).map(t => @tactics.assume_tac(t)))
        } else {
          @tactics.no_tac
        }
      }),
      arw([thm("sd_running_rep"), thm("sd_running")]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
          seq([
            sd_witness(["(NIL : \{bs})", "(NIL : \{bs})", "(NIL : \{bs})"]),
            @tactics.match_mp_tac(thm("sd_residual_start")),
            arw([thm("ring_len"), thm("ring_start"), l("LENGTH"), arith("!(0 < 0)"), arith("0 <= 32768"), arith("!(32768 < 0)")]),
            @int.arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  let d_var = "(d : \{bs})"
  let kw = word("k")
  let posw = word("pos")
  let seeded_d = "sd_write(sd_write(sd_write(\{d_var},56,\{kw}),60,\{posw}),12,word(2))"
  let d_offs = [0, 8, 16, 20, 24, 28, 36, 40, 44, 48, 52, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 116]
  let _ = lemma(
    "sd_hdr_running_dict_aux",
    "∀ state : \{bs}, ∀ d : \{bs}, ∀ ys : \{bs}, ∀ k : Word[32], ∀ pos : Word[32], " +
    "sd_hdr_clean(state) && LENGTH(d) == LENGTH(state) && " +
    "val(k) == ring_len(LENGTH(ys)) && val(pos) == ring_start(ys) && " +
    "(∀ j : Num, j+4 <= 8192 → sd_at(d,j) == sd_at(state,j)) && " +
    "(∀ i : Num, i < ring_len(LENGTH(ys)) → EL(8192+i,d) == EL(LENGTH(ys)-ring_len(LENGTH(ys))+i,ys)) → " +
    "sd_running_rep(\{seeded_d},dec_start_win(ys,sd_at(state,44))) && " +
    "LENGTH(\{seeded_d}) == LENGTH(state) && sd_at(\{seeded_d},0) == sd_at(state,0) && " +
    "sd_at(\{seeded_d},24) == sd_at(state,24) && sd_at(\{seeded_d},36) == sd_at(state,36) && " +
    "sd_at(\{seeded_d},44) == sd_at(state,44) && sd_at(\{seeded_d},56) == ring_len(LENGTH(ys))",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      @tactics.first_x_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" {
          seq(sd_fields(@simp.rewrite_rule(ths([thm("sd_hdr_clean")]))(u)).map(t => @tactics.assume_tac(t)))
        } else {
          @tactics.no_tac
        }
      }),
      @tactics.mp_tac(at("sd_seed_length", [sd_bulk_ys])),
      @tactics.disch_then(@tactics.strip_assume_tac),
      @logic.have(
        "ring_len(LENGTH(\{sd_bulk_ys})) < 32768 → ring_start(ys) == ring_len(LENGTH(ys))",
        seq([rw([thm("ring_len"), thm("ring_start")]), @class.cond_cases_tac, @int.asm_arith_tac]),
      ),
      @logic.have(
        d_offs.map(j => "sd_at(\{d_var},\{j}) == sd_at(state,\{j})").join(" && "),
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first_assum(@tactics.match_mp_tac),
          @int.arith_tac,
        ]),
      ),
      @logic.split_conjs(),
      @logic.have(
        "LENGTH(\{seeded_d}) == LENGTH(\{s}) && sd_at(\{seeded_d},12) == 2 && sd_at(\{seeded_d},56) == ring_len(LENGTH(\{sd_bulk_ys})) && sd_at(\{seeded_d},60) == ring_start(ys) && " +
        d_offs.map(j => "sd_at(\{seeded_d},\{j}) == sd_at(state,\{j})").join(" && "),
        seq([sd_writes_tac(), arw([@words.word_reduce_conv(tm("val((word(2) : Word[32]))"))])]),
      ),
      @logic.split_conjs(),
      arw([thm("sd_running_rep"), thm("sd_running")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(seq([@tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]))),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.undisch_tac(tm("sd_common(\{s})")),
            arw([thm("sd_common")]),
            @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(@logic.solve(seq([arw([]), @tactics.first_assum(h => @tactics.accept_tac(h))]))),
            @tactics.try_tac(@logic.solve(arw([]))),
            @tactics.try_tac(@logic.solve(seq([arw([]), @int.asm_arith_tac]))),
            seq([strip, arw([]), @int.asm_arith_tac]),
          ]),
        ),
      ),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.undisch_tac(tm("sd_private(\{s})")),
            arw([thm("sd_private")]),
          ]),
        ),
      ),
      sd_witness([sd_bulk_ys, "(NIL : \{bs})", "(NIL : \{bs})"]),
      @logic.have("sd_at(\{s},44) == sd_at(\{seeded_d},44)", arw([])),
      @tactics.first_assum(u => @tactics.subst1_tac(u)),
      @tactics.match_mp_tac(thm("sd_residual_start")),
      arw([]),
      strip,
      sd_fact("sd_write_byte", ["sd_write(sd_write(\{d_var},56,\{kw}),60,\{posw})", "12", word("word(2)"), "8192+(i : Num)"], seq([sd_writes_tac(), sd_num_arith()])),
      sd_fact("sd_write_byte", ["sd_write(\{d_var},56,\{kw})", "60", posw, "8192+(i : Num)"], seq([sd_writes_tac(), sd_num_arith()])),
      sd_fact("sd_write_byte", [d_var, "56", kw, "8192+(i : Num)"], seq([sd_writes_tac(), sd_num_arith()])),
      @logic.have("EL(8192+(i : Num),\{d_var}) == EL(LENGTH(\{sd_bulk_ys})-ring_len(LENGTH(ys))+i,ys)", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
      arw([]),
    ]),
  )
  let seeded_s = "sd_write(sd_write(sd_write(\{sd_dict_after(s)},56,\{sd_dict_k}),60,\{sd_dict_pos}),12,word(2))"
  let _ = lemma(
    "sd_hdr_running_dict",
    "∀ state : \{bs}, ∀ ys : \{bs}, sd_hdr_clean(state) && LENGTH(ys) < 2147483648 → " +
    "sd_running_rep(\{seeded_s},dec_start_win(ys,sd_at(state,44))) && " +
    "LENGTH(\{seeded_s}) == LENGTH(state) && sd_at(\{seeded_s},0) == sd_at(state,0) && " +
    "sd_at(\{seeded_s},24) == sd_at(state,24) && sd_at(\{seeded_s},36) == sd_at(state,36) && " +
    "sd_at(\{seeded_s},44) == sd_at(state,44) && sd_at(\{seeded_s},56) == ring_len(LENGTH(ys))",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      @logic.have("40960 <= LENGTH(\{s})", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
      sd_fact("sd_dict_span", [sd_bulk_ys], arw([])),
      @tactics.mp_tac(at("sd_seed_length", [sd_bulk_ys])),
      @tactics.disch_then(@tactics.strip_assume_tac),
      sd_fact("zval", ["ring_start(\{sd_bulk_ys})"], @int.asm_arith_tac),
      @tactics.match_mp_tac(thm("sd_hdr_running_dict_aux")),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(arw([]))),
      @tactics.try_tac(@logic.solve(seq([@tactics.match_mp_tac(thm("sd_dict_written")), @int.asm_arith_tac]))),
      @tactics.try_tac(@logic.solve(seq([strip, @tactics.match_mp_tac(thm("sd_dict_after_at")), @int.asm_arith_tac]))),
      seq([strip, @tactics.match_mp_tac(thm("sd_dict_after_ring")), @int.asm_arith_tac]),
    ]),
  )
}

///|
fn sd_prove_framed_drivers() -> Unit raise {
  sd_framed_call_defs()
  sd_framed_slice_invariance()
  sd_framed_shared_bridge()
  sd_zlib_pure_bridge()
  sd_gzip_pure_bridge()
  sd_lift_framed_steps()
  sd_prove_zlib_driver()
  sd_prove_gzip_driver()
}

