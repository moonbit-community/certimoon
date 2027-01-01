// Independent expected conclusions for the completed components. In
// particular the trace theorem has an explicit trace premise. The
// verifier must not treat it as a whole-module execution theorem.

///|
fn expected_trace() -> @kernel.Term raise {
  let input = "stream_flat(cs)"
  let wire = "stream_frame(f,d,\{input},body)"
  let overhead = "stream_overhead(f,d)"
  let budget = "stream_call_bound(cs,\{overhead})"
  let src = "APPEND(\{wire},z)"
  tm(
    (
      $|∀ f : Num, ∀ m : Num, ∀ d : Option[\{bs}], ∀ cs : List[\{bs}],
      $|∀ caps : (Num) -> Num, ∀ take_in : (Num) -> Num, ∀ ready : (Num) -> Num, ∀ body : \{bs},
      #|f <= 2 && m <= 2 && (∀ i : Num, 0 < caps(i)) &&
      $|se_trace(m,stream_seed(f,d),\{input},body) →
      $|LENGTH(\{wire}) <= deflate_bound(LENGTH(\{input}),\{overhead}) &&
      $|(∃ steps : Num, stream_drive(\{budget},cs,\{wire},caps,take_in,ready,0)
      $|    == (\{input},\{wire},steps) && 0 < steps && steps <= \{budget}) &&
      $|(∀ z : \{bs}, ∀ limit : Num, LENGTH(\{input}) <= limit →
      $| (if f == 0 { spec_flate_dict_into(fast_seed(d),\{src},limit) }
      $|  else if f == 1 { spec_zlib_dict_into(d,\{src},limit) }
      $|  else { spec_gzip_member_into(\{src},limit) }) == Ok(\{input},LENGTH(\{wire})))
    ),
  )
}

///|
fn expected_init() -> @kernel.Term raise {
  tm(
    (
      $|∀ state : \{bs}, ∀ format : Num, ∀ mode : Num, ∀ dict : Option[\{bs}],
      #|LENGTH(SND(se_init(state,format,mode,dict))) == LENGTH(state) &&
      #|(if LENGTH(state) < 98656 {
      #|   se_init(state,format,mode,dict) == (word(4294967288),state)
      #| } else if 2 < format || 2 < mode || (format == 2 && !(dict == NONE)) {
      #|   se_init(state,format,mode,dict) == (word(4294967295),state)
      #| } else if LENGTH(state) < se_required(mode) {
      #|   se_init(state,format,mode,dict) == (word(4294967288),state)
      #| } else {
      #|   se_init(state,format,mode,dict) == (word(0),se_initial(state,format,mode,dict)) &&
      #|   LENGTH(se_header(format,dict)) <= 10 && LENGTH(se_history(dict)) <= 32768 })
    ),
  )
}

///|
fn expected_step() -> @kernel.Term raise {
  tm(
    (
      #|∀ phase : Num, ∀ pos : Num, ∀ available : Num, ∀ n : Num, ∀ cap : Num,
      #|∀ action : Num, ∀ sizes : (Num) -> Num, ∀ trailer : Num,
      #|(phase == 1 || ((phase == 2 || (phase == 3 && available == 0)) &&
      #|  pos == 0 && n == 0 && action == 1) || (phase == 4 && n == 0 && action == 2)) &&
      #|action <= 2 && pos <= 32768 && available <= 32800 && trailer <= 8 &&
      #|(∀ i : Num, sizes(i) <= 32774) →
      #|se_result(n,cap,action,se_run(n+pos+2,phase,pos,available,n,cap,action,sizes,trailer))
    ),
  )
}

///|
fn expected_shared() -> @kernel.Term raise {
  let shared = [
    "length", "pointer", "standard_scan", "basic_block", "validate_runs", "validate_and_assign_codes",
    "price_dynamic", "prepare_header", "emit_dynamic_block", "rle_encode_lengths",
    "cl_order_size", "trim_lengths", "add_cl_leaf", "merge_queues", "sort_leaves",
    "count_symbols", "fold", "update", "encode_block", "try_dynamic", "build_huffman_lengths",
    "crc",
  ]
  @bool.list_mk_conj(
    @list.List(shared.map(n => tm("se_\{n}_code == enc_\{n}_code"))),
  )
}

///|
fn expected_adequacy() -> @kernel.Term raise {
  let rs = "List[(Num,List[Word[8]])]"
  let start = "(s,f,APPEND(MAP(v_to_e,APPEND(vs0,args)),[Basic(Call(i))]))"
  let end = "reduce_trans(\{start},(t,g,es))"
  let ok =
    #|(∃ vs : List[Value], es == MAP(v_to_e,vs) && s_funcs(t) == fs &&
    #| s_tabs(t) == s_tabs(s) && f_inst(g) == inst && j < LENGTH(s_mems(t)) &&
    #| globs_ok(t,g) && f_locs(g) == f_locs(f) && gvals(t,g) == gvals(s,f) &&
    #| mem_length(EL(j,s_mems(t))) == mem_length(EL(j,s_mems(s))) &&
    $| (∃ rc : Word[32], ∃ regions : \{rs}, vs == APPEND(vs0,[V_num(ConstInt32(rc))]) &&
    #|   returns(rc,regions) && region_image(regions,outside,EL(j,s_mems(t)))))
  tm(
    (
      #|∀ i : Num, ∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      $|∀ outside : \{heap}, ∀ vs0 : List[Value], ∀ args : List[Value], ∀ initial : \{rs},
      $|∀ returns : (Word[32],\{rs}) -> Bool, ∀ b : Num,
      #|sl_triple_m(fs,s_tabs(s),inst,se_before(s,f,j,outside,vs0,args,initial),[Call(i)],
      #|  se_after(s,f,j,outside,vs0,returns),NIL) &&
      #|sl_term(fs,s_tabs(s),inst,se_before(s,f,j,outside,vs0,args,initial),[Call(i)],b) &&
      #|s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) &&
      #|j < LENGTH(s_mems(s)) && globs_ok(s,f) && region_image(initial,outside,EL(j,s_mems(s))) →
      $|(∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) → k <= b) &&
      $|(∃ t : Wstore, ∃ g : Wframe, ∃ es : List[Einstr], \{end} && \{ok}) &&
      $|(∀ t : Wstore, ∀ g : Wframe, ∀ es : List[Einstr], \{end} && irreducible((t,g,es)) → \{ok})
    ),
  )
}

///|
/// The audit checks these statements without inspecting the derived theorems.
pub fn component_roots() -> Map[String, @kernel.Term] raise {
  {
    "deflate_init_total": expected_init_total(),
    "se_roundtrip_from_step": @bool.mk_imp(
      expected_step_total(),
      expected_roundtrip(),
    ),
    "se_module_specs": tm(
      "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, " +
      "se_natives(inst,fs) → (∀ n : Num, specs_ok(n,se_spec(inst),fs,tabs,inst))",
    ),
    "se_step_short_total": expected_rejection(false, true),
    "se_step_reject_total": expected_rejection(false, false),
    "se_step_need_output_total": expected_exit(0, true),
    "se_step_flush_continue_total": expected_exit(1, true),
    "se_step_flush_finish_total": expected_exit(2, true),
    "se_step_fill_raw_total": expected_fill(0),
    "se_step_fill_zlib_total": expected_fill(1),
    "se_step_fill_gzip_total": expected_fill(2),
    "se_step_need_input_total": expected_exit(1, false),
    "se_step_drained_total": expected_exit(2, false),
    "se_step_done_total": expected_exit(3, false),
    "se_shared_code": expected_shared(),
    "se_init_reference": expected_init(),
    "se_step_reference": expected_step(),
    "se_pending_bound": tm(
      (
        #|∀ last : Bool, ∀ r : Num, ∀ n : Num, ∀ price : Num, ∀ tail : Num,
        #|r < 8 && n <= 32768 && tail <= 8 →
        #|FST(fast_cost(last,r,n,price)) <= 32774 && FST(fast_cost(last,r,n,price)) <= 32792 &&
        #|FST(fast_cost(last,r,n,price))+tail <= 32800 && SND(fast_cost(last,r,n,price)) < 8 &&
        #|(last → SND(fast_cost(last,r,n,price)) == 0)
      ),
    ),
    "se_schedule_continue": expected_continue(),
    "se_schedule_finish": tm(
      (
        $|∀ rest : \{bs}, ∀ cap : Num, ∀ r : (Num,Num,Num,Num,Num,Num),
        #|se_result(0,cap,1,r) && (cap-se_room(r))+se_pending(r) <= LENGTH(rest) &&
        #|(se_status(r) == 0 → LENGTH(rest) == cap-se_room(r)) →
        #|(stream_done(NIL,rest,cap) == (se_status(r) == 0)) &&
        #|(se_status(r) == 2 → cap-se_room(r) == cap && cap < LENGTH(rest))
      ),
    ),
    "se_checksum_tail": tm(
      (
        $|∀ prior : \{bs}, ∀ slice : \{bs},
        #|store_be32(adler32_seed_update(adler32(prior),slice)) == store_be32(adler32(APPEND(prior,slice))) &&
        #|APPEND(serialise_i32(crc32_public(crc32(prior),slice)),
        #|  serialise_i32(word_add(word(LENGTH(prior)),word(LENGTH(slice))))) == store_gtail(APPEND(prior,slice))
      ),
    ),
    "se_call_adequacy": expected_adequacy(),
    "se_trace_roundtrip": expected_trace(),
  }
}

///|
fn expected_continue() -> @kernel.Term raise {
  let p = "(cap-se_room(r)+se_pending(r))"
  let q = "CONS(chunk,chunks)"
  let wait = "stream_wait(\{q},rest,cap,\{p})"
  let consumed = "(LENGTH(chunk)-se_left(r))"
  tm(
    (
      $|∀ chunk : \{bs}, ∀ chunks : List[\{bs}], ∀ rest : \{bs}, ∀ cap : Num, ∀ r : (Num,Num,Num,Num,Num,Num),
      #|se_result(LENGTH(chunk),cap,0,r) && cap-se_room(r) <= LENGTH(rest) →
      $|(\{wait} == (se_status(r) == 2)) &&
      $|stream_count(rest,cap,\{wait},\{p}) == cap-se_room(r) &&
      $|LENGTH(stream_used(\{q},\{wait},\{consumed})) == \{consumed} &&
      $|stream_queue(\{q},\{wait},\{consumed}) ==
      $|  (if se_status(r) == 2 { CONS(drop(\{consumed},chunk),chunks) } else { chunks })
    ),
  )
}

// Export statements. Spell out the ABI, the regional decomposition and
// the resulting words here, independently of the symbolic executor.

///|
fn expected_call(
  export_ : String,
  bind : Array[String],
  args : Array[String],
  requires : String,
  input : Array[String],
  rc : String,
  output : Array[String],
  budget : String,
) -> @kernel.Term raise {
  let native = stream_manifest.functions.filter(f => f.exports.contains(export_))
  guard native is [f] else {
    raise Failure("missing or duplicate export " + export_)
  }
  assert_eq(f.params.length(), args.length())
  assert_eq(f.results, ["i32"])
  let rs = (entries : Array[String]) => {
    entries.rev_fold(init="rest", (tail, x) => "CONS(" + x + "," + tail + ")")
  }
  let fields = bind.map(x => "∀ \{x}, ").join("")
  let stack = "[" + args.map(x => "V_num(ConstInt32(\{x}))").join(",") + "]"
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ memidx : Num,
      $|∀ outside : \{heap}, ∀ vs0 : List[Value], ∀ rest : \{regions}, \{fields}
      #|se_natives(inst,fs) && s_funcs(s) == fs && f_inst(f) == inst &&
      #|smem_ind(inst) == SOME(memidx) && memidx < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      $|(\{requires}) && region_image(\{rs(input)},outside,EL(memidx,s_mems(s))) →
      $|se_execution(\{f.index},fs,inst,s,f,memidx,outside,vs0,\{stack},
      $|  (v : Word[32]) => (out : \{regions}) => v == (\{rc}) && out == \{rs(output)},\{budget})
    ),
  )
}

///|
fn expected_rejection(init : Bool, short : Bool) -> @kernel.Term raise {
  let args = if init {
    ["p", "format", "mode", "dict", "present"]
  } else {
    ["p", "src", "i", "n", "dst", "j", "cap", "tab", "act"]
  }
  let entry = if init { "deflate_init" } else { "deflate_step" }
  let min = "word_ilt(len,word(98656))"
  let fields = ["(val(word_sub(p,word(4))),serialise_i32(len))"]
  let vars = (args + ["len"]).map(x => x + " : Word[32]")
  if short {
    return expected_call(
      entry, vars, args, min, fields, "word(4294967288)", fields, "10000",
    )
  }
  if init {
    let bad = "se_bad_config(format,mode,present)"
    let reject = "!\{min} && (if \{bad} { true } else { se_small_mode(mode,len) })"
    let code = "if \{bad} { word(4294967295) } else { word(4294967288) }"
    return expected_call(
      entry, vars, args, reject, fields, code, fields, "10000",
    )
  }
  let controls = [
    "mode", "format", "phase", "blockwidth", "hist", "rawlen", "endpos", "drainoff",
    "tailbits",
  ]
  let words = args + controls + ["len", "tablelen", "srclen", "dstlen"]
  let lengths = ["p", "tab", "src", "dst"].mapi((k, p) => {
    "(val(word_sub(\{p},word(4))),serialise_i32(\{words[18+k]}))"
  })
  let rs = [28, 24, 12, 44, 56, 60, 68, 64, 98604].mapi((k, n) => {
      "(val(word_add(p,word(\{n}))),serialise_i32(\{controls[k]}))"
    }) +
    lengths
  let check = "!(errcode == word(0)) && errcode == se_check_0(" +
    words.join(",") +
    ")"
  expected_call(
    entry,
    (words + ["errcode"]).map(x => x + " : Word[32]"),
    args,
    check,
    rs,
    "errcode",
    rs,
    "10000",
  )
}

///|
fn expected_start(fmt : Int32, preset : Bool) -> @kernel.Term raise {
  let flag = if preset { "present" } else { "word(0)" }
  let params = ["p", "word(\{fmt})", "mode", "dict", flag]
  let vars = [
    "p : Word[32]",
    "mode : Word[32]",
    "dict : Word[32]",
    "len : Word[32]",
    "header : " + bs,
    "work : " + bs,
  ]
  let conditions = [
    "!word_ilt(len,word(98656))",
    "!se_bad_config(word(\{fmt}),mode,\{flag})",
    "!se_small_mode(mode,len)",
    "val(p)+98656 <= 4294967296",
    "LENGTH(header) == 256",
    "LENGTH(work) == 24",
  ]
  let size = "(val(word_sub(p,word(4))),serialise_i32(len))"
  let entry = (off : Int32, data : String) => {
    "(val(word_add(p,word(\{off}))),\{data})"
  }
  let cell = (off : Int32, v : String) => entry(off, "serialise_i32(" + v + ")")
  let before = [size, "(val(p),header)", entry(98592, "work")]
  let hist = "drop(LENGTH(data)-32768,data)"
  let ident = if preset && fmt == 1 { "adler32(data)" } else { "0" }
  let hlen = if preset { "LENGTH(\{hist})" } else { "0" }
  let head = if fmt == 0 {
    0
  } else if fmt == 2 {
    10
  } else if preset {
    6
  } else {
    2
  }
  let fields = [
    "0",
    "0",
    ident,
    "1",
    if preset {
      "1"
    } else {
      "0"
    },
    "0",
    fmt.to_string(),
    "mode",
    "0",
    if fmt == 1 {
      "1"
    } else {
      "0"
    },
    "0",
    "32768",
    "0",
    "0",
    hlen,
    "0",
    "0",
    head.to_string(),
  ]
  let after = fields.mapi((i, x) => {
    cell(4 * i, if i == 7 { "mode" } else { "word(" + x + ")" })
  })
  after.push("(val(p)+72,REPLICATE(184,word(0)))")
  after.push(size)
  after.push(entry(98592, "REPLICATE(24,word(0))"))
  if fmt != 0 {
    if fmt == 2 {
      vars.push("prior0 : Word[32]")
      vars.push("prior1 : Word[32]")
      before.push(cell(65792, "prior0"))
      before.push(cell(65796, "prior1"))
      after.push(cell(65792, "word(559903)"))
      after.push(cell(65796, "word(0)"))
    }
    vars.push("old16 : " + bs)
    conditions.push("LENGTH(old16) == 2")
    let off = if fmt == 2 { 65800 } else { 65792 }
    let half = if fmt == 2 { 65280 } else if preset { 8312 } else { 376 }
    before.push(entry(off, "old16"))
    after.push(entry(off, "store_le16(val((word(\{half}) : Word[32])))"))
    if preset {
      vars.push("oldid : Word[32]")
      before.push(cell(65794, "oldid"))
      after.push(entry(65794, "store_be32(adler32(data))"))
    }
  }
  if preset {
    vars.push("present : Word[32]")
    vars.push("data : " + bs)
    vars.push("priorhist : " + bs)
    conditions.push("!(present == word(0))")
    conditions.push("LENGTH(data) < 2147483648")
    conditions.push("val(dict)+LENGTH(data) <= 4294967296")
    conditions.push("val(p)+98656 <= mem_length(EL(memidx,s_mems(s)))")
    conditions.push(
      "val(dict)+LENGTH(data) <= mem_length(EL(memidx,s_mems(s)))",
    )
    conditions.push("LENGTH(priorhist) == LENGTH(\{hist})")
    for rs in [before, after] {
      rs.push("(val(word_sub(dict,word(4))),serialise_i32(word(LENGTH(data))))")
      rs.push("(val(dict),data)")
    }
    let pos = "val(word_add(p,word_sub(word(33024),word(LENGTH(\{hist})))))"
    before.push("(\{pos},priorhist)")
    after.push("(\{pos},\{hist})")
  }
  expected_call(
    "deflate_init",
    vars,
    params,
    conditions.join(" && "),
    before,
    "word(0)",
    after,
    "1000000000000000",
  )
}

///|
fn expected_init_cases() -> @kernel.Term raise {
  @bool.list_mk_conj(
    @list.List([
      expected_rejection(true, true),
      expected_rejection(true, false),
      expected_start(0, false),
      expected_start(0, true),
      expected_start(1, false),
      expected_start(1, true),
      expected_start(2, false),
    ]),
  )
}

///|
fn expected_init_total() -> @kernel.Term raise {
  @bool.mk_conj(
    expected_init_cases(),
    @bool.mk_conj(init_image_claim(), tm(live_base)),
  )
}

///|
fn close_initialization() -> Unit raise {
  let cases = [
    "short", "reject", "raw", "raw_dict", "zlib", "zlib_dict", "gzip",
  ]
  let packed = se_pack(cases.map(name => thm("se_init_" + name + "_total")))
  let init = @bool.mp(thm("se_collect_initial"), packed)
  let total = @logic.lemma_term(
    "deflate_init_total",
    expected_init_total(),
    @tactics.accept_tac(
      @bool.conj(packed, @bool.conj(init, thm("se_live_initial"))),
    ),
    kind="theorem",
    doc="Both error exits preserve the image. All five framing choices establish the streaming invariant and exact contiguous initial state, preserving the dictionary, state gaps and outside heap.",
  )
  let _ = @logic.lemma_term(
    "se_roundtrip_from_step",
    @bool.mk_imp(expected_step_total(), expected_roundtrip()),
    @tactics.accept_tac(
      @bool.mp(
        thm("se_driver_from_exports"),
        @bool.conjunct1(@bool.conjunct2(total)),
      ),
    ),
    kind="theorem",
    doc="Eliminates initialization from the driver composition rule using deflate_init_total. The remaining premise is exactly the independent step statement.",
  )
  let _ = @logic.lemma_term(
    "se_sync_roundtrip_from_step",
    @bool.mk_imp(expected_step_total(), expected_sync_roundtrip()),
    @tactics.accept_tac(
      @bool.mp(
        thm("se_sync_driver_from_exports"),
        @bool.conjunct1(@bool.conjunct2(total)),
      ),
    ),
    kind="theorem",
    doc="Eliminates initialization from the flush-schedule driver composition rule using deflate_init_total.",
  )
}

///|
/// The copy may consume the entire output capacity before the input is
/// touched. In that case the phase and input arguments stay arbitrary.
fn expected_exit(phase : Int32, pending : Bool) -> @kernel.Term raise {
  let partial_ = phase == 0
  let reply = if partial_ {
    "word(2)"
  } else if phase == 1 {
    "word(1)"
  } else {
    "word(0)"
  }
  let act = if phase == 1 { "word(0)" } else { "word(1)" }
  let args = if partial_ {
    ["p", "src", "i", "n", "dst", "j", "cap", "tab", "act"]
  } else {
    ["p", "src", "i", "word(0)", "dst", "j", "cap", "tab", act]
  }
  let phase_arg = if partial_ { "phase" } else { "word(\{phase})" }
  let end = if pending { "endpos" } else { "drainoff" }
  let controls = [
    "mode", "format", phase_arg, "blockwidth", "hist", "rawlen", end, "drainoff",
    "tailbits",
  ]
  let lengths = ["len", "tablelen", "srclen", "dstlen"]
  let words = (args + controls + lengths + ["used0", "made0", "status0"]).filter(v => {
      !v.has_prefix("word(")
    },
  )
  let bind = words
    .fold(init=[], (xs, v : String) => {
      if !xs.contains(v) {
        xs.push(v)
      }
      xs
    })
    .map(v => v + " : Word[32]")
  let count = if pending {
    "(if word_igt(word_sub(endpos,drainoff),cap) {cap} else {word_sub(endpos,drainoff)})"
  } else {
    "word(0)"
  }
  let dst = "val(word_add(dst,j))"
  let src = "val(word_add(p,word_add(drainoff,word(65792))))"
  let cells = (done : Bool) => {
    let values = if done {
      ["word(0)", count, reply]
    } else {
      ["used0", "made0", "status0"]
    }
    let contents = values + controls
    if done && phase >= 2 {
      contents[5] = "word(3)"
    }
    if done && pending {
      if partial_ {
        contents[10] = "word_add(drainoff,\{count})"
      } else {
        contents[9] = "word(0)"
        contents[10] = "word(0)"
      }
    }
    let rs = [0, 4, 32, 28, 24, 12, 44, 56, 60, 68, 64, 98604].mapi((k, n) => {
        "(val(word_add(p,word(\{n}))),serialise_i32(\{contents[k]}))"
      }) +
      ["p", "tab", "src", "dst"].mapi((k, p) => {
        "(val(word_sub(\{p},word(4))),serialise_i32(\{lengths[k]}))"
      })
    if pending {
      rs.push("(" + dst + "," + (if done { "chunk" } else { "prior" }) + ")")
      rs.push("(" + src + ",chunk)")
    }
    rs
  }
  let ok = [
    "se_check_0(" + (args + controls + lengths).join(",") + ") == word(0)",
  ]
  if pending {
    bind.push("chunk : " + bs)
    bind.push("prior : " + bs)
    ok.push("word_ilt(drainoff,endpos)")
    ok.push(
      (if partial_ { "" } else { "!" }) +
      "word_ilt(word_add(drainoff,\{count}),endpos)",
    )
    for v in ["chunk", "prior"] {
      ok.push("LENGTH(\{v}) == val(\{count})")
    }
    for bound in ["4294967296", "mem_length(EL(memidx,s_mems(s)))"] {
      for base in [dst, src] {
        ok.push("\{base}+val(\{count}) <= \{bound}")
      }
    }
  }
  expected_call(
    "deflate_step",
    bind,
    args,
    ok.join(" && "),
    cells(false),
    reply,
    cells(true),
    if pending {
      "13000000000"
    } else {
      "10000"
    },
  )
}

///|
fn expected_fill(fmt : Int32) -> @kernel.Term raise {
  let args = ["p", "src", "i", "n", "dst", "j", "cap", "tab", "word(0)"]
  let ctl = [
    "mode",
    "word(\{fmt})",
    "word(1)",
    "blockwidth",
    "hist",
    "rawlen",
    "drainoff",
    "drainoff",
    "tailbits",
  ]
  let lengths = ["len", "tablelen", "srclen", "dstlen"]
  let bind = ([
      "p", "src", "i", "n", "dst", "j", "cap", "tab", "mode", "blockwidth", "hist",
      "rawlen", "drainoff", "tailbits",
    ] +
    lengths +
    ["used0", "made0", "status0", "sum0", "size0"]).map(v => v + " : Word[32]") +
    ["input : " + bs, "prior : " + bs]
  let part = "take(val(n),drop(val(i),input))"
  let to = "val(word_add(p,word_add(rawlen,word(33024))))"
  let from = "val(word_add(src,i))"
  let sum = [
      "sum0",
      "word(adler32_seed_update(val(sum0),\{part}))",
      "crc32_public(sum0,\{part})",
    ][fmt]
  let cells = (done : Bool) => {
    let progress = if done {
      ["n", "word(0)", "word(1)"]
    } else {
      ["used0", "made0", "status0"]
    }
    let fields = progress + ctl
    if done {
      fields[8] = "word_add(n,rawlen)"
    }
    let cell = (offset : Int32, x : String) => {
      "(val(word_add(p,word(\{offset}))),serialise_i32(\{x}))"
    }
    let rs = [0, 4, 32, 28, 24, 12, 44, 56, 60, 68, 64, 98604].mapi((k, n) => {
        cell(n, fields[k])
      }) +
      ["p", "tab", "src", "dst"].mapi((k, p) => {
        "(val(word_sub(\{p},word(4))),serialise_i32(\{lengths[k]}))"
      })
    rs.push(cell(36, if done { sum } else { "sum0" }))
    rs.push(cell(40, if done { "word_add(size0,n)" } else { "size0" }))
    rs.push("(" + to + "," + (if done { part } else { "prior" }) + ")")
    rs.push("(val(src),input)")
    if fmt == 2 {
      rs.push("(val(tab),words_bytes(crc_slices))")
    }
    rs
  }
  let space = "word_sub(word(32768),rawlen)"
  let conditions = [
    "se_check_0(" + (args + ctl + lengths).join(",") + ") == word(0)",
    "word_igt(n,word(0))",
    "(if !word_igt(\{space},n) {\{space}} else {n}) == n",
    "val(i)+val(n) <= LENGTH(input)",
    "\{from} == val(src)+val(i)",
    "LENGTH(input) < 2147483648",
    "val(src)+LENGTH(input) <= 4294967296",
    "LENGTH(prior) == val(n)",
  ]
  for bound in ["4294967296", "mem_length(EL(memidx,s_mems(s)))"] {
    for a in [to, from] {
      conditions.push("\{a}+val(n) <= \{bound}")
    }
  }
  if fmt == 2 {
    conditions.push("val(tab)+8192 <= 4294967296")
  }
  expected_call(
    "deflate_step",
    bind,
    args,
    conditions.join(" && "),
    cells(false),
    "word(1)",
    cells(true),
    "1000000000000000",
  )
}

///|
/// ABI vocabulary for the successful step and schedule statements. The
/// caller supplies a fresh store, stack and outside heap on each call.
/// The entire state payload is carried between consecutive calls.
let abi_context : String = "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ frame : Wframe, ∀ memidx : Num, " +
  "∀ outside : \{heap}, ∀ stack : List[Value], ∀ p : Word[32], "

///|
let abi_native : String = "se_natives(inst,fs) && s_funcs(s) == fs && f_inst(frame) == inst && " +
  "smem_ind(inst) == SOME(memidx) && memidx < LENGTH(s_mems(s)) && globs_ok(s,frame)"

///|
let abi_config : String = "fmt <= 2 && mode <= 2 && (fmt == 2 → preset == NONE) && LENGTH(fast_seed(preset)) < 2147483648"

///|
let abi_types : String = "∀ fmt : Num, ∀ mode : Num, ∀ preset : Option[\{bs}], "

///|
let abi_step_vars : String = "∀ src : Word[32], ∀ dst : Word[32], ∀ table : Word[32], " +
  "∀ input : \{bs}, ∀ buf : \{bs}, ∀ tab : \{bs}, ∀ off : Num, ∀ pos : Num, "

///|
fn abi_bytes(address : String, data : String) -> String {
  "(val(word_sub(\{address},word(4))),serialise_i32(word(LENGTH(\{data})))),(val(\{address}),\{data})"
}

///|
fn abi_allocation(address : String, data : String) -> String {
  "4 <= val(\{address}) && LENGTH(\{data}) < 2147483648 && val(\{address})+LENGTH(\{data}) <= 4294967296"
}

///|
fn abi_regions(state : String, dest : String) -> String {
  "[" +
  [
    abi_bytes("p", state),
    abi_bytes("src", "input"),
    abi_bytes("dst", dest),
    abi_bytes("table", "tab"),
  ].join(",") +
  "]"
}

///|
fn abi_image(rs : String) -> String {
  "region_image(\{rs},outside,EL(memidx,s_mems(s)))"
}

///|
fn abi_execution(
  export_ : String,
  args : Array[String],
  post : String,
  cost : String,
) -> String raise {
  guard stream_manifest.functions.filter(f => f.exports.contains(export_))
    is [f] else {
    raise Failure("missing or duplicate export " + export_)
  }
  assert_eq(f.params, Array::make(args.length(), "i32"))
  assert_eq(f.results, ["i32"])
  let actual = "[" + args.map(x => "V_num(ConstInt32(\{x}))").join(",") + "]"
  "se_execution(\{f.index},fs,inst,s,frame,memidx,outside,stack,\{actual}," +
  "(rc : Word[32]) => (after : \{regions}) => (\{post}),\{cost})"
}

///|
fn abi_word(state : String, off : Int32, value : String) -> String {
  "take(4,drop(\{off},\{state})) == serialise_i32(word(\{value}))"
}

///|
fn abi_step_ready() -> String {
  [
    abi_native,
    abi_allocation("p", "state"),
    abi_allocation("src", "input"),
    abi_allocation("dst", "buf"),
    abi_allocation("table", "tab"),
    "off+n <= LENGTH(input)",
    "pos+cap <= LENGTH(buf)",
    "(fmt == 2 → 8192 <= LENGTH(tab) && crc_table_ok(take(8192,tab)))",
    abi_image(abi_regions("state", "buf")),
  ].join(" && ")
}

///|
fn init_image_claim() -> @kernel.Term raise {
  let rs = (state : String) => {
    "[" +
    abi_bytes("p", state) +
    "," +
    abi_bytes("dict", "fast_seed(preset)") +
    "]"
  }
  let run = abi_execution(
    "deflate_init",
    ["p", "word(fmt)", "word(mode)", "dict", "has"],
    "rc == word(0) && after == " + rs("se_initial(dirty,fmt,mode,preset)"),
    se_init_cost,
  )
  tm(
    abi_types +
    abi_config +
    " → (" +
    abi_context +
    "∀ dirty : \{bs}, ∀ dict : Word[32], ∀ has : Word[32], " +
    "\{abi_native} && se_required(mode) <= LENGTH(dirty) && " +
    abi_allocation("p", "dirty") +
    " && " +
    abi_allocation("dict", "fast_seed(preset)") +
    " && " +
    "((has == word(0)) == (preset == NONE)) && " +
    abi_image(rs("dirty")) +
    " → " +
    run +
    ")",
  )
}

///|
/// The observed progress words, status and modified destination slice
/// must describe the same call. The continuation quantifies the next
/// state only after the kernel has checked the concrete result image.
fn abi_step_post(next : String) -> String {
  let edited = "APPEND(take(pos,buf),APPEND(part,drop(pos+LENGTH(part),buf)))"
  let post =
    $|∃ updated : \{bs}, ∃ used : Num, ∃ part : \{bs}, ∃ status : Num,
    #|LENGTH(updated) == LENGTH(state) && used <= n && LENGTH(part) <= cap &&
    $|rc == word(status) && \{abi_word("updated",0,"used")} &&
    $|\{abi_word("updated",4,"LENGTH(part)")} && \{abi_word("updated",32,"status")} &&
    $|after == \{abi_regions("updated",edited)} &&
    #|((status == 0 && action == 1 && used == n) ||
    #| (status == 1 && action == 0 && used == n) ||
    #| (status == 4 && action == 2 && used == n) ||
    #| (status == 2 && LENGTH(part) == cap)) &&
    $|(\{next})
  post
}

///|
let abi_step_actuals : Array[String] = [
  "p", "src", "word(off)", "word(n)", "dst", "word(pos)", "word(cap)", "table", "word(action)",
]

///|
fn abi_step_run(next : String) -> String raise {
  abi_execution(
    "deflate_step",
    abi_step_actuals,
    abi_step_post(next),
    "(n+32770)*cost",
  )
}

///|
fn abi_advance() -> String {
  let accepted = "APPEND(seen,take(used,drop(off,input)))"
  let fl_next = "(if phase == 1 && action == 2 && (status == 4 || next_phase == 4) { flushes+1 } else { flushes })"
  let advance =
    #|∃ next_phase : Num, ∃ filled : Num, ∃ drained : Num, ∃ pending_end : Num,
    $|\{abi_word("updated",60,"filled")} && \{abi_word("updated",64,"drained")} &&
    $|\{abi_word("updated",68,"pending_end")} && drained <= pending_end && pending_end <= 32800 &&
    #|se_result(n,cap,action,(status,next_phase,filled,pending_end-drained,n-used,cap-LENGTH(part))) &&
    $|inv(updated,\{accepted},APPEND(sent,part),next_phase,proper && (debt == 0 || 0 < n),n-used,\{fl_next}) &&
    #|((status == 0 && next_phase == 3) ||
    #| (status == 1 && next_phase == 1) ||
    #| (status == 4 && next_phase == 1 && action == 2 && used == n && filled == 0) ||
    #| (status == 2 && (next_phase == 1 || (next_phase == 2 && action == 1 && used == n) || (next_phase == 4 && action == 2 && used == n)))) &&
    #|((phase == 3 → status == 0 && used == 0 && part == NIL) &&
    #| (phase == 4 → status == 4 || (status == 2 && next_phase == 4)))
  advance
}

///|
/// Quantifying over the invariant makes its representation private. Its
/// base case, preservation, and the meaning of Done are all obligations.
/// No reachability or block-trace hypothesis is supplied by the caller.
/// The driver has to retry an unconsumed suffix. A nonfinal block may
/// already have been chosen on the strength of its first byte. Keep
/// safety and the progress words unconditional even for a caller that
/// drops that suffix and immediately issues an empty Finish.
fn expected_step_total() -> @kernel.Term raise {
  let inv = "inv(state,seen,sent,phase,proper,debt,flushes)"
  let step = abi_step_run(abi_advance())
  let bound = "sync_deflate_bound(LENGTH(seen),flushes,stream_overhead(fmt,preset))"
  let induction = tm(
    (
      $|∃ cost : Num, 0 < cost && (\{abi_types}\{abi_config} →
      $| (∃ inv : (\{bs},\{bs},\{bs},Num,Bool,Num,Num) -> Bool,
      $| (∀ dirty : \{bs}, se_required(mode) <= LENGTH(dirty) && LENGTH(dirty) < 2147483648 →
      #|   inv(se_initial(dirty,fmt,mode,preset),NIL,NIL,1,true,0,0)) &&
      $| (∀ state : \{bs}, ∀ seen : \{bs}, ∀ sent : \{bs}, ∀ phase : Num, ∀ proper : Bool, ∀ debt : Num, ∀ flushes : Num, \{inv} →
      #|   se_required(mode) <= LENGTH(state) && LENGTH(state) < 2147483648 &&
      $|   1 <= phase && phase <= 4 && \{abi_word("state",12,"phase")} &&
      $|   \{abi_word("state",24,"fmt")} && \{abi_word("state",28,"mode")} &&
      $|   (proper → LENGTH(sent) <= \{bound}) &&
      $|   (proper → phase == 3 → (∃ body : \{bs}, stream_sync_payload(mode,stream_seed(fmt,preset),seen,flushes,body) &&
      #|      sent == stream_frame(fmt,preset,seen,body))) &&
      $|   (\{abi_context}\{abi_step_vars}∀ n : Num, ∀ cap : Num, ∀ action : Num,
      $|     action <= 2 && (phase == 1 || (n == 0 && (if phase == 4 { action == 2 } else { action == 1 }))) && \{abi_step_ready()} → \{step}))))
    ),
  )
  @bool.list_mk_conj(
    @list.List([
      expected_rejection(false, true),
      expected_rejection(false, false),
      induction,
    ]),
  )
}

///|
/// Each successful initialization starts the driver at call zero. Its
/// invariant is required at every non-terminal output of every execution.
/// A strictly increasing call number below stream_call_bound gives a
/// finite bound even if successive buffers have capacity one.
fn expected_roundtrip() -> @kernel.Term raise {
  let flat = "stream_flat(chunks)"
  let overhead = "stream_overhead(fmt,preset)"
  let budget = "stream_call_bound(chunks,\{overhead})"
  let initial = "[" +
    abi_bytes("p", "dirty") +
    "," +
    abi_bytes("dict", "fast_seed(preset)") +
    "]"
  let booted = "[" +
    abi_bytes("p", "first") +
    "," +
    abi_bytes("dict", "fast_seed(preset)") +
    "]"
  let boot = abi_execution(
    "deflate_init",
    ["p", "word(fmt)", "word(mode)", "dict", "has"],
    "rc == word(0) && (∃ first : \{bs}, after == \{booted} && first == se_initial(dirty,fmt,mode,preset) && drive(0,first,chunks,NIL,NIL))",
    "cost",
  )
  let chunk = "(if queue == NIL { NIL } else { HD(queue) })"
  let action = "(if queue == NIL || (finish_last && TL(queue) == NIL) { 1 } else { 0 })"
  let wire = "APPEND(sent,part)"
  let accepted = "APPEND(seen,take(used,\{chunk}))"
  let retry = "(if queue == NIL { NIL } else { CONS(drop(used,HD(queue)),TL(queue)) })"
  let remaining = "(if status == 2 { \{retry} } else { TL(queue) })"
  let src = "APPEND(\{wire},z)"
  let end =
    $|  \{accepted} == \{flat} && 0 < t+1 && t+1 <= \{budget} &&
    $|  LENGTH(\{wire}) <= deflate_bound(LENGTH(\{flat}),\{overhead}) &&
    $|  (∀ z : \{bs}, ∀ limit : Num, LENGTH(\{flat}) <= limit →
    $|    (if fmt == 0 { spec_flate_dict_into(fast_seed(preset),\{src},limit) }
    $|     else if fmt == 1 { spec_zlib_dict_into(preset,\{src},limit) }
    $|     else { spec_gzip_member_into(\{src},limit) }) == Ok(\{flat},LENGTH(\{wire})))
  let advance = "if status == 0 { \{end} } else { drive(t+1,updated,\{remaining},\{accepted},\{wire}) }"
  let step = abi_step_run(advance)
  tm(
    (
      $|\{abi_types}∀ chunks : List[\{bs}], ∀ caps : (Num) -> Num, ∀ finish_last : Bool,
      $|\{abi_config} && (∀ i : Num, 0 < caps(i) && caps(i) < 2147483648) &&
      $|ALL((ch : \{bs}) => LENGTH(ch) < 2147483648,chunks) →
      $|(∃ cost : Num, ∃ drive : (Num,\{bs},List[\{bs}],\{bs},\{bs}) -> Bool,
      $| 0 < cost && (\{abi_context}∀ dirty : \{bs}, ∀ dict : Word[32], ∀ has : Word[32],
      $|   \{abi_native} && se_required(mode) <= LENGTH(dirty) &&
      $|   \{abi_allocation("p","dirty")} && \{abi_allocation("dict","fast_seed(preset)")} &&
      $|   ((has == word(0)) == (preset == NONE)) && \{abi_image(initial)} → \{boot}) &&
      $| (∀ t : Num, ∀ state : \{bs}, ∀ queue : List[\{bs}], ∀ seen : \{bs}, ∀ sent : \{bs},
      $|   drive(t,state,queue,seen,sent) → t < \{budget} &&
      $|   APPEND(seen,stream_flat(queue)) == \{flat} &&
      $|   (\{abi_context}\{abi_step_vars}∀ n : Num, ∀ cap : Num, ∀ action : Num,
      $|     n == LENGTH(\{chunk}) && cap == caps(t) && action == \{action} &&
      $|     take(n,drop(off,input)) == \{chunk} && \{abi_step_ready()} → \{step})))
    ),
  )
}

///|
fn expected_sync_roundtrip() -> @kernel.Term raise {
  let flat = "sync_flat(qs)"
  let flushes = "sync_flushes(qs)"
  let overhead = "stream_overhead(fmt,preset)"
  let bound = "sync_deflate_bound(LENGTH(\{flat}),\{flushes},\{overhead})"
  let budget = "LENGTH(qs)+\{bound}+1"
  let initial = "[" +
    abi_bytes("p", "dirty") +
    "," +
    abi_bytes("dict", "fast_seed(preset)") +
    "]"
  let booted = "[" +
    abi_bytes("p", "first") +
    "," +
    abi_bytes("dict", "fast_seed(preset)") +
    "]"
  let boot = abi_execution(
    "deflate_init",
    ["p", "word(fmt)", "word(mode)", "dict", "has"],
    "rc == word(0) && (∃ first : \{bs}, after == \{booted} && first == se_initial(dirty,fmt,mode,preset) && drive(0,first,qs,NIL,NIL))",
    "cost",
  )
  let chunk = "(if queue == NIL { NIL } else { FST(HD(queue)) })"
  let action = "(if queue == NIL { 1 } else if SND(HD(queue)) { 2 } else if finish_last && TL(queue) == NIL { 1 } else { 0 })"
  let wire = "APPEND(sent,part)"
  let accepted = "APPEND(seen,take(used,\{chunk}))"
  let retry = "(if queue == NIL { NIL } else { CONS((drop(used,FST(HD(queue))),SND(HD(queue))),TL(queue)) })"
  let remaining = "(if status == 2 { \{retry} } else { TL(queue) })"
  let src = "APPEND(\{wire},z)"
  let end =
    $|  \{accepted} == \{flat} && 0 < t+1 && t+1 <= \{budget} &&
    $|  LENGTH(\{wire}) <= \{bound} &&
    $|  (∀ z : \{bs}, ∀ limit : Num, LENGTH(\{flat}) <= limit →
    $|    (if fmt == 0 { spec_flate_dict_into(fast_seed(preset),\{src},limit) }
    $|     else if fmt == 1 { spec_zlib_dict_into(preset,\{src},limit) }
    $|     else { spec_gzip_member_into(\{src},limit) }) == Ok(\{flat},LENGTH(\{wire})))
  let advance = "if status == 0 { \{end} } else { drive(t+1,updated,\{remaining},\{accepted},\{wire}) }"
  let step = abi_step_run(advance)
  tm(
    (
      $|\{abi_types}∀ qs : List[(\{bs},Bool)], ∀ caps : (Num) -> Num, ∀ finish_last : Bool,
      $|\{abi_config} && (∀ i : Num, 0 < caps(i) && caps(i) < 2147483648) &&
      $|ALL((ch : (\{bs},Bool)) => LENGTH(FST(ch)) < 2147483648,qs) →
      $|(∃ cost : Num, ∃ drive : (Num,\{bs},List[(\{bs},Bool)],\{bs},\{bs}) -> Bool,
      $| 0 < cost && (\{abi_context}∀ dirty : \{bs}, ∀ dict : Word[32], ∀ has : Word[32],
      $|   \{abi_native} && se_required(mode) <= LENGTH(dirty) &&
      $|   \{abi_allocation("p","dirty")} && \{abi_allocation("dict","fast_seed(preset)")} &&
      $|   ((has == word(0)) == (preset == NONE)) && \{abi_image(initial)} → \{boot}) &&
      $| (∀ t : Num, ∀ state : \{bs}, ∀ queue : List[(\{bs},Bool)], ∀ seen : \{bs}, ∀ sent : \{bs},
      $|   drive(t,state,queue,seen,sent) → t < \{budget} &&
      $|   APPEND(seen,sync_flat(queue)) == \{flat} &&
      $|   (\{abi_context}\{abi_step_vars}∀ n : Num, ∀ cap : Num, ∀ action : Num,
      $|     n == LENGTH(\{chunk}) && cap == caps(t) && action == \{action} &&
      $|     take(n,drop(off,input)) == \{chunk} && \{abi_step_ready()} → \{step})))
    ),
  )
}

///|
fn close_streaming() -> Unit raise {
  let total = @logic.lemma_term(
    "deflate_step_total",
    expected_step_total(),
    @tactics.accept_tac(
      @bool.mp(thm("se_step_from_entry"), thm("se_step_entry_total")),
    ),
    kind="theorem",
    doc="The exported step terminates on the whole input image. Rejections preserve that image. An accepted call preserves the streaming invariant and reports the exact input consumed, bytes written and status.",
  )
  let _ = @logic.lemma_term(
    "stream_encode_roundtrip",
    expected_roundtrip(),
    @tactics.accept_tac(@bool.mp(thm("se_roundtrip_from_step"), total)),
    kind="theorem",
    doc="Every finite input partition and positive output schedule completes within the driver bound. The emitted stream meets deflate_bound and inverts against the format decoder for every suffix and sufficient output limit.",
  )
  let _ = @logic.lemma_term(
    "stream_encode_sync_roundtrip",
    expected_sync_roundtrip(),
    @tactics.accept_tac(@bool.mp(thm("se_sync_roundtrip_from_step"), total)),
    kind="theorem",
    doc="Every finite schedule of Continue and SyncFlush chunks followed by Finish completes within the flush-adjusted call and byte bounds and inverts against the format decoder for every suffix and sufficient output limit.",
  )
}

///|
fn expected_source_contract(
  native_q : @quote.Quote,
  code_q : @quote.Quote,
  param_count : Int,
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
  let sig_results = @lists.mk_list(@list.List([i32_ty]), valtype_ty)
  let ts = @lists.mk_list(@list.List([]), valtype_ty)
  let zeros = @proofutil.value_list([])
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
fn rel_frame() -> @kernel.Term raise {
  @kernel.mk_var(
    "fp",
    @quote.elab_type(
      @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
    ),
  )
}

///|
fn expected_address_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_address_source_native(inst)"),
    @quote.q("se_address_source_code"),
    1,
    [rel_w32("p"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p))] &&
        #|fp(gs,ms,h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(p))] &&
        #|fp(gs,ms,h)
      ),
    ),
    @quote.q("1"),
  )
}

///|
fn expected_read_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_read_source_native(inst)"),
    @quote.q("se_read_source_code"),
    2,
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
fn expected_write_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_write_source_native(inst)"),
    @quote.q("se_write_source_code"),
    3,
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
        #|vs == [V_num(ConstInt32(word(0)))] &&
        #|star(pts(val(word_add(p,j)),serialise_i32(x)),fp(gs,ms),h)
      ),
    ),
    @quote.q("5"),
  )
}

///|
fn expected_write_be_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_write_be_source_native(inst)"),
    @quote.q("se_write_be_source_code"),
    3,
    [rel_w32("p"), rel_w32("j"), rel_w32("x"), rel_bytes("old"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(x))] &&
        #|(val(word_add(p,j))+4 <= 4294967296 && LENGTH(old) == 4) &&
        #|star(pts(val(word_add(p,j)),old),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(0)))] &&
        #|star(pts(val(word_add(p,j)),store_be32(val(x))),fp(gs,ms),h)
      ),
    ),
    @quote.q("19"),
  )
}

///|
fn expected_clear_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_clear_source_native(inst)"),
    @quote.q("se_clear_source_code"),
    1,
    [rel_w32("p"), rel_bytes("header"), rel_bytes("work"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p))] &&
        #|(LENGTH(header) == 256 && LENGTH(work) == 24 &&
        #| val(p)+256 <= 4294967296 && val(word_add(p,word(98592)))+24 <= 4294967296) &&
        #|star(pts(val(p),header),star(pts(val(word_add(p,word(98592))),work),fp(gs,ms)),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(0)))] &&
        #|star(pts(val(p),REPLICATE(256,(word(0) : Word[8]))),
        #|  star(pts(val(word_add(p,word(98592))),REPLICATE(24,(word(0) : Word[8]))),fp(gs,ms)),h)
      ),
    ),
    @quote.q("17179869185"),
  )
}

///|
fn expected_copy_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_copy_source_native(inst)"),
    @quote.q("se_copy_source_code"),
    5,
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
        #|vs == [V_num(ConstInt32(word(0)))] &&
        #|star(pts(val(word_add(p,j)),data),star(pts(val(word_add(src,i)),data),fp(gs,ms)),h)
      ),
    ),
    @quote.q("12884901893"),
  )
}

///|
fn expected_write16_source_total() -> @kernel.Term raise {
  expected_source_contract(
    @quote.q("se_write16_source_native(inst)"),
    @quote.q("se_write16_source_code"),
    3,
    [rel_w32("p"), rel_w32("j"), rel_w32("x"), rel_bytes("old"), rel_frame()],
    @quote.q(
      (
        #|vs == NIL && lc == APPEND(args,zs) &&
        #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(x))] &&
        #|LENGTH(old) == 2 &&
        #|star(pts(val(word_add(p,j)),old),fp(gs,ms),h)
      ),
    ),
    @quote.q(
      (
        #|vs == [V_num(ConstInt32(word(0)))] &&
        #|star(pts(val(word_add(p,j)),store_le16(val(x))),fp(gs,ms),h)
      ),
    ),
    @quote.q("5"),
  )
}

///|
/// The release checker compares these terms against closed kernel
/// theorems. None of these statements depends on proof conclusions.
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  {
    "deflate_init_total": expected_init_total(),
    "deflate_step_total": expected_step_total(),
    "stream_encode_roundtrip": expected_roundtrip(),
    "stream_encode_sync_roundtrip": expected_sync_roundtrip(),
    "se_address_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_address_source_code")),
      address_func.code_term(),
    ),
    "se_address_source_total": expected_address_source_total(),
    "se_read_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_read_source_code")),
      read_func.code_term(),
    ),
    "se_read_source_total": expected_read_source_total(),
    "se_write_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_write_source_code")),
      write_func.code_term(),
    ),
    "se_write_source_total": expected_write_source_total(),
    "se_write_be_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_write_be_source_code")),
      write_be_func.code_term(),
    ),
    "se_write_be_source_total": expected_write_be_source_total(),
    "se_clear_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_clear_source_code")),
      clear_func.code_term(),
    ),
    "se_clear_source_total": expected_clear_source_total(),
    "se_copy_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_copy_source_code")),
      copy_func.code_term(),
    ),
    "se_copy_source_total": expected_copy_source_total(),
    "se_write16_source_code": @basics.mk_eq(
      @quote.elab_term(@quote.q("se_write16_source_code")),
      write16_func.code_term(),
    ),
    "se_write16_source_total": expected_write16_source_total(),
  }
}
