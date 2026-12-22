///|
pub fn le(n : Int32) -> Array[Int32] {
  [n & 255, (n >> 8) & 255, (n >> 16) & 255, (n >> 24) & 255]
}

///|
pub fn byte_terms(bytes : Array[Int32]) -> String {
  "(" + hol_list(bytes.map(n => "word(\{n})")) + " : " + bs + ")"
}

///|
/// The only existential in the initial layout is the arbitrary scratch
/// vector. Its witness is 1,022 copies of the dirty word 0xaaaaaaaa.
pub fn discharge(h : @kernel.Term, conv : @equal.Conv) -> @kernel.Thm raise {
  if @basics.is_conj(h) {
    let (a, b) = @basics.dest_conj(h)
    return @bool.conj(discharge(a, conv), discharge(b, conv))
  }
  let eq = conv(h)
  let normal = @equal.rhs(@kernel.concl(eq))
  if @basics.is_exists(normal) {
    let ok = @tactics.prove(
      normal,
      seq([
        @tactics.exists_tac(tm("REPLICATE(1022,\{canary_word})")),
        @tactics.conv_tac(conv),
      ]),
    )
    return @kernel.eq_mp(@equal.sym(eq), ok)
  }
  @bool.eqt_elim(eq) catch {
    _ => raise Failure("undischarged decoder premise: " + @logic.show(normal))
  }
}

///|
/// Prove the exact region premise by splitting the actual buffer image.
/// Normalize addresses and lengths, keeping 4 KiB of scratch symbolic.
fn concrete_placement(goal : @kernel.Term) -> @kernel.Thm raise {
  let mem = @kernel.rand(goal)
  let whole = @bool.ispec(mem, @tactics.prove(
    tm("∀ m : \{mem_type}, pts(0,SND(m),heap_of(m))"),
    rw([thm("pts"), thm("heap_of_pts_heap")]),
  ))
  let normalize = @tactics.conv_tac(@equal.repeatc(@equal.changed_conv(
    @equal.thenc(@words.word_reduce_conv, @equal.thenc(@simp.rewrite_conv(ths([
      @lists.thm("LENGTH"), @lists.thm("LENGTH_REPLICATE"), @pair.thm("PAIR_EQ"),
      @pair.thm("FST"), @pair.thm("SND"), thm("serialise_i32_length"),
      thm("length_words_bytes"), thm("pts_nil"), thm("star_emp_l"),
    ])), @calc_num.num_reduce_conv)),
  )))
  @tactics.prove(goal, seq([
    rw([thm("zlib_placed")]),
    normalize,
    @tactics.try_tac(exs(["REPLICATE(1022,\{canary_word})"])),
    @tactics.mp_tac(whole),
    rw([@wasm.thm("s_mems"), @lists.thm("EL"), @lists.thm("HD"), @pair.thm("SND"),
      @equal.gsym(thm("region_whole")), thm("zlib_regions"), thm("zheader_regions"),
      thm("region_cons"), @equal.gsym(thm("pts"))]),
    normalize,
    rw([thm("pts_split")]),
    normalize,
    rw(star_rules()),
    @logic.show_goal("concrete placement"),
  ]))
}

///|
/// A complete dirty image with one framed canary. The work object either
/// owns the full prefix or leaves even its one-byte payload in the frame.
fn placement_cases(
  check : (Array[String], String, String) -> Unit raise,
) -> Unit raise {
  let word = (n : Int) => as_word("word(\{n})")
  let scratch = "words_bytes(REPLICATE(1022,\{canary_word}))"
  let dirty = byte_terms([221])
  for order in [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]] {
    for nw in [1,4096] {
      let addr = [0,0,0]
      let chunks = []
      let mut offset = 0
      if nw == 4096 {
        chunks.push(dirty)
        offset = 1
      }
      let input = byte_terms([120,1])
      let dest = byte_terms([221,222,223])
      let sizes = [2,3,nw]
      for i in order {
        chunks.push("serialise_i32(\{word(sizes[i])})")
        addr[i] = offset + 4
        offset += 4 + sizes[i]
        if i < 2 {
          chunks.push(if i == 0 { input } else { dest })
        } else if nw == 1 {
          chunks.push(dirty)
        } else {
          chunks.push("serialise_i32(\{canary_word})")
          chunks.push("serialise_i32(\{canary_word})")
          chunks.push(scratch)
        }
      }
      let last = chunks.pop().unwrap()
      let image = chunks.rev_fold(init=last, (tail, head) => "APPEND(\{head},\{tail})")
      let outside = "pts_heap(\{if nw == 1 { addr[2] } else { 0 }},\{dirty})"
      check(addr.map(word) + [word(nw),input,dest,canary_word,canary_word], outside, image)
    }
  }
  // All three payloads empty, sharing a single static four-byte header.
  let nil = byte_terms([])
  check([word(4),word(4),word(4),word(0),nil,nil,word(0),word(0)],
    "pts_heap(4,\{dirty})", "APPEND(serialise_i32(\{word(0)}),\{dirty})")
}

///|
pub fn check_layouts(
  name : String,
  fs : String,
  witness_inst : String,
) -> Unit raise {
  let frame = "Wframe(NIL,\{witness_inst})"
  let compute = @wasm.compute_conv([
    thm("globs_ok"), thm("gvals"), @bool.conjunct1(@arith.thm("LT")),
  ])
  let conv = (h : @kernel.Term) => {
    if @logic.head_name(h) == "zlib_placed" {
      @bool.eqt_intro(concrete_placement(h))
    } else {
      compute(h)
    }
  }
  placement_cases((args, outside, image) => {
    let store = "Wstore(\{fs},NIL,[(Limit_t(0,NONE),\{image})],NIL,NIL,NIL)"
    let total = specialize(thm(name),
      [fs,witness_inst,store,frame,"0"] + args + [outside,"(NIL : List[Value])"])
    let facts = discharge(@basics.dest_imp(@kernel.concl(total)).0, conv)
    assert_true(@kernel.hyp(@bool.mp(total, facts)).is_empty())
  })
}
