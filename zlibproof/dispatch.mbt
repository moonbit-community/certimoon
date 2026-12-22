// Length reads borrow the three headers in sequence. The header result
// determines the window. A successful raw call owns the private cursor,
// and only a complete trailer makes the metadata available to Adler-32.

///|
fn dispatch_calls(funcs : Array[FunctionSpec]) -> Array[(Int,Array[String])] raise {
  let inst = "(inst : Inst)"
  let f = funcs[role("dispatch").ordinal]
  let calls = length_calls(funcs)
  let args = [inst] + f.terms()
  let src_pts = "pts(val((src : Word[32])),(input : \{bs}))"
  calls.push((role("header").ordinal,args[:args.length()-1].to_owned()+["true",args.last().unwrap()]))
  calls.push((role("raw").ordinal,args[:args.length()-1].to_owned()+
    ["zwindow(\{source})","2",as_word("src"),"(NIL : \{bs})",ready,args.last().unwrap()]))
  calls.push((role("trailer").ordinal,args[:args.length()-1].to_owned()+[payload,res,"true",args.last().unwrap()]))
  let rest = [
      src_pts,
      "pts(val((dst : Word[32]))+LENGTH(\{produced}),zrest(LENGTH(\{produced}),(buf : \{bs})))",
      cell("work", 0, "word(zpos(\{res})+4)"),
      "zroom((work : Word[32]))",
    ] +
    headers()
  calls.push(
    (
      role("finish").ordinal,
      [
        inst,
        as_word("dst"),
        as_word("work"),
        produced,
        as_word("word(adler_trailer((input : \{bs}),zpos(\{res})))"),
        "LENGTH((buf : \{bs}))",
        post_facts,
        region(stars(rest, frame)),
      ],
    ),
  )
  calls
}

///|
fn sign_tac() -> @tactics.Tactic raise {
  seq([
    both([thm("wasm_bool_zero"), thm("zfits")]),
    @logic.split_conjs(),
    have("LENGTH(\{produced}) < 2147483648", @int.asm_arith_tac),
    @tactics.mp_tac(at("zmember_sign", [res])),
    arw([]),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
  ])
}

///|
fn finish_pre() -> @tactics.Tactic raise {
  seq([
    sign_tac(),
    have("!(val((nw : Word[32])) < 4096)", @int.asm_arith_tac),
    have(
      "val((dst : Word[32]))+LENGTH(\{produced}) <= 4294967296",
      @int.asm_arith_tac,
    ),
    take_star(),
    arw(
      ["zmeta", "zmember_ret", "zexpected", "zcount", "zdata", "pts_split"].map(
        thm,
      ) +
      star_rules(),
    ),
  ])
}

///|
fn head_sign() -> @tactics.Tactic raise {
  seq([both([thm("wasm_bool_zero"),thm("zhead_sign")]),@logic.split_conjs()])
}

///|
fn raw_pre() -> @tactics.Tactic raise {
  seq([
    head_sign(),
    @tactics.mp_tac(at("zready_bounds",[source,"val((nw : Word[32]))"])),
    arw([thm("zhead")]),strip(),arw([]),
  ])
}

///|
fn dispatch_plan(funcs : Array[FunctionSpec]) -> @inflateproof.Dispatch raise {
  {
    calls:dispatch_calls(funcs),
    lengths:[([],3),([],7),([reg_vars[0],reg_vars[1]],8)],
    arms:[
      {slot:4,value:head_result,facts:limits,memory:memory(original,frame),prepare:raw_pre()},
      {slot:5,value:"zmember_ret(\{payload})",facts:payload_facts,memory:raw_memory(payload),prepare:legacy_success()},
      {slot:6,value:member_result,facts:post_facts,memory:memory(written,frame),prepare:finish_pre()},
    ],
  }
}

///|
fn prove_dispatch(
  funcs : Array[FunctionSpec],
  specs : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let f = funcs[role("dispatch").ordinal]
  let early = seq([
    head_sign(),take_star(),
    arw(["zmember","zhead","zearly"].map(thm)),
    @tactics.repeat_tac(@class.cond_cases_tac),
    arw(["zreturn","zfits","zcount","zexpected","zkind","zout","zdata","zrest"].map(thm)+[@lists.thm("REVERSE"),@lists.thm("LENGTH"),@lists.thm("APPEND"),@arith.thm("LE_0")]+star_rules()),
    calc(),arw([]),@int.asm_arith_tac,
  ])
  let invalid = seq([
    raw_sign(payload),take_star(),
    arw(["zmember","zframed","zreturn","zcount","zexpected","zraw_meta","zfits"].map(thm)+star_rules()),
  ])
  let post = seq([sign_tac(), arw([thm("zreturn")])])
  let done = seq([
    sign_tac(),
    have("!(val((nw : Word[32])) < 4096)", @int.asm_arith_tac),
    take_star(),
    arw(
      ["zreturn", "zmeta", "zexpected", "zcount", "zdata", "pts_split"].map(thm) +
      star_rules(),
    ),
  ])
  sym_prove(
    "zlib_dispatch_body",
    f.body(),
    [],
    [early,raw_pre(),invalid,legacy_success(),post,finish_pre(),done],
    specs~,
    calls=dispatch_calls(funcs),
    rws=call_rules(),
    kind="lemma",
  )
}

///|
fn legacy_success() -> @tactics.Tactic raise {
  seq([raw_sign(payload),take_star(),arw(["zraw_meta","zmember_ret","zmember"].map(thm)+star_rules())])
}
