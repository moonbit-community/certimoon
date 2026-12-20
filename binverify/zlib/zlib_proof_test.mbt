// Gates A and B cover a fixed-size test member. The five programs
// are exactly the release closure in zlib_code_test.mbt. In particular,
// function 3 is a real call-through wrapper and function 0 reads lengths.

///|
using @logic {
  body_post,
  body_pre,
  call_post,
  call_pre,
  def,
  fprop,
  have,
  heap,
  hprop,
  lemma,
  program,
  rty,
  sassn,
  section,
  seq,
  solve,
  subst_vars,
  sym_prove,
  thm,
  ths,
  tm,
  w32,
  w8,
}

///|
let zlib_theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
fn zlib_extension() -> @logic.Extension raise {
  if zlib_theory.val is Some(ext) {
    return ext
  }
  let ext = @logic.extend_theory(
    "zlib",
    build_zlib,
    title="Gates A and B · compiled two-leaf zlib spike",
  )
  zlib_theory.val = Some(ext)
  ext
}

///|
fn i32(x : String) -> String {
  "V_num(ConstInt32((\{x} : \{w32})))"
}

///|
fn hol_list(items : Array[String]) -> String {
  if items.is_empty() {
    "NIL"
  } else {
    "[" + items.join(", ") + "]"
  }
}

///|
fn values(xs : Array[String]) -> String {
  hol_list(xs.map(i32))
}

///|
let zero : String = "word(0)"

///|
let eight : String = "word(8)"

///|
let twelve : String = "word(12)"

///|
let invalid : String = "word(4294967295)"

///|
let module_vars : String = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
let reg_vars : Array[String] = ["src", "ni", "dst", "nd", "work", "nw"]

///|
fn as_word(s : String) -> String {
  "(\{s} : \{w32})"
}

///|
fn refill_locals(regs : Array[String], x : String, phase : Int32) -> String {
  let shl = (y : String) => "word_jshl(\{y},word(16))"
  let high = "word_jushr(\{x},word(16))"
  let scratch = match phase {
    0 => [x, zero, "word(2)"]
    1 => [shl(x), high, "word(1)"]
    _ => [zero, x, zero]
  }
  hol_list(regs + scratch.map(i32))
}

///|
/// At the back edge the upper half has been collected and the lower
/// half has moved into position. Both phases preserve the entire heap.
fn refill_inv(regs : Array[String], x : String, region : String) -> String {
  let before = refill_locals(regs, x, 0)
  let halfway = refill_locals(regs, x, 1)
  "(lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (lc == \{before} || lc == \{halfway}) && (\{region})(gs,ms,h)"
}

///|
fn refill_rules() -> Array[@kernel.Thm] raise {
  let blast = seq([
    @tactics.gen_tac,
    @simp.rewrite_tac(
      ths([
        @words.thm("word_jshl"),
        @words.thm("word_jushr"),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_32"),
      ]),
    ),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    g => @tactics.accept_tac(@words.word_blast(g.1))(g),
  ])
  let shl = (x : String) => "word_jshl(\{x},word(16))"
  let shr = (x : String) => "word_jushr(\{x},word(16))"
  [
    lemma(
      "zlib_refill_first",
      "∀ x : \{w32}, word_or(\{shl(zero)},\{shr("x")}) == \{shr("x")}",
      blast,
    ),
    lemma(
      "zlib_refill_second",
      "∀ x : \{w32}, word_or(\{shl(shr("x"))},\{shr(shl("x"))}) == x",
      blast,
    ),
    lemma(
      "zlib_refill_empty",
      "∀ x : \{w32}, \{shl(shl("x"))} == word(0)",
      seq([
        @tactics.gen_tac,
        @simp.rewrite_tac(
          ths([@words.thm("word_jshl"), @words.thm("WORD_SHL_COMPOSE")]),
        ),
        @tactics.match_mp_tac(@words.thm("WORD_SHL_TRIVIAL")),
        @simp.rewrite_tac(
          ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        ),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
      ]),
    ),
    @words.word_rule(tm("(word_sub(word(2),word(1)) : \{w32}) == word(1)")),
    @words.word_rule(tm("(word_sub(word(1),word(1)) : \{w32}) == word(0)")),
  ]
}

///|
/// The first iteration cannot fall through, and the second cannot branch.
fn refill_vcs(generic_labels~ : Bool = false) -> Array[@tactics.Tactic] raise {
  let impossible = (fact : String) => {
    seq([
      @tactics.undisch_tac(tm(fact)),
      @tactics.conv_tac(@words.word_reduce_conv),
      @simp.rewrite_tac(ths([])),
    ])
  }
  let empty = @tactics.prove(
    tm("∃ vs : List[Value], (NIL : List[Value]) == vs"),
    seq([
      @tactics.exists_tac(tm("(NIL : List[Value])")),
      @simp.rewrite_tac(ths([])),
    ]),
  )
  let branch = @tactics.accept_tac(
    @kernel.eq_mp(@logic.norm_conv()(@kernel.concl(empty)), empty),
  )
  let exit_early = impossible("(word_sub(word(2),word(1)) : \{w32}) == word(0)")
  let repeat_again = impossible(
    "!((word_sub(word(1),word(1)) : \{w32}) == word(0))",
  )
  if generic_labels {
    [@int.arith_tac, branch, exit_early, @int.arith_tac, repeat_again]
  } else {
    [branch, exit_early, repeat_again]
  }
}

///|
fn prove_refill(
  code : @kernel.Term,
  rws : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  // Extract the fragment from the member, including the loop itself.
  let loops = @basics.dest_list(code)
    .to_array()
    .filter(t => @logic.head_name(t) == "Loop")
  assert_eq(loops.length(), 2)
  assert_true(@basics.aconv(loops[0], loops[1]))
  let fragment = program(
    "zlib_refill_code",
    "[" + @term_syntax.print_term(loops[0]) + "]",
  )
  let env = "∀ G : \{@logic.specs_ty}, \{module_vars}∀ rp : \{sassn}, ∀ ls : List[\{sassn}], "
  let regs = ["v0", "v1", "v2", "v3", "v4", "v5"]
  let vars = regs.map(v => "∀ \{v} : Value, ").join("") +
    "∀ x : \{w32}, ∀ R : \{rty}, "
  let pre = "st(NIL,\{refill_locals(regs, "x", 0)},R)"
  let post = "st(NIL,\{refill_locals(regs, "x", 2)},R)"
  let inv = refill_inv(
    regs.map(v => "(\{v} : Value)"),
    as_word("x"),
    "(R : \{rty})",
  )
  sym_prove(
    "zlib_refill_chunk",
    "\{env}\{vars}sl_triple_g(G,fs,tabs,inst,rp,\{pre},\{fragment},\{post},ls)",
    [inv],
    refill_vcs(generic_labels=true),
    rws~,
    kind="lemma",
  )
}

///|
/// The frozen variant is the number of back edges left. A rank-one
/// iteration has the input word in scratch. Rank zero has the high half.
fn refill_bound(
  code : @kernel.Term,
  rules : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let regs = ["v0", "v1", "v2", "v3", "v4", "v5"]
  let vars = regs.map(v => "∀ \{v} : Value, ").join("") +
    "∀ x : \{w32}, ∀ R : \{rty}, "
  let env = "∀ G : \{@logic.specs_ty}, \{module_vars}"
  let prefix = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == NIL && "
  let before = refill_locals(regs, "x", 0)
  let half = refill_locals(regs, "x", 1)
  let pre = prefix +
    "((lc == \{before} && r == 1) || (lc == \{half} && r == 0)) && R(gs,ms,h)"
  let back = prefix + "lc == \{half} && r == 1 && R(gs,ms,h)"
  let q = "st(NIL,\{refill_locals(regs,"x",2)},R)"
  let loop_op = @basics.dest_list(code)
    .to_array()
    .filter(t => @logic.head_name(t) == "Loop")[0]
  let bs = @term_syntax.print_term(@kernel.rand(loop_op))
  let safe = sym_prove(
    "zlib_refill_rank",
    "\{env}\{vars}∀ r : Num, sl_triple_g(G,fs,tabs,inst,\{@logic.sa_false},\{pre},\{bs},\{q},[\{back}])",
    [],
    refill_vcs(),
    rws=rules,
    kind="lemma",
  )
  let all = @basics.strip_forall(@kernel.concl(safe)).0.to_array()
  let ok = tm(
    "∀ n : Num, specs_ok(n,(G : \{@logic.specs_ty}),(fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst))",
  )
  let specs = @kernel.assume_rule(ok)
  let safe = @bool.spec_all(safe)
  let initial = tm(
    "st(NIL,\{refill_locals(regs.map(v => "(\{v} : Value)"),as_word("x"),0)},(R : \{rty}))",
  )
  let enter = (i : String) => {
    seq([
      @simp.rewrite_tac(ths([thm("st")])),
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.exists_tac(tm(i)),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([])),
    ])
  }
  let bound = @logic.loop_term(
    specs,
    @logic.total_g(safe, @logic.term_of_bound(specs, safe)),
    tm("(r : Num)"),
    tm("1"),
    initial,
    enter("0"),
    enter("1"),
  )
  let result = @bool.genl(
    @list.List(all[:all.length() - 1].to_owned()),
    @bool.disch(ok, bound),
  )
  @logic.record("zlib_refill_term", result)
  result
}

///|
fn build_zlib() -> Unit raise {
  section("Release Wasm and the two-step refill")
  let bodies = [
    zlib_func_0_wat, zlib_func_1_wat, zlib_func_2_wat, zlib_func_3_wat, zlib_func_4_wat,
  ].map(@wasm.code_of_wat)
  let funcs = functions()
  for i, body in bodies {
    ignore(program(funcs[i].code(), @term_syntax.print_term(body)))
  }
  let rules = refill_rules()
  let chunk = prove_refill(bodies[2], rules)
  let refill = refill_bound(bodies[2], rules)
  section("Gate A contracts and function bodies")
  define_model()
  let specs = define_specs(funcs)
  let length_body = sym_prove(
    "zlib_length_body",
    funcs[0].body(),
    [],
    [],
    kind="lemma",
  )
  let finish_body = prove_finish(funcs[1])
  let member_body = prove_member(funcs[2], chunk, rules)
  let export_body = prove_export(funcs[3], specs)
  let dispatch_body = prove_dispatch(funcs[4], specs)
  let safety = [
    length_body, finish_body, member_body, export_body, dispatch_body,
  ]
  let module_th = prove_module(funcs, safety)
  let call_th = prove_call(funcs, module_th, specs[zlib_export_index])
  section("Gate B · reduction bounds for the release closure")
  module_bounds(funcs, bodies, safety, specs, module_th, chunk, refill)
  section("Whole-memory adequacy of the exported call")
  let layout = prove_layout()
  let framed = prove_frame()
  prove_closed(funcs, call_th, layout, framed)
}

///|
test "zlib proofs are closed, axiom-clean, and preserve the core listing" {
  @logic.load()
  let core = @logic.listing_json()
  let ext = zlib_extension()
  @testkit.check_axioms()
  assert_eq(@logic.listing_json(), core)
  for name in ext.names() {
    assert_true(@kernel.hyp(thm(name)).is_empty(), msg=name)
  }
}

///|
/// The last four words are the old dst and work contents. They are
/// arbitrary, including on success (no zero-filled workspace assumption).
let old_words : Array[String] = ["u", "v", "m0", "m1"]

///|
let written : Array[String] = ["x", "y", twelve, "tag"]

///|
let inputs : Array[String] = ["x", "y", "tag"]

///|
let abi_vars : Array[String] = reg_vars + inputs + old_words

///|
let ready : String = "zlib_ready((ni : \{w32}), (nd : \{w32}), (nw : \{w32}))"

///|
let member_result : String = "zlib_member_result((ni : \{w32}), (nd : \{w32}), (nw : \{w32}))"

///|
let tag_result : String = "zlib_tag((x : \{w32}), (y : \{w32}), (tag : \{w32}))"

///|
let result : String = "zlib_result(ni, nd, nw, x, y, tag)"

///|
let guards : Array[String] = [
  "word_ult((nw : \{w32}),word(16))",
  "word_ult((ni : \{w32}),word(12))",
  "word_ult((nd : \{w32}),word(8))",
]

///|
fn stars(parts : Array[String], frame : String) -> String {
  parts.rev_fold(init=frame, (q, p) => "star(\{p},\{q})")
}

///|
fn cell(p : String, off : Int32, x : String) -> String {
  let addr = "val(\{as_word(p)})" + (if off == 0 { "" } else { " + \{off}" })
  "pts(\{addr},serialise_i32(\{as_word(x)}))"
}

///|
fn header(p : String, n : String) -> String {
  cell("word_sub(\{as_word(p)},word(4))", 0, n)
}

///|
fn headers() -> Array[String] {
  [header("src", "ni"), header("dst", "nd"), header("work", "nw")]
}

///|
fn cells(words : Array[String]) -> Array[String] {
  [
    cell("src", 0, "x"),
    cell("src", 4, "y"),
    cell("src", 8, "tag"),
    cell("dst", 0, words[0]),
    cell("dst", 4, words[1]),
    cell("work", 0, words[2]),
    cell("work", 4, words[3]),
  ]
}

///|
let frame : String = "(fp : \{rty})(gs,ms)"

///|
fn payload(words : Array[String], fr : String) -> String {
  let args = (reg_vars + inputs + words).map(as_word)
  "zlib_payload(\{args.join(",")},\{fr})"
}

///|
fn memory(words : Array[String], fr : String) -> String {
  stars(headers(), payload(words, fr))
}

///|
fn region(mem : String) -> String {
  "(gs : List[Value]) => (ms : Num) => \{mem}"
}

///|
fn quantified(xs : Array[String]) -> String {
  xs.map(x => "∀ \{x} : \{w32}, ").join("")
}

///|
fn define_model() -> Unit raise {
  def("zlib_ready", "\{ready} == (\{guards.map(g => "!" + g).join(" && ")})")
  def(
    "zlib_member_result",
    "\{member_result} == (if \{guards[0]} { word(4294967292) } else if \{guards[1]} { \{invalid} } else if \{guards[2]} { word(4294967294) } else { \{eight} } : \{w32})",
  )
  def(
    "zlib_tag",
    "\{tag_result} == (if word_xor(x,y) == tag { word(8) } else { \{invalid} } : \{w32})",
  )
  def(
    "zlib_result",
    "\{result} == (if \{ready} { \{tag_result} } else { \{member_result} })",
  )
  def(
    "zlib_payload",
    "\{payload(old_words,"(fr : "+hprop+")")} == (if \{ready} { \{stars(cells(old_words),"fr")} } else { fr })",
    doc="When a length check fails the entire payload is framed. Otherwise only three input words, two output words and two workspace words are needed.",
  )
  let lengths = quantified(["ni", "nd", "nw"])
  let cases = guards.map(g => @class.bool_cases_tac(tm(g)))
  let _ = lemma(
    "zlib_member_negative",
    "\{lengths}word_ilt(\{member_result},word(0)) == !\{ready}",
    seq(
      [
        @tactics.repeat_tac(@tactics.gen_tac),
        @simp.rewrite_tac(ths([thm("zlib_ready"), thm("zlib_member_result")])),
      ] +
      cases +
      [
        @simp.rewrite_tac(ths([])),
        @tactics.conv_tac(@words.word_reduce_conv),
        @simp.rewrite_tac(ths([])),
      ],
    ),
  )
  let _ = lemma(
    "zlib_member_length",
    "\{lengths}\{ready} → \{member_result} == word(8)",
    seq([
      @simp.rewrite_tac(ths([thm("zlib_ready"), thm("zlib_member_result")])),
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
}

///|
priv struct FunctionSpec {
  name : String
  vars : Array[String]
  params : Array[String]
  locals : Int32
  pre : String
  post : String
}

///|
fn function_spec(
  name : String,
  vars : Array[String],
  params : Array[String],
  locals : Int32,
  before : String,
  ret : String,
  after : String,
) -> FunctionSpec {
  let assertion = (args : Array[String], mem : String) => {
    "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == \{values(args)} && \{mem}(h)"
  }
  {
    name,
    vars,
    params,
    locals,
    pre: assertion(params, before),
    post: assertion([ret], after),
  }
}

///|
fn FunctionSpec::binders(self : FunctionSpec) -> Array[String] {
  self.vars.map(v => "\{v} : \{w32}") + ["fp : \{rty}"]
}

///|
fn FunctionSpec::terms(self : FunctionSpec) -> Array[String] {
  self.binders().map(v => "(\{v})")
}

///|
fn FunctionSpec::code(self : FunctionSpec) -> String {
  "zlib_" + self.name + "_code"
}

///|
fn FunctionSpec::zeros(self : FunctionSpec) -> String {
  values(Array::make(self.locals, zero))
}

///|
fn FunctionSpec::body(self : FunctionSpec) -> String {
  let p = body_pre("(\{self.pre})", "args", self.zeros())
  let q = body_post("(\{self.post})")
  let vars = self.binders().map(v => "∀ \{v}, ").join("")
  "\{module_vars}\{vars}∀ args : List[Value], sl_triple_g(zlib_spec(inst),fs,tabs,inst,\{q},\{p},\{self.code()},\{q},[\{q}])"
}

///|
fn finish_cells() -> Array[String] {
  [cell("dst", 0, "x"), cell("dst", 4, "y"), cell("work", 4, "tag")]
}

///|
fn functions() -> Array[FunctionSpec] {
  let len = stars([header("p", "n")], frame)
  let finish = stars(finish_cells(), frame)
  let before = memory(old_words, frame)
  let after = memory(written, frame)
  let args = ["src", "dst", "work"]
  [
    function_spec("length", ["p", "n"], ["p"], 0, len, "n", len),
    function_spec(
      "finish",
      ["dst", "work"] + inputs,
      ["dst", eight, "work"],
      0,
      finish,
      tag_result,
      finish,
    ),
    function_spec("member", abi_vars, reg_vars, 3, before, member_result, after),
    function_spec("inflate", abi_vars, args, 0, before, result, after),
    function_spec("dispatch", abi_vars, args, 4, before, result, after),
  ]
}

///|
fn define_specs(funcs : Array[FunctionSpec]) -> Array[@kernel.Thm] raise {
  let disj = funcs.mapi((idx, f) => {
    let vars = f.binders().map(v => "∃ \{v}, ").join("")
    "(a == sfunc_ind(inst,\{idx}) && (\{vars}P == (\{f.pre}) && Q == (\{f.post})))"
  })
  def(
    "zlib_spec",
    "zlib_spec((inst : Inst), (a : Num), (P : \{fprop}), (Q : \{fprop})) == (\{disj.join(" || ")})",
  )
  funcs.mapi((idx, f) => {
    let pick = Array::make(idx, @tactics.disj2_tac)
    if idx + 1 < funcs.length() {
      pick.push(@tactics.disj1_tac)
    }
    let vars = f.binders().map(v => "∀ \{v}, ").join("")
    lemma(
      "zlib_\{f.name}_spec",
      "∀ inst : Inst, \{vars}zlib_spec(inst,sfunc_ind(inst,\{idx}),\{f.pre},\{f.post})",
      seq(
        [
          @tactics.repeat_tac(@tactics.gen_tac),
          @simp.rewrite_tac(ths([thm("zlib_spec")])),
        ] +
        pick +
        f.terms().map(v => @tactics.exists_tac(tm(v))) +
        [@simp.rewrite_tac(ths([]))],
      ),
    )
  })
}

///|
fn star_rules() -> Array[@kernel.Thm] {
  [thm("star_assoc"), thm("star_comm"), thm("star_left_comm")]
}

///|
fn prove_finish(f : FunctionSpec) -> @kernel.Thm raise {
  sym_prove(
    "zlib_finish_body",
    f.body(),
    [],
    [],
    rws=star_rules() + [thm("zlib_tag")],
    kind="lemma",
  )
}

///|
/// Each fall-through remembers exactly the checks that have succeeded.
/// Expose the seven payload cells only after the third one.
fn guard_states() -> Array[String] {
  let lc = values(reg_vars + [zero, zero, zero])
  let lambda = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "
  guards.mapi((k, _) => {
    let facts = guards[:k + 1].to_owned().map(g => "!" + g).join(" && ")
    let mem = if k == 2 {
      stars(headers() + cells(old_words), frame)
    } else {
      memory(old_words, frame)
    }
    lambda + "\{facts} && vs == NIL && lc == \{lc} && \{mem}(h)"
  })
}

///|
fn member_rules() -> Array[@kernel.Thm] {
  star_rules() +
  [thm("zlib_payload"), thm("zlib_ready"), thm("zlib_member_result")]
}

///|
fn member_vcs() -> Array[@tactics.Tactic] raise {
  let payload_case = seq([
    @tactics.first_x_assum(th => {
      if @logic.head_name(@kernel.concl(th)) == "star" {
        @tactics.mp_tac(th)
      } else {
        @tactics.no_tac
      }
    }),
    @simp.asm_rewrite_tac(ths([@lists.thm("APPEND")] + star_rules())),
  ])
  let ret = seq([@tactics.exists_tac(tm("(NIL : List[Value])")), payload_case])
  [ret, ret, ret, payload_case]
}

///|
fn prove_member(
  f : FunctionSpec,
  chunk : @kernel.Thm,
  rules : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let rws = member_rules()
  let returns = member_vcs()
  let joins = guard_states()
  let body = sym_prove(
    "zlib_member_body",
    f.body(),
    [],
    returns,
    afters=joins,
    chunks=[chunk],
    rws~,
    kind="lemma",
    doc="The two occurrences are both discharged by zlib_refill_chunk. No loop or join annotations are supplied for either fragment.",
  )
  // Replay precisely the same extracted body without chunks. The second
  // occurrence sees y instead of x and owns the first completed store.
  let regs = reg_vars.map(i32)
  let invs = []
  let afters = joins.copy()
  for k, x in ["x", "y"] {
    let old = if k == 0 { old_words } else { ["x", "v", "m0", "m1"] }
    let heap_part = region(stars(headers() + cells(old), frame))
    invs.push(refill_inv(regs, as_word(x), heap_part))
    afters.push("st(NIL,\{refill_locals(regs,as_word(x),2)},\{heap_part})")
  }
  let _ = sym_prove(
    "zlib_member_by_occurrence",
    f.body(),
    invs,
    returns + refill_vcs() + refill_vcs(),
    afters~,
    rws=rws + rules,
    kind="lemma",
  )
  body
}

///|
fn dispatch_calls(f : FunctionSpec) -> Array[(Int32, Array[String])] {
  let inst = "(inst : Inst)"
  let calls = []
  for k in 0..<3 {
    let rest = headers()
    let _ = rest.remove(k)
    let fp = region(stars(rest, payload(old_words, frame)))
    calls.push(
      (0, [inst, as_word(reg_vars[2 * k]), as_word(reg_vars[2 * k + 1]), fp]),
    )
  }
  calls.push((2, [inst] + f.terms()))
  let rest = headers() + cells(written).filter(c => !finish_cells().contains(c))
  calls.push(
    (
      1,
      [inst] +
      (["dst", "work"] + inputs).map(as_word) +
      [region(stars(rest, frame))],
    ),
  )
  calls
}

///|
fn finish_pre() -> @tactics.Tactic raise {
  seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([thm("wasm_bool_zero"), thm("zlib_member_negative")]),
      ),
    ),
    have(
      "\{member_result} == word(8)",
      seq([
        @tactics.match_mp_tac(thm("zlib_member_length")),
        @simp.asm_rewrite_tac(ths([])),
      ]),
    ),
    @tactics.first_x_assum(th => {
      if @logic.head_name(@kernel.concl(th)) == "star" {
        @tactics.mp_tac(th)
      } else {
        @tactics.no_tac
      }
    }),
    @simp.asm_rewrite_tac(ths([thm("zlib_payload")] + star_rules())),
  ])
}

///|
/// A length call borrows just the selected header, leaving both other
/// headers and all payloads in its frame. Finish borrows three words.
fn prove_dispatch(
  f : FunctionSpec,
  specs : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let calls = dispatch_calls(f)
  let sign = @tactics.rule_assum_tac(
    @simp.rewrite_rule(ths([thm("zlib_member_negative")])),
  )
  let post = seq([
    sign,
    @simp.asm_rewrite_tac(
      ths([thm("zlib_result"), thm("zlib_payload")] + star_rules()),
    ),
  ])
  sym_prove(
    "zlib_dispatch_body",
    f.body(),
    [],
    [post, finish_pre(), post],
    specs~,
    calls~,
    rws=star_rules(),
    kind="lemma",
  )
}

///|
fn prove_export(
  f : FunctionSpec,
  specs : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  sym_prove(
    "zlib_inflate_body",
    f.body(),
    [],
    [],
    specs~,
    calls=[(4, ["(inst : Inst)"] + f.terms())],
    kind="lemma",
  )
}

///|
fn types(n : Int32) -> String {
  hol_list(Array::make(n, "T_num(T_i32)"))
}

///|
fn FunctionSpec::native(
  self : FunctionSpec,
  inst : String,
  code : String,
) -> String {
  "Func_native(\{inst},Tf(\{types(self.params.length())},\{types(1)}),\{types(self.locals)},\{code})"
}

///|
fn natives(funcs : Array[FunctionSpec]) -> String {
  funcs
  .mapi((k, f) => "EL(sfunc_ind(inst,\{k}),fs) == \{f.native("inst",f.code())}")
  .join(" && ")
}

///|
fn specialize(th : @kernel.Thm, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), th)
}

///|
fn zeros_tac() -> @tactics.Tactic raise {
  let zeros = ths([
    @wasm.thm("n_zeros"),
    @lists.thm("MAP"),
    @wasm.thm("bitzero"),
    @wasm.thm("bitzero_num"),
    @wasm.thm("those"),
    @wasm.thm("map_option"),
  ])

  seq([
    @simp.rewrite_tac(zeros),
    @tactics.repeat_tac(
      seq([
        @tactics.conv_tac(
          @equal.changed_conv(
            @equal.top_depth_conv(x => @ind_types.match_conv(x)),
          ),
        ),
        @simp.rewrite_tac(zeros),
      ]),
    ),
  ])
}

///|
fn arity_tac() -> @tactics.Tactic raise {
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(ths([])),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.asm_rewrite_tac(ths([@lists.thm("LENGTH")])),
  ])
}

///|
fn prove_native(f : FunctionSpec, body : @kernel.Thm) -> @tactics.Tactic raise {
  let args = "(args : List[Value])"
  let actual = specialize(
    body,
    ["(fs : List[Cl])", "(tabs : List[(Tab_t,List[V_ref])])", "(inst : Inst)"] +
    f.terms() +
    [args],
  )
  let witness = [
    types(f.params.length()),
    types(1),
    "(\{types(f.locals)} : List[Valtype])",
    f.code(),
    "(\{f.zeros()} : List[Value])",
  ]
  seq(
    [subst_vars()] +
    witness.map(t => @tactics.exists_tac(tm(t))) +
    [
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(@tactics.first_assum(th => @tactics.accept_tac(th))),
          solve(
            seq([@tactics.x_gen_tac(tm(args)), @tactics.accept_tac(actual)]),
          ),
          solve(zeros_tac()),
          solve(arity_tac()),
        ]),
      ),
    ],
  )
}

///|
fn prove_module(
  funcs : Array[FunctionSpec],
  bodies : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  lemma(
    "zlib_module_specs",
    "\{module_vars}\{natives(funcs)} → (∀ n : Num, specs_ok(n,zlib_spec(inst),fs,tabs,inst))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_funs_g")),
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("zlib_spec")])),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.strip_tac),
        @list.List(funcs.mapi((k, f) => prove_native(f, bodies[k]))),
      ),
    ]),
  )
}

///|
fn prove_call(
  funcs : Array[FunctionSpec],
  module_th : @kernel.Thm,
  export_spec : @kernel.Thm,
) -> @kernel.Thm raise {
  let f = funcs[zlib_export_index]
  let p = call_pre("(\{f.pre})", "vs0", "lc0")
  let q = call_post("(\{f.post})", "vs0", "lc0")
  lemma(
    "zlib_inflate_call",
    "\{module_vars}\{quantified(abi_vars)}∀ fp : \{rty}, ∀ vs0 : List[Value], ∀ lc0 : List[Value], \{natives(funcs)} → sl_triple_m(fs,tabs,inst,\{p},[Call(\{zlib_export_index})],\{q},NIL)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
      @tactics.exists_tac(tm("zlib_spec((inst : Inst))")),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.match_mp_tac(module_th),
            @tactics.first_assum(th => @tactics.accept_tac(th)),
          ]),
          seq([
            @tactics.match_mp_tac(thm("sl_call_g")),
            @tactics.match_accept_tac(export_spec),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
/// A cut in the extracted body. Keep the same module, return assertion
/// and labels as its safety proof, including the early error returns.
fn segment(
  name : String,
  body : @kernel.Thm,
  p : @kernel.Term,
  ops : Array[@kernel.Term],
  q : @kernel.Term,
  afters~ : Array[String] = [],
  vcs~ : Array[@tactics.Tactic] = [],
  rws~ : Array[@kernel.Thm] = [],
  condition~ : @kernel.Term? = None,
) -> @kernel.Thm raise {
  let (vars, triple) = @basics.strip_forall(@kernel.concl(body))
  let a = @basics.strip_comb(triple).1.to_array()
  let bs = @lists.mk_list(@list.List(ops), @kernel.type_of(ops[0]))
  let goal = @basics.list_mk_icomb(
    "sl_triple_g",
    @list.List(a[:5].to_owned() + [p, bs, q, a[8]]),
  )
  let goal = match condition {
    Some(t) => @bool.mk_imp(t, goal)
    None => goal
  }
  @bool.spec_all(
    @logic.sym_prove_term(
      "zlib_" + name,
      @bool.list_mk_forall(vars, goal),
      [],
      vcs,
      afters~,
      rws~,
      kind="lemma",
    ),
  )
}

///|
fn member_bound(
  ok : @kernel.Thm,
  body : @kernel.Thm,
  code : @kernel.Term,
  chunk : @kernel.Thm,
  refill : @kernel.Thm,
) -> @kernel.Thm raise {
  let a = @basics.strip_comb(@kernel.concl(@bool.spec_all(body))).1.to_array()
  let ops = @basics.dest_list(code).to_array()
  let regs = reg_vars.map(i32)
  let mut start = 0
  let mut pre = a[5]
  let steps = []
  for i, op in ops {
    if @logic.head_name(op) != "Loop" {
      continue
    }
    let first = start == 0
    let x = if first { "x" } else { "y" }
    let old = if first { old_words } else { ["x", "v", "m0", "m1"] }
    let mem = region(stars(headers() + cells(old), frame))
    let args = (regs + [as_word(x), mem]).map(tm)
    let safe = @simp.pure_rewrite_rule(ths([thm("zlib_refill_code")]))(
      @bool.ispecl(@list.List(a[:5].to_owned() + [a[8]] + args), chunk),
    )
    let bound = @bool.mp(
      @bool.ispecl(@list.List(a[:4].to_owned() + args), refill),
      ok,
    )
    let (entry, _, exit, _) = @logic.triple_l_terms(@kernel.concl(safe))
    let prefix = if first {
      segment(
        "guards",
        body,
        pre,
        ops[start:i].to_owned(),
        entry,
        afters=guard_states(),
        vcs=member_vcs(),
        rws=member_rules(),
      )
    } else {
      segment(
        "between_refills",
        body,
        pre,
        ops[start:i].to_owned(),
        entry,
        rws=star_rules(),
      )
    }
    steps.push((prefix, @logic.term_of_bound(ok, prefix)))
    steps.push((safe, bound))
    start = i + 1
    pre = exit
  }
  let lc = refill_locals(regs, as_word("y"), 2)
  let q = tm(
    "st(\{values([eight])},\{lc},\{region(stars(headers()+cells(written),frame))})",
  )
  let tail = segment(
    "member_stores",
    body,
    pre,
    ops[start:].to_owned(),
    q,
    rws=star_rules(),
  )
  prepend_bounds(ok, steps, @logic.term_of_bound(ok, tail))
}

///|
/// At each cut only normal completion reaches the remainder. For a
/// return the safety proof for the prefix already handles the exit.
fn prepend_bounds(
  ok : @kernel.Thm,
  steps : Array[(@kernel.Thm, @kernel.Thm)],
  tail : @kernel.Thm,
) -> @kernel.Thm raise {
  let mut result = tail
  for i = steps.length() - 1; i >= 0; i = i - 1 {
    result = @logic.term_seq(ok, steps[i].0, steps[i].1, result)
  }
  result
}

///|
/// Prove termination bottom up. The hypothesis discharged at each call
/// is the same five native equations used to establish module safety.
fn module_bounds(
  funcs : Array[FunctionSpec],
  bodies : Array[@kernel.Term],
  safety : Array[@kernel.Thm],
  specs : Array[@kernel.Thm],
  module_th : @kernel.Thm,
  chunk : @kernel.Thm,
  refill : @kernel.Thm,
) -> Unit raise {
  let mod_th = @bool.spec_all(module_th)
  let table = @kernel.assume_rule(@basics.dest_imp(@kernel.concl(mod_th)).0)
  let ok = @bool.mp(mod_th, table)
  let ns = @bool.conjuncts_rule(table).to_array()
  let vs = tm("(vs0 : List[Value])")
  let lc = tm("(lc0 : List[Value])")
  for i in [0, 1, 2, 4, 3] {
    let f = funcs[i]
    let safe = @bool.spec_all(safety[i])
    let term = if i >= 2 {
      let raw = if i == 2 {
        member_bound(ok, safety[i], bodies[i], chunk, refill)
      } else {
        caller_bound(table, ok, safety[i], bodies[i], specs, f)
      }
      @simp.pure_rewrite_rule(ths([@equal.gsym(thm(f.code()))]))(raw)
    } else {
      @logic.term_of_bound(ok, safe)
    }
    let total = @bool.gen(
      tm("(args : List[Value])"),
      @logic.total_g(safe, term),
    )
    let call = @logic.call_term(
      ok,
      @bool.spec_all(specs[i]),
      ns[i],
      total,
      vs,
      lc,
      tm("(\{f.zeros()} : List[Value])"),
      zeros_tac(),
      arity_tac(),
    )
    let vars = @basics.strip_forall(@kernel.concl(safety[i])).0.to_array()
    let closed = @bool.genl(
      @list.List(vars[:vars.length() - 1].to_owned() + [vs, lc]),
      @bool.disch(@kernel.concl(table), call),
    )
    @logic.record("zlib_" + f.name + "_call_term", closed)
  }
}

///|
/// Instantiate the callee at exactly the same frame as in Gate A.
fn bounded_call(
  table : @kernel.Thm,
  body : @kernel.Thm,
  specs : Array[@kernel.Thm],
  call : (Int32, Array[String]),
  locals : Array[String],
) -> (@kernel.Thm, @kernel.Thm) raise {
  let a = @basics.strip_comb(@kernel.concl(@bool.spec_all(body))).1.to_array()
  let (j, args) = call
  let spec = specialize(specs[j], args)
  let pq = @basics.strip_comb(@kernel.concl(spec)).1.to_array()
  let stack = tm("(NIL : List[Value])")
  let lc = tm(values(locals))
  let inst = a[1:4].to_owned() + args[1:].to_owned().map(tm) + [stack, lc]
  let term = @bool.mp(
    @bool.ispecl(
      @list.List(inst),
      thm("zlib_" + functions()[j].name + "_call_term"),
    ),
    table,
  )
  let rule = @bool.ispecl(
    @list.List(
      a[:5].to_owned() + [tm(j.to_string()), pq[2], pq[3], stack, lc, a[8]],
    ),
    thm("sl_call_g"),
  )
  (@bool.mp(rule, spec), term)
}

///|
/// On the negative path the dispatcher simply returns the member error.
/// Only the other path owns the cells required by the finish call.
fn dispatch_if(
  table : @kernel.Thm,
  ok : @kernel.Thm,
  body : @kernel.Thm,
  op : @kernel.Term,
  specs : Array[@kernel.Thm],
  finish : (Int32, Array[String]),
  locals : Array[String],
) -> @kernel.Thm raise {
  let ins = @basics.strip_comb(op).1.to_array()
  let ot = @kernel.rand(ins[0])
  let nil = tm("(NIL : List[Value])")
  let lc = values(locals)
  let mem = region(memory(written, frame))
  let p = tm("st(NIL,\{lc},\{mem})")
  let c = "wasm_bool(word_ilt(\{member_result},word(0)))"
  let cond = tm("\{c} == word(0)")
  let yes = segment(
    "dispatch_error",
    body,
    p,
    @basics.dest_list(ins[1]).to_array(),
    tm("st(\{values([member_result])},\{lc},\{mem})"),
  )
  let yes = @logic.block_term(
    ok,
    @logic.total_g(yes, @logic.term_of_bound(ok, yes)),
    nil,
    ot,
  )
  let (safe, term) = bounded_call(table, body, specs, finish, locals)
  let ops = @basics.dest_list(ins[2]).to_array()
  let pre = @logic.triple_l_terms(@kernel.concl(safe)).0
  let no = @bool.undisch(
    segment(
      "dispatch_finish",
      body,
      p,
      ops[:ops.length() - 1].to_owned(),
      pre,
      condition=Some(cond),
      vcs=[finish_pre()],
      rws=star_rules(),
    ),
  )
  let arm = @logic.total_seq(
    ok,
    @logic.total_g(no, @logic.term_of_bound(ok, no)),
    @logic.total_g(safe, term),
  )
  let no = @logic.block_term(ok, arm, nil, ot)
  let bound = @logic.if_term(
    @bool.disch(@bool.mk_neg(cond), yes),
    @bool.disch(cond, no),
  )
  @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))(bound)
}

///|
/// Both MoonBit-generated functions consist of scalar prefixes and
/// direct calls. The dispatcher ends in a conditional with one more call.
fn caller_bound(
  table : @kernel.Thm,
  ok : @kernel.Thm,
  body : @kernel.Thm,
  code : @kernel.Term,
  specs : Array[@kernel.Thm],
  f : FunctionSpec,
) -> @kernel.Thm raise {
  let dispatch = f.name == "dispatch"
  let calls = if dispatch {
    dispatch_calls(f)
  } else {
    [(4, ["(inst : Inst)"] + f.terms())]
  }
  let locals = ["src", "dst", "work"] + Array::make(f.locals, zero)
  let ops = @basics.dest_list(code).to_array()
  let mut pre = @logic.triple_l_terms(@kernel.concl(@bool.spec_all(body))).0
  let steps = []
  let mut start = 0
  let mut k = 0
  for i, op in ops {
    if @logic.head_name(op) != "Call" {
      continue
    }
    if k > 0 && k < 4 {
      locals[3 + k] = reg_vars[2 * k - 1]
    }
    let (safe, term) = bounded_call(table, body, specs, calls[k], locals)
    let (entry, _, exit, _) = @logic.triple_l_terms(@kernel.concl(safe))
    let prefix = segment(
      f.name + "_args_\{k}",
      body,
      pre,
      ops[start:i].to_owned(),
      entry,
      rws=star_rules(),
    )
    steps.push((prefix, @logic.term_of_bound(ok, prefix)))
    steps.push((safe, term))
    pre = exit
    start = i + 1
    k += 1
  }
  let tail = if dispatch {
    locals[3] = member_result
    let at = ops.length() - 1
    let arm = dispatch_if(table, ok, body, ops[at], specs, calls[k], locals)
    let entry = @basics.strip_comb(@kernel.concl(arm)).1.to_array()[3]
    let sign = segment(
      "dispatch_sign",
      body,
      pre,
      ops[start:at].to_owned(),
      entry,
      rws=star_rules(),
    )
    steps.push((sign, @logic.term_of_bound(ok, sign)))
    arm
  } else {
    steps.pop().unwrap().1
  }
  prepend_bounds(ok, steps, tail)
}

///|
/// Concrete byte presentation for the run theorem. The call theorem above
/// allows any disjoint placement. Here take the buffers in address order,
/// with arbitrary byte lists for the prefix, gaps, and suffix. On an early
/// return these lists include *all* payloads, even zero-length ones.
let byte_list : String = "List[\{w8}]"

///|
let mem_type : String = "(Limit_t,\{byte_list})"

///|
let gaps : Array[String] = ["before", "between1", "between2", "after"]

///|
fn gap_vars() -> String {
  gaps.map(g => "∀ \{g} : \{byte_list}, ").join("")
}

///|
fn gap_terms() -> Array[String] {
  gaps.map(g => "(\{g} : \{byte_list})")
}

///|
fn image_of(words : Array[String]) -> String {
  let args = (["ni", "nd", "nw"] + inputs + words).map(as_word) + gap_terms()
  "zlib_image(\{args.join(",")})"
}

///|
fn image_bytes(copy : Bool) -> String {
  let parts = []
  let fields = [["ni", "x", "y", "tag"], ["nd", "u", "v"], ["nw", "m0", "m1"]]
  for k, group in fields {
    parts.push(gaps[k])
    for j, x in group {
      if copy || j == 0 {
        parts.push("serialise_i32(\{x})")
      }
    }
  }
  parts.rev_fold(init="after", (tail, head) => "APPEND(\{head},\{tail})")
}

///|
fn owned_end(p : String, bytes : Int32) -> String {
  "val(\{as_word(p)}) + (if \{ready} { \{bytes} } else { 0 })"
}

///|
fn gap_frame() -> String {
  let g = gap_terms()
  stars(
    [
      "pts(0,\{g[0]})",
      "pts(\{owned_end("src",12)},\{g[1]})",
      "pts(\{owned_end("dst",8)},\{g[2]})",
    ],
    "pts(\{owned_end("work",8)},\{g[3]})",
  )
}

///|
fn offsets() -> Array[String] {
  let g = gap_terms()
  [
    "LENGTH(\{g[0]})",
    "\{owned_end("src",12)} + LENGTH(\{g[1]})",
    "\{owned_end("dst",8)} + LENGTH(\{g[2]})",
  ]
}

///|
fn geometry() -> String {
  offsets()
  .mapi((k, a) => "\{a} + 4 == val(\{as_word(reg_vars[k*2])})")
  .join(" && ")
}

///|
fn prove_layout() -> @kernel.Thm raise {
  def(
    "zlib_image",
    "\{image_of(old_words)} == (if \{ready} { \{image_bytes(true)} } else { \{image_bytes(false)} })",
    doc="Whole memory in address order. Each length field immediately precedes its payload. On a failed length check all payload bytes belong to the untouched gaps.",
  )
  let hdr = lemma(
    "zlib_header_address",
    "∀ p : \{w32}, ∀ a : Num, a + 4 == val(p) → val(word_sub(p,word(4))) == a",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have("4 <= val((p : \{w32}))", @int.asm_arith_tac),
      @simp.rewrite_tac(
        ths([
          @words.thm("VAL_WORD_SUB_CASES"),
          @words.thm("VAL_WORD"),
          @words.thm("DIMINDEX_32"),
        ]),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_rewrite_tac(ths([])),
      @int.asm_arith_tac,
    ]),
  )
  let mem = memory(old_words, gap_frame())
  let bytes = image_of(old_words)
  let addresses = offsets().mapi((k, a) => {
    let p = as_word(reg_vars[2 * k])
    have(
      "val(word_sub(\{p},word(4))) == \{a}",
      seq([@tactics.match_mp_tac(hdr), @simp.asm_rewrite_tac(ths([]))]),
    )
  })
  let layout = seq([
    @simp.rewrite_tac(ths([thm("zlib_image"), thm("zlib_payload")])),
    @class.bool_cases_tac(tm(ready)),
    @simp.rewrite_tac(ths([@arith.thm("ADD_CLAUSES")])),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.rewrite_tac(
      ths([
        thm("pts_split"),
        @arith.thm("ADD_CLAUSES"),
        thm("serialise_i32_length"),
      ]),
    ),
    @simp.asm_rewrite_tac(
      ths([
        @int.arith_rule(tm("∀ p : Word[32], val(p) + 4 + 4 == val(p) + 8")),
        @int.arith_rule(tm("∀ p : Word[32], val(p) + 8 + 4 == val(p) + 12")),
      ]),
    ),
    @simp.rewrite_tac(ths(star_rules())),
  ])
  let same = lemma(
    "zlib_cells",
    "\{quantified(abi_vars)}\{gap_vars()}\{geometry()} → \{mem} == pts(0,\{bytes})",
    seq(
      [
        @tactics.repeat_tac(@tactics.gen_tac),
        @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      ] +
      addresses +
      [
        @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
        layout,
      ],
    ),
  )
  lemma(
    "zlib_mem_layout",
    "\{quantified(abi_vars)}\{gap_vars()}∀ m : \{mem_type}, \{geometry()} → (\{mem}(heap_of(m)) == (SND(m) == \{bytes}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.asm_simp_tac(ths([same])),
      @simp.rewrite_tac(
        ths([thm("pts"), thm("heap_of_pts_heap"), thm("pts_heap_eq")]),
      ),
    ]),
  )
}

///|
/// Carry pure facts about the store alongside the framed bytes, in both
/// the early failure and fully owned cases.
fn prove_frame() -> @kernel.Thm raise {
  let fr = "(fr : \{hprop})"
  let pure = "(h1 : \{heap}) => (c : Bool) && \{fr}(h1)"
  lemma(
    "zlib_frame",
    "\{quantified(abi_vars)}∀ c : Bool, ∀ fr : \{hprop}, ∀ h : \{heap}, \{memory(old_words,pure)}(h) == (c && \{memory(old_words,fr)}(h))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("zlib_payload")])),
      @class.bool_cases_tac(tm(ready)),
      @simp.rewrite_tac(
        ths([
          @equal.gsym(thm("star_assoc")),
          thm("star_pure_r"),
          @class.thm("ETA_AX"),
        ]),
      ),
    ]),
  )
}

///|
/// Specialize whole-store adequacy to the actual export. Every reachable
/// configuration is either the specified final result or can step again.
/// Combine that progress theorem with the independently derived bound.
fn prove_closed(
  funcs : Array[FunctionSpec],
  call_th : @kernel.Thm,
  layout : @kernel.Thm,
  framed : @kernel.Thm,
) -> Unit raise {
  let m0 = "EL((j : Num), s_mems((s : Wstore)))"
  let fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (gs == gvals((s : Wstore),(f : Wframe)) && ms == mem_length(\{m0})) && \{gap_frame()}(h)"
  let env = ["(fs : List[Cl])", "s_tabs((s : Wstore))", "(inst : Inst)"]
  let beta = @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
  let call_args = env +
    abi_vars.map(as_word) +
    [fp, "(vs0 : List[Value])", "f_locs((f : Wframe))"]
  let call = @equal.conv_rule(beta, specialize(call_th, call_args))
  let a = @basics.strip_comb(@basics.dest_imp(@kernel.concl(call)).1).1.to_array()
  let args = values(["src", "dst", "work"])
  let stack = "APPEND((vs0 : List[Value]),\{args})"
  let adequate = @equal.conv_rule(
    beta,
    @bool.ispecl(
      @list.List(
        env.map(tm) +
        [a[3], a[4], a[5]] +
        [
          "(j : Num)", "(s : Wstore)", "(f : Wframe)", stack, "(s2 : Wstore)", "(f2 : Wframe)",
          "(es2 : List[Einstr])",
        ].map(tm),
      ),
      thm("sl_triple_m_adequate_whole"),
    ),
  )
  let mem_eq = (words : Array[String]) => {
    have(
      "∀ m : \{mem_type}, \{memory(words,gap_frame())}(heap_of(m)) == (SND(m) == \{image_of(words)})",
      seq([
        @tactics.gen_tac,
        @tactics.match_mp_tac(layout),
        @simp.asm_rewrite_tac(ths([])),
      ]),
    )
  }
  let pre = seq([
    @tactics.exists_tac(tm(args)),
    @simp.rewrite_tac(ths([framed, @class.thm("ETA_AX")])),
    @simp.asm_rewrite_tac(ths([])),
  ])
  let done = seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(ths([framed, @class.thm("ETA_AX")])),
    ),
    @logic.split_conjs(),
    @tactics.disj1_tac,
    @tactics.first_x_assum(th => {
      if @logic.head_name(@kernel.concl(th)) == "star" {
        @tactics.mp_tac(th)
      } else {
        @tactics.no_tac
      }
    }),
    @simp.asm_rewrite_tac(ths([])),
  ])
  let step = seq([
    @tactics.disj2_tac,
    @tactics.exists_tac(tm("(s3 : Wstore)")),
    @tactics.exists_tac(tm("(f3 : Wframe)")),
    @tactics.exists_tac(tm("(es3 : List[Einstr])")),
    @tactics.first_assum(th => @tactics.accept_tac(th)),
  ])
  let initial = "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, \{quantified(abi_vars)}\{gap_vars()}∀ vs0 : List[Value], "
  let vars = initial +
    "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], "
  let store = "s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f)"
  let start = "(s,f,APPEND(MAP(v_to_e,\{stack}),[Basic(Call(\{zlib_export_index}))]))"
  let stop = "es2 == MAP(v_to_e,APPEND(vs0,[\{i32(result)}])) && s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst && f_locs(f2) == f_locs(f) && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) && gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(\{m0}) && SND(EL(j,s_mems(s2))) == \{image_of(written)}"
  let more = "∃ s3 : Wstore, ∃ f3 : Wframe, ∃ es3 : List[Einstr], reduce(s2,f2,es2,s3,f3,es3)"
  let assumptions = "\{natives(funcs)} && \{store} && \{geometry()} && SND(\{m0}) == \{image_of(old_words)}"
  let closed = lemma(
    "zlib_inflate_closed",
    "\{vars}\{assumptions} && reduce_trans(\{start},(s2,f2,es2)) → (\{stop}) || (\{more})",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      mem_eq(old_words),
      mem_eq(written),
      @tactics.mp_tac(call),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@simp.asm_rewrite_tac(ths([])), @tactics.disch_tac]),
      ),
      @tactics.mp_tac(adequate),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(@simp.asm_rewrite_tac(ths([@lists.thm("MAP")]))),
                solve(pre),
              ]),
            ),
          ]),
          @tactics.thenl(
            @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
            @list.List([done, step]),
          ),
        ]),
      ),
    ]),
    kind="theorem",
    doc="Every reachable state can step or has the specified result and exact whole memory. The three early failures preserve every byte. A tag mismatch reports invalid after copying the two words and recording consumed length 12 and the tag.",
  )
  // Keep the numerical cost inferred by the composition rules visible
  // in the public theorem, so a client need not choose existential fuel.
  let call_bound = @equal.conv_rule(
    beta,
    specialize(thm("zlib_inflate_call_term"), call_args),
  )
  let term = @basics.strip_comb(@basics.dest_imp(@kernel.concl(call_bound)).1).1.to_array()
  let b = @logic.show(term[5])
  let init = ["(j : Num)", "(s : Wstore)", "(f : Wframe)", stack]
  let whole = @equal.conv_rule(
    beta,
    @bool.ispecl(@list.List(term + init.map(tm)), thm("sl_term_whole")),
  )
  let bound = lemma(
    "zlib_inflate_bound",
    "\{initial}\{assumptions} → bounded(\{b},\{start})",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      mem_eq(old_words),
      @tactics.mp_tac(call_bound),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@simp.asm_rewrite_tac(ths([])), @tactics.disch_tac]),
      ),
      @tactics.match_mp_tac(
        @simp.pure_rewrite_rule(ths([@lists.thm("MAP")]))(whole),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([solve(@simp.asm_rewrite_tac(ths([]))), solve(pre)]),
      ),
    ]),
  )
  let ok = "(s2 : Wstore) => (f2 : Wframe) => (es2 : List[Einstr]) => \{stop}"
  let start_tm = @kernel.rand(
    @basics.dest_imp(@kernel.concl(@bool.spec_all(bound))).1,
  )
  let progress = @equal.conv_rule(
    beta,
    @bool.ispecl(
      @list.List([term[5], start_tm, tm(ok)]),
      thm("bounded_progress"),
    ),
  )
  let ends = "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], "
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let _ = lemma(
    "zlib_inflate_total",
    "\{initial}\{assumptions} → (∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) → k <= \{b}) && (∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{stop})) && (\{ends}\{reached} && irreducible((s2,f2,es2)) → (\{stop}))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      @tactics.match_mp_tac(progress),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.match_mp_tac(@bool.spec_all(bound)),
            @tactics.first_assum(th => @tactics.accept_tac(th)),
          ]),
          seq([
            @tactics.repeat_tac(@tactics.gen_tac),
            @tactics.disch_tac,
            @tactics.match_mp_tac(@bool.spec_all(closed)),
            @logic.split_conjs(),
            @simp.asm_rewrite_tac(ths([])),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
    doc="Every execution of the extracted export takes at most \{b} Wasm reductions. A final state exists, and every irreducible state reachable from the call has the specified result and exact whole memory.",
  )
}

///|
test "release export, length helper, two leaves and dispatcher signatures" {
  assert_eq(zlib_export_name, "zlib_inflate")
  assert_eq(zlib_export_index, 3)
  assert_eq(zlib_func_indices, [0, 1, 2, 3, 4])
  assert_eq(zlib_memory_min, 1)
  assert_true(zlib_memory_max is None)
  assert_eq(zlib_data_0_offset, 10000)
  assert_eq(zlib_data_0_bytes.length(), 24)
  let params = [
    zlib_func_0_params, zlib_func_1_params, zlib_func_2_params, zlib_func_3_params,
    zlib_func_4_params,
  ]
  let results = [
    zlib_func_0_results, zlib_func_1_results, zlib_func_2_results, zlib_func_3_results,
    zlib_func_4_results,
  ]
  let locals = [
    zlib_func_0_locals, zlib_func_1_locals, zlib_func_2_locals, zlib_func_3_locals,
    zlib_func_4_locals,
  ]
  for k, f in functions() {
    assert_eq(params[k], Array::make(f.params.length(), "i32"))
    assert_eq(results[k], ["i32"])
    assert_eq(locals[k], Array::make(f.locals, "i32"))
  }
}

///|
test "the zlib theory listing" (t : @test.Test) {
  t.write(zlib_extension().listing())
  t.snapshot(filename="theory.md")
}

///|
test "the zlib theory as data" (t : @test.Test) {
  t.write(zlib_extension().listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "what each zlib theorem depends on" (t : @test.Test) {
  t.write(zlib_extension().dependencies())
  t.snapshot(filename="dependencies.md")
}

///|
fn le(n : Int32) -> Array[Int32] {
  [n & 255, (n >> 8) & 255, (n >> 16) & 255, (n >> 24) & 255]
}

///|
fn byte_terms(bytes : Array[Int32]) -> String {
  hol_list(bytes.map(n => "(word(\{n}) : \{w8})"))
}

///|
/// Prove the antecedent as a conjunction with precisely its original
/// association. Its reduce_trans conjunct comes from kernel execution.
fn discharge(
  h : @kernel.Term,
  run : @kernel.Thm,
  conv : @equal.Conv,
) -> @kernel.Thm raise {
  if @basics.is_conj(h) {
    let (a, b) = @basics.dest_conj(h)
    return @bool.conj(discharge(a, run, conv), discharge(b, run, conv))
  }
  if @logic.head_name(h) == "reduce_trans" {
    let cfg = @simp.rewrite_conv(
      ths([@lists.thm("APPEND"), @lists.thm("MAP"), @wasm.thm("v_to_e")]),
    )(h)
    return @kernel.eq_mp(@equal.sym(cfg), run)
  }
  let eq = conv(h)
  @bool.eqt_elim(eq) catch {
    _ =>
      raise Failure(
        "undischarged zlib premise: " + @logic.show(@kernel.concl(eq)),
      )
  }
}

///|
test "closed and total theorems apply on concrete success and errors" {
  let _ = zlib_extension()
  let inst = "Inst(NIL,[0,1,2,3,4],NIL,[0],NIL,NIL,NIL)"
  let bodies = [
    zlib_func_0_wat, zlib_func_1_wat, zlib_func_2_wat, zlib_func_3_wat, zlib_func_4_wat,
  ]
  let fs = hol_list(
    functions().mapi((i, f) => {
      f.native(inst, @term_syntax.print_term(@wasm.code_of_wat(bodies[i])))
    }),
  )
  let f = "Wframe([\{i32("word(77)")}],\{inst})"
  let store = (bytes : Array[Int32]) => {
    "Wstore(\{fs},NIL,[(Limit_t(0,NONE),\{byte_terms(bytes)})],NIL,NIL,NIL)"
  }
  let conv = @wasm.compute_conv(
    [
      thm("globs_ok"),
      thm("gvals"),
      thm("zlib_image"),
      thm("zlib_ready"),
      @bool.conjunct1(@arith.thm("LT")),
    ] +
    @logic.program_defs(),
  )
  let word = (n : Int32) => as_word("word(\{n})")
  // Three length headers at offsets 4, 24, 40. Distinct RC canaries
  // immediately precede them. Memory also contains eight reserved bytes.
  let x = 0x04030201
  let y = 0x08070605
  let checksum = 0x0c040404
  let dirty = [0x11223344, 0x55667700, 0x01234567, 0x76543210]
  let out = le(dirty[0]) + le(dirty[1])
  let meta = le(dirty[2]) + le(dirty[3])
  let reserved = le(0x33333333) + le(0x77777777)
  for
    (ni, nd, nw, tag, expected) in [
      (12, 8, 16, checksum, "8"),
      (12, 8, 15, checksum, "4294967292"),
      (11, 8, 16, checksum, "4294967295"),
      (12, 7, 16, checksum, "4294967294"),
      (12, 8, 16, checksum + 1, "4294967295"),
    ] {
    let copy = ni >= 12 && nd >= 8 && nw >= 16
    let src = le(x) + le(y) + le(tag)
    let start = le(11) + le(ni) + src + le(22) + le(nd)
    let middle = le(33) + le(nw)
    let s = store(start + out + middle + meta + reserved)
    let s2 = if copy {
      store(start + le(x) + le(y) + middle + le(12) + le(tag) + reserved)
    } else {
      s
    }
    let es = "[Basic(EConstNum(ConstInt32(word(8)))),Basic(EConstNum(ConstInt32(word(28)))),Basic(EConstNum(ConstInt32(word(44)))),Basic(Call(\{zlib_export_index}))]"
    let run = @wasm.run(tm("(\{s},\{f},\{es})"))
    assert_true(@kernel.hyp(run).is_empty())
    let es2 = "[Basic(EConstNum(ConstInt32(word(\{expected}))))]"
    assert_true(
      @basics.aconv(@kernel.rand(@kernel.concl(run)), tm("(\{s2},\{f},\{es2})")),
      msg="ni=\{ni} nd=\{nd} nw=\{nw} tag=\{tag}",
    )
    let framed = if copy {
      [le(11), le(22), le(33), reserved]
    } else {
      [le(11), src + le(22), out + le(33), meta + reserved]
    }
    let inputs = [fs, inst, s, f, "0"] +
      ([8, ni, 28, nd, 44, nw, x, y, tag] + dirty).map(word) +
      framed.map(byte_terms) +
      ["(NIL : List[Value])"]
    let total = specialize(thm("zlib_inflate_total"), inputs)
    let total_run = @bool.mp(
      total,
      discharge(@basics.dest_imp(@kernel.concl(total)).0, run, conv),
    )
    assert_true(@kernel.hyp(total_run).is_empty())
    let closed = specialize(thm("zlib_inflate_closed"), inputs + [s2, f, es2])
    let h = @basics.dest_imp(@kernel.concl(closed)).0
    let derived = @bool.mp(closed, discharge(h, run, conv))
    assert_true(@kernel.hyp(derived).is_empty())
  }
  @testkit.check_axioms()
}
