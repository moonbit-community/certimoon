///|
let sd_zero = "REPLICATE(256,(word(0) : Word[8]))"

///|
let sd_head : String = "list_update(list_update(" +
  sd_zero +
  ",12,word(1)),45,word(128))"

///|
let sd_args : Array[String] = ["p", "format"]

///|
let sd_len = "pts(val(word_sub((p : Word[32]),word(4))),serialise_i32((len : Word[32])))"

///|
let sd_check = "(!(val(len) < 40960) → LENGTH(header) == 256 && val(p)+256 <= 4294967296)"

///|
fn init_mem(xs : String) -> String {
  region(["pts(val((p : Word[32])),\{xs})", sd_len])
}

///|
fn init_body() -> Unit raise {
  let header = "(header : \{bs})"
  let p = "(p : Word[32])"
  let f = "(format : Word[32])"
  let len = "(len : Word[32])"
  def("sd_initial", "sd_initial == \{sd_head}")
  def(
    "sd_init",
    "sd_init(\{len},\{f},\{header}) == (if val(len) < 40960 {((word(4294967288) : Word[32]),header)} " +
    "else if !(format == word(0)) {(word(4294967295),header)} else {(word(0),sd_initial)})",
  )
  let arg = "sd_init(\{len},\{f},\{header})"
  let pre = init_mem(header)
  let post = init_mem("SND(\{arg})")
  let vars = "∀ p : Word[32], ∀ format : Word[32], ∀ len : Word[32], ∀ header : \{bs}, ∀ fp : \{rty}, "
  let cell = at("st_store_byte_offset", [
    "(v : List[Value])",
    "(lc : List[Value])",
    p,
    "(xs : \{bs})",
    "(fp : \{rty})",
    "(word(0) : Word[32])",
  ])
  @logic.record(
    "sd_header_byte",
    @bool.gen_all(
      @simp.rewrite_rule(
        ths([
          @words.thm("WORD_ADD_0"),
          @words.thm("VAL_WORD_0"),
          @arith.thm("ADD_CLAUSES"),
        ]),
      )(cell),
    ),
  )
  let bulk = @equal.beta_rule(
    at("st_memory_fill_nonempty", [
      p,
      "(x : Word[32])",
      "(k : Word[32])",
      "(v : List[Value])",
      "(lc : List[Value])",
      header,
      region([sd_len]),
    ]),
  )
  let rotate = @equal.once_depth_conv(@logic.focus_region(1))
  let positioned = @equal.conv_rule(
    @equal.rand_conv(
      @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(rotate))),
    ),
    bulk,
  )
  @logic.record("sd_fill_header", @bool.gen_all(positioned))
  let hyp = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "
  let a = "(" +
    hyp +
    "args == \{values(sd_args)} && \{sd_check} && (\{pre})(gs,ms,h))"
  let b = "(" +
    hyp +
    "args == \{values(["FST("+arg+")"])} && (\{post})(gs,ms,h))"
  let end = @logic.body_post(b)
  let start = @logic.body_pre(a, "args", "NIL")
  let goal = "∀ G : \{@logic.specs_ty}, " +
    mod_vars +
    vars +
    "∀ args : List[Value], " +
    "sl_triple_g(G,fs,tabs,inst,\{end},\{start},sd_init_body_code,\{end},[\{end}])"
  let check = seq([
    @tactics.rule_assum_tac(t => {
      @equal.conv_rule(
        @words.word_reduce_conv,
        @simp.rewrite_rule(ths([@words.thm("WORD_ULT"), thm("star_left_comm")]))(
          t,
        ),
      )
    }),
    @tactics.conv_tac(@words.word_reduce_conv),
    arw([
      thm("star_left_comm"),
      thm("sd_init"),
      thm("sd_initial"),
      thm("length_list_update"),
      @lists.thm("LENGTH_REPLICATE"),
      @pair.thm("FST"),
      @pair.thm("SND"),
    ]),
    @tactics.try_tac(@int.asm_arith_tac),
  ])
  ignore(
    @logic.sym_prove(
      "sd_init_native",
      goal,
      [],
      Array::make(6, check),
      rules=@logic.step_rules + ["sd_header_byte", "sd_fill_header"],
      kind="theorem",
    ),
  )
}
