// Bounds for a successful Header command, before specializing any of
// the transmitted counts. The lower bound strengthens as soon as the
// tag and the count fields are known.

///|
fn sd_header_start() -> Array[@kernel.Thm] {
  ["seed_command", "zphase", "cursor", "history", "phase_command"].map(thm)
}

///|
fn sd_bad_cursor() -> Array[@kernel.Thm] {
  [
    thm("bad_command"),
    thm("initial_state"),
    @pair.thm("SND"),
    @pair.thm("FST"),
    thm("cursor"),
  ]
}

///|
fn sd_header_cmd(c : String) -> String {
  "seed_command((seed : \{bs}),(win : Num),\{c},ZState((p : Num),REVERSE((out : \{bs})),Header))"
}

///|
fn sd_dynamic_cursor() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let n = "(n : Num)"
  let dynamic = "dynamic_command((h : \{bs}),(last : Bool),dynamic_header(\{c},\{p},\{n}))"
  let loc = "cursor(SND(\{dynamic}))"
  let a = "\{p}+14+3*\{n}"
  let target = "(257+le_bits(\{c},\{p},5))+(1+le_bits(c,p+5,5))"
  let tree = "cl_lengths(\{c},\{p}+14,\{n})"
  sd_all(
    "sd_dynamic_cursor",
    "\{loc} == 0 || \{a} <= \{loc}",
    seq([
      gen,
      @tactics.mp_tac(
        at("sd_expand_cursor", [target, target, tree, c, a, "(NIL : \{sd_ns})"]),
      ),
      rw(
        ["dynamic_header", "expand_trees", "dynamic_trees", "dynamic_command"].map(
          thm,
        ),
      ),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(sd_bad_cursor())])),
      rw(sd_bad_cursor()),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_block_cursor() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let tag = "(tag : Num)"
  let last = "(last : Bool)"
  let h = "(h : \{bs})"
  let n = "4+le_bits(\{c},\{p}+10,4)"
  let block = "block_command(\{c},\{p},\{h},\{last},\{tag})"
  let loc = "cursor(SND(\{block}))"
  sd_all(
    "sd_block_cursor",
    "\{loc} == 0 || (p <= \{loc} && (tag == 0 → align_byte(p)+32 <= \{loc}) && (tag == 2 → p+14+3*(\{n}) <= \{loc}))",
    seq([
      gen,
      @tactics.mp_tac(sd_instance("sd_dynamic_cursor", [("(n : Num)", n)])),
      @tactics.mp_tac(at("align_byte_bounds", [p])),
      rw([thm("block_command"), thm("stored_command")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      rw(sd_bad_cursor()),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_header_cursor() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let tag = "le_bits(\{c},\{p}+1,2)"
  let loc = "cursor(SND(\{sd_header_cmd(c)}))"
  let h = "REVERSE((out : \{bs}))"
  let last = "stream_bit(\{c},\{p}) == 1"
  let n = "4+le_bits(\{c},\{p}+3+10,4)"
  sd_all(
    "sd_header_cursor",
    "\{loc} == 0 || (p+3 <= \{loc} && (\{tag} == 0 → align_byte(p+3)+32 <= \{loc}) && (\{tag} == 2 → p+3+14+3*(\{n}) <= \{loc}))",
    seq([
      gen,
      @tactics.mp_tac(
        sd_instance("sd_block_cursor", [
          (p, "\{p}+3"),
          ("(tag : Num)", tag),
          ("(h : \{bs})", h),
          ("(last : Bool)", last),
        ]),
      ),
      rw(sd_header_start()),
      @class.cond_cases_tac,
      rw(sd_bad_cursor()),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_counts_bits(s : String, c : String, p : String) -> String {
  "sd_at(\{s},88) == 257+le_bits(\{c},\{p},5) && sd_at(\{s},92) == 1+le_bits(\{c},\{p}+5,5) && sd_at(\{s},96) == 4+le_bits(\{c},\{p}+10,4)"
}

///|
fn sd_counts_prefix() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let z = "(z : \{bs})"
  let _ = lemma(
    "sd_counts_prefix",
    "∀ c : \{bs}, ∀ z : \{bs}, ∀ p : Num, p+14 <= 8*LENGTH(c) → " +
    "le_bits(APPEND(c,z),p,5) == le_bits(c,p,5) && le_bits(APPEND(c,z),p+5,5) == le_bits(c,p+5,5) && le_bits(APPEND(c,z),p+10,4) == le_bits(c,p+10,4)",
    seq([
      gen,
      @tactics.disch_tac,
      sd_fact("dec_prefix_bits", ["5", c, z, p], @int.asm_arith_tac),
      sd_fact("dec_prefix_bits", ["5", c, z, "\{p}+5"], @int.asm_arith_tac),
      sd_fact("dec_prefix_bits", ["4", c, z, "\{p}+10"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
}

///|
fn sd_header_dynamic_command() -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let p = "(p : Num)"
  let input = "APPEND(\{c},\{z})"
  let nl = "sd_at(\{s},88)"
  let nd = "sd_at(\{s},92)"
  let nc = "sd_at(\{s},96)"
  let tree = "cl_lengths(\{c},\{p}+3+14,\{nc})"
  let start = "\{p}+3+14+3*\{nc}"
  let target = "\{nl}+\{nd}"
  let ex = "expand(\{target},\{target},\{tree},\{input},\{start},NIL)"
  let cmd = "dynamic_command(REVERSE((out : \{bs})),sd_at(\{s},16) == 1,dynamic_trees(\{nl},\{ex}))"
  let pre = "sd_at(\{s},16) == stream_bit(\{c},\{p}) && le_bits(c,p+1,2) == 2 && \{sd_counts_bits(s,c,p+"+3")} && \{start} <= 8*LENGTH(c) && \{nl} <= 286 && \{nd} <= 32"
  let given = sd_fields(@kernel.assume_rule(tm(pre)))
  let data = given[5:].to_owned()
  let good = sd_under(
    tm(
      "in_bits(\{input},\{p},3) && in_bits(\{input},\{p}+3,14) && in_bits(\{input},\{p}+3,14+3*\{nc}) && !(286 < \{nl}) && !(32 < \{nd})",
    ),
    data,
    seq([rw([thm("in_bits"), @lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
  )
  let prefix_ = [
    sd_apply(at("dec_prefix_bit", [c, z, p]), data, solve=g => {
      sd_arithmetic(data, g)
    }),
    sd_apply(at("dec_prefix_bits", ["2", c, z, "\{p}+1"]), data, solve=g => {
      sd_arithmetic(data, g)
    }),
    sd_apply(at("sd_counts_prefix", [c, z, "\{p}+3"]), data, solve=g => {
      sd_arithmetic(data, g)
    }),
    sd_apply(at("sd_cl_lengths_prefix", [c, z, "\{p}+3+14", nc]), data, solve=g => {
      sd_arithmetic(data, g)
    }),
  ]
  let rules = sd_header_start() +
    ["block_command", "dynamic_header", "expand_trees"].map(thm) +
    [good, given[1]] +
    prefix_ +
    [given[0], given[2], given[3], given[4]].map(@equal.sym)
  let goal = tm(
    "\{sd_header_cmd(input)} == (if valid_code_tree(\{tree}) { \{cmd} } else { bad_command })",
  )
  let proof = sd_under(
    goal,
    [],
    seq([
      @class.asm_cases_tac(tm("valid_code_tree(\{tree})")),
      arw(rules),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([thm("dynamic_command"), @pair.thm("FST")]),
    ]),
  )
  let result = @bool.gen_all(@bool.disch(tm(pre), proof))
  sd_closed("sd_header_dynamic_command", @kernel.concl(result), result)
}
