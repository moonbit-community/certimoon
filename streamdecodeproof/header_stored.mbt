// For NLEN the reader has reached an exact byte boundary. A correct
// complement starts a copy, or finishes the block if LEN was zero.

///|
fn sd_header_stored_test(path : String) -> String {
  let v = "(view : \{bs})"
  let count = "sd_at(\{v},80)"
  let last = "sd_at(\{v},16) == 1"
  let sum = "\{count}+val(\{word("a")}) == 65535"
  match path {
    "bad" => "!(\{sum})"
    "copy" => "\{sum} && 0 < \{count}"
    "again" => "\{sum} && \{count} == 0 && !(\{last})"
    "done" => "\{sum} && \{count} == 0 && \{last}"
    _ => "true"
  }
}

///|
fn sd_header_stored_data(
  mode : Int32,
  path : String,
  pre : @kernel.Term,
) -> Array[@kernel.Thm] raise {
  let data = sd_header_data(mode, path, pre)
  if path == "wait" {
    return data
  }
  let pos = sd_header_end(mode)
  let w = "val(\{word("w")})"
  let c = sd_token_slice()
  let eq = sd_under(
    tm("\{w} == 0 && \{pos} == 8*LENGTH(\{c})"),
    sd_numbers(data),
    seq([
      @logic.have(
        "val(\{word("u")}) <= LENGTH((chunk : \{bs}))",
        @int.asm_arith_tac,
      ),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("align_byte")]))),
      rw([thm("align_byte"), @lists.thm("LENGTH_APPEND")]),
      @simp.asm_simp_tac(ths([thm("length_take")])),
      @class.asm_cases_tac(
        tm(
          "DIV((p : Num)+3+7,8)+\{if mode == 3 {2} else {4}} < LENGTH((base : \{bs}))+val(\{word("u")})",
        ),
      ),
      @int.asm_arith_tac,
    ]),
  )
  data + sd_fields(eq)
}

///|
fn sd_header_stored_step(mode : Int32, path : String) -> Unit raise {
  let pre = sd_header_branch_pre(mode, path, sd_header_stored_test(path))
  let data = sd_header_stored_data(mode, path, pre)
  let law = @simp.pure_rewrite_rule(ths([thm("sd_cell_val")]))(
    sd_instance("sd_header_stored_" + path, sd_header_env()),
  )
  let result = sd_apply(law, data, solve=g => {
    sd_under(
      g,
      sd_numbers(data),
      seq([
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        @tactics.conv_tac(@words.word_reduce_conv),
        rw([]),
        @tactics.first(@list.List(data.map(t => @tactics.accept_tac(t)))),
      ]),
    )
  })
  let regs = sd_header_pack(mode, path)
  let image = sd_header_image_facts(regs, data, path != "bad" && path != "done")
  let facts = data + image
  let pos = sd_header_end(mode)
  let updated = if ["bad", "again", "done"].contains(path) {
    sd_header_closed_block(path, pos, facts)
  } else {
    let ph = if path == "wait" { mode } else if path == "copy" { 4 } else { 31 }
    let support = sd_header_continue(ph, pos, facts)
    sd_header_finish(pos, path, "saved", facts + support)
  }
  let progress = @bool.gen(
    tm("(next : \{bs})"),
    @bool.disch(@kernel.concl(image[0]), updated),
  )
  let claim = sd_under(
    sd_header_stored_goal(),
    [],
    seq([
      seq(regs.map(t => @tactics.exists_tac(t))),
      @tactics.accept_tac(@bool.conj(result, progress)),
    ]),
  )
  let proof = @bool.gen_all(@bool.disch(pre, claim))
  sd_closed("sd_header_step_\{mode}_\{path}", @kernel.concl(proof), proof)
}

///|
fn sd_header_stored_steps() -> Unit raise {
  for
    (mode, path) in [
      (3, "wait"),
      (31, "wait"),
      (3, "first"),
      (31, "bad"),
      (31, "copy"),
      (31, "again"),
      (31, "done"),
    ] {
    sd_header_stored_step(mode, path) catch {
      e => raise Failure("stored \{mode} \{path} " + e.to_string())
    }
  }
}

///|
fn sd_stored_control() -> Unit raise {
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let p = "(p : Num)"
  let input = "APPEND(\{c},\{z})"
  let start = "align_byte(\{p}+3)"
  let count = "le_bits(\{c},\{start},16)"
  let check = "le_bits(\{c},\{start}+16,16)"
  let tag = "le_bits(\{c},\{p}+1,2) == 0"
  let last = "(last : Bool)"
  let pre = "\{tag} && \{last} == (stream_bit(c,p) == 1) && \{start}+32 <= 8*LENGTH(c)"
  let legal = "\{count}+\{check} == 65535"
  for bad in [true, false] {
    let extra = if bad { "!(\{legal})" } else { "\{legal} && \{count} == 0" }
    let answer = if bad {
      "bad_command"
    } else {
      "(\{last},ZState(\{start}+32,REVERSE((out : \{bs})),Header))"
    }
    sd_all(
      if bad {
        "sd_stored_bad_header"
      } else {
        "sd_stored_empty_header"
      },
      "\{pre} && \{extra} → (∀ z : \{bs}, \{sd_header_cmd(input)} == \{answer})",
      seq([
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        gen,
        @tactics.mp_tac(at("align_byte_bounds", ["\{p}+3"])),
        @tactics.disch_tac,
        sd_fact("dec_prefix_bit", [c, z, p], @int.asm_arith_tac),
        sd_fact("dec_prefix_bits", ["2", c, z, "\{p}+1"], @int.asm_arith_tac),
        sd_fact("dec_prefix_bits", ["16", c, z, start], @int.asm_arith_tac),
        sd_fact(
          "dec_prefix_bits",
          ["16", c, z, "\{start}+16"],
          @int.asm_arith_tac,
        ),
        @logic.have(
          "in_bits(\{input},\{p},3) && in_bits(\{input},\{start},32)",
          seq([
            rw([thm("in_bits"), @lists.thm("LENGTH_APPEND")]),
            @int.asm_arith_tac,
          ]),
        ),
        @logic.split_conjs(),
        arw(
          sd_header_start() +
          [
            thm("block_command"),
            thm("stored_command"),
            thm("stored_bytes"),
            @arith.thm("ADD_CLAUSES"),
            @arith.thm("MULT_CLAUSES"),
          ],
        ),
        @tactics.repeat_tac(@class.cond_cases_tac),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        arw([]),
        @int.asm_arith_tac,
      ]),
    )
  }
}

///|
fn sd_header_stored_goal() -> @kernel.Term raise {
  let regs = sd_header_image_args()
  let env = @list.List(sd_header_env().map(p => (tm(p.1), tm(p.0))))
  let mem = region(sd_hdr_cells(3, sd_header_regs()))
  let eq = @kernel.vsubst(
    env,
    tm("\{sd_hdr_output(3)} == (\{word("rc")},\{mem})"),
  )
  let progress = tm(
    "∀ next : \{bs}, sd_header_image(\{regs.join(",")}) → sd_read_move(\{sd_move_args().join(",")})",
  )
  @bool.list_mk_exists(
    @list.List(regs[2:].to_owned().map(tm)),
    @bool.mk_conj(eq, progress),
  )
}

///|
fn sd_header_closed_block(
  path : String,
  pos : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let bad = path == "bad"
  let done = path == "done"
  let name = if bad { "sd_stored_bad_header" } else { "sd_stored_empty_header" }
  let law = sd_instance(name, [
    ("(win : Num)", "sd_at((view : \{bs}),44)"),
    ("(c : \{bs})", sd_token_slice()),
    (
      "(last : Bool)",
      if bad {
        "sd_at((view : \{bs}),16) == 1"
      } else if done {
        "true"
      } else {
        "false"
      },
    ),
  ])
  let cmd = sd_apply(law, facts, solve=g => {
    sd_under(
      g,
      sd_numbers(facts) + facts.filter(t => @basics.is_neg(@kernel.concl(t))),
      seq([
        rw(facts.filter(t => @basics.is_eq(@kernel.concl(t)))),
        @int.asm_arith_tac,
      ]),
    )
  })
  let given = if bad {
    [cmd]
  } else {
    let at_ = sd_under(
      tm("align_byte((p : Num)+3)+32 == \{pos}"),
      sd_numbers(facts),
      @int.asm_arith_tac,
    )
    [@equal.subs(ths([at_]), cmd)]
  }
  let fresh = if path == "again" {
    let next = "(next : \{bs})"
    let prefix_ = tm(
      "sd_header_prefix(\{next},\{sd_token_slice()},\{pos},\{pos},NIL)",
    )
    let proof = sd_under(
      prefix_,
      sd_numbers(facts),
      seq([
        rw(
          [thm("sd_header_prefix")] +
          facts.filter(t => @logic.eq_of(@kernel.concl(t), "sd_at")),
        ),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw(
          [thm("sd_field_prefix"), thm("le_bits"), @arith.thm("ADD_CLAUSES")] +
          facts.filter(t => @logic.eq_of(@kernel.concl(t), "sd_at")),
        ),
        @int.asm_arith_tac,
      ]),
    )
    [sd_header_command_at(pos, pos, proof)]
  } else {
    []
  }
  sd_header_finish(
    pos,
    path,
    if bad {
      "reject"
    } else if done {
      "done"
    } else {
      "commit"
    },
    facts + given + fresh,
  )
}
