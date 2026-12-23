///|
let dict_bytes : String = "(data : \{bs})"

///|
let dict_n : String = "LENGTH(\{dict_bytes})"

///|
let omit : String = "(\{dict_n}-32768)"

///|
let retained : String = "drop(\{omit},\{dict_bytes})"

///|
let retained_len : String = "LENGTH(\{retained})"

///|
let window_off : String = "word_sub(\{word("word(33024)")},word(\{retained_len}))"

///|
let input_off : String = "word_sub(\{word("word("+dict_n+")")},word(\{retained_len}))"

///|
let dict_head : String = length_cell("dict", "word(\{dict_n})")

///|
let dict_region : String = "pts(val(\{word("dict")}),\{dict_bytes})"

///|
let dst_hist : String = "val(word_add(\{word("p")},\{window_off}))"

///|
let src_hist : String = "val(word_add(\{word("dict")},\{input_off}))"

///|
let ignored_dict : String = "pts(val(\{word("dict")}),take(\{omit},\{dict_bytes}))"

///|
let before_dict : String = "pts(\{dst_hist},(priorhist : \{bs}))"

///|
let after_dict : String = "pts(\{dst_hist},\{retained})"

///|
fn dictionary_rules() -> Unit raise {
  let n = dict_n
  let k = retained_len
  let atmost = @tactics.try_tac(@int.asm_arith_tac)
  let small = thm("enc_std_small")
  let in_range = "∀ data : \{bs}, \{n} < 2147483648 → "
  let _ = lemma(
    "se_dict_clamp",
    in_range +
    "(word_igt(\{word("word("+n+")")},word(32768)) == (32768 < \{n}))",
    seq([
      strip,
      rw([@words.thm("WORD_IGT")]),
      @simp.asm_simp_tac(ths([small, arith("32768 < 2147483648")])),
      @int.asm_arith_tac,
    ]),
  )
  let bound = lemma(
    "se_retained_bound",
    "∀ data : \{bs}, \{k} <= 32768 && \{k} <= \{n} && \{omit} <= \{n} && \{n}-\{k} == \{omit}",
    seq([rw([thm("length_drop")]), @int.arith_tac]),
  )
  let facts = seq([
    @tactics.assume_tac(@bool.ispec(tm(dict_bytes), bound)),
    @logic.split_conjs(),
  ])
  let dest = (ptr : String, i : String) => {
    seq([
      @tactics.mp_tac(at("enc_dest", [word(ptr), i])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
      ),
    ])
  }
  let addr = "val(\{word("dict")})"
  let p = "val(\{word("p")})"
  let ok = "\{addr}+\{n} <= 4294967296"
  let _ = lemma(
    "se_dict_address",
    "∀ dict : Word[32], ∀ data : \{bs}, \{ok} → \{src_hist} == \{addr}+\{omit}",
    seq([
      strip,
      facts,
      @tactics.mp_tac(@bool.ispec(tm(word("dict")), @words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.disch_tac,
      dest("dict", omit),
      @simp.asm_simp_tac(ths([thm("enc_sub")])),
    ]),
  )
  let _ = lemma(
    "se_dict_split",
    "∀ dict : Word[32], ∀ data : \{bs}, \{ok} → " +
    "\{dict_region} == star(pts(\{src_hist},\{retained}),\{ignored_dict})",
    seq([
      strip,
      facts,
      @simp.asm_simp_tac(ths([thm("se_dict_address")])),
      @tactics.mp_tac(at("bulk_join", [dict_bytes, omit])),
      @tactics.disch_then(t => {
        @tactics.conv_tac(
          @equal.land_conv(@equal.rand_conv(_ => @equal.sym(t))),
        )
      }),
      @simp.asm_simp_tac(
        ths([thm("pts_split"), thm("length_take"), thm("star_comm")]),
      ),
    ]),
  )
  let _ = lemma(
    "se_copy_bounds",
    "∀ p : Word[32], ∀ dict : Word[32], ∀ data : \{bs}, ∀ ms : Num, " +
    "\{p}+98656 <= 4294967296 && \{ok} && \{p}+98656 <= ms && \{addr}+\{n} <= ms → " +
    "val(\{word("word("+k+")")}) == \{k} && \{dst_hist}+\{k} == \{p}+33024 && " +
    "\{src_hist}+\{k} == \{addr}+\{n} && \{dst_hist}+\{k} <= 4294967296 && \{src_hist}+\{k} <= 4294967296 && " +
    "\{dst_hist}+\{k} <= ms && \{src_hist}+\{k} <= ms",
    seq([
      strip,
      facts,
      dest("p", "33024-" + k),
      have("\{k} <= 33024", @int.asm_arith_tac),
      have("\{k} < 4294967296", @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths([thm("enc_sub"), thm("se_dict_address"), thm("zval")]),
      ),
      atmost,
    ]),
  )
}

///|
fn Framing::seeded(s : Framing) -> Array[String] {
  let mem = s.ready()
  if s.dict {
    mem[14] = put_cell(56, "word(\{retained_len})")
    mem[mem.length() - 1] = after_dict
  }
  mem
}

///|
fn apply_fact(name : String, terms : Array[String]) -> @tactics.Tactic raise {
  seq([
    @tactics.mp_tac(at(name, terms)),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        arw([]),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      ]),
    ),
  ])
}

///|
fn seed_history(
  ctx : Calls,
  s : Framing,
  body : @kernel.Term,
  lc : Array[String],
  op : @kernel.Term,
) -> Piece raise {
  let cells = s.ready()
  let state = live_state(s, cells, lc)
  if !s.dict {
    let post = tm(se_point(lc, [], s.requires(), region(cells)))
    return scalar_piece(s.tag() + "_no_copy", body, state, [], post, rws=[
      thm("st"),
    ]).only(op, z, false)
  }
  let code = @basics.dest_list(parts(op)[1]).to_array()
  let label = s.tag() + "_history"
  let n = "word(\{dict_n})"
  let k = "word(\{retained_len})"
  let prefix_ = ["p", "word(33024)"]
  let lenframe = cells.copy()
  ignore(lenframe.remove(lenframe.length() - 3))
  let len = ctx
    .call(
      body,
      "length",
      [word("dict"), word(n), "true", init_live(s, lenframe)],
      lc,
      prefix=prefix_,
    )
    .frame_norm()
  let load = scalar_piece(
    label + "_length",
    body,
    state,
    code[:3].to_owned(),
    len.entry(),
    rws=[thm("st")],
  )
  lc[7] = n
  let clamp = tm(se_point(lc, prefix_ + [k], s.requires(), region(cells)))
  let size = seq([
    apply_fact("se_dict_clamp", [dict_bytes]),
    @tactics.pop_assum(t => {
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([t])))
    }),
    rw([thm("length_drop")]),
    @tactics.ap_term_tac,
    @int.asm_arith_tac,
  ])
  let clamp_code = scalar_piece(
    label + "_clamp",
    body,
    len.exit_(),
    code[4:8].to_owned(),
    clamp,
    vcs=[size, size],
  )
  lc[5] = k
  let fr = init_live(s, cells[:cells.length() - 2].to_owned() + [ignored_dict])
  let cp = ctx
    .call(
      body,
      "copy",
      [
        word("p"),
        window_off,
        word("dict"),
        input_off,
        word(k),
        "(priorhist : " + bs + ")",
        retained,
        fr,
      ],
      lc,
    )
    .frame_norm()
  let bounds = apply_fact("se_copy_bounds", [
    word("p"),
    word("dict"),
    dict_bytes,
    "(ms : Num)",
  ])
  let joined = seq([
    apply_fact("se_dict_split", [word("dict"), dict_bytes]),
    @tactics.pop_assum(t => {
      seq([
        @tactics.first_x_assum(h => {
          if @logic.head_name(@kernel.concl(h)) != "star" {
            return @tactics.no_tac
          }
          @tactics.mp_tac(h)
        }),
        arw([t] + se_stars()),
      ])
    }),
  ])
  let args = scalar_piece(
    label + "_slice",
    body,
    clamp,
    code[8:15].to_owned(),
    cp.entry(),
    vcs=[
      seq([
        bounds,
        arw([]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(@list.List([@logic.solve(joined), @int.asm_arith_tac])),
      ]),
    ],
  )
  cells[cells.length() - 1] = after_dict
  let state2 = live_state(s, cells, lc)
  let done = scalar_piece(
    label + "_copied",
    body,
    cp.exit_(),
    [],
    state2,
    vcs=[joined],
    rws=[thm("st")],
  )
  let count = write_cells(
    ctx,
    s,
    body,
    lc,
    code[16:].to_owned(),
    [(14, 56, z, k)],
    cells,
    label,
  )
  load
  .then_(len)
  .then_(clamp_code)
  .then_(args)
  .then_(cp)
  .then_(done)
  .then_(count)
  .only(op, "present", true)
}

///|
let dic_id : String = "word(adler32(\{dict_bytes}))"

///|
let old_id = "serialise_i32((oldid : Word[32]))"

///|
fn id_rule() -> Unit raise {
  let mut out = old_id
  for i, n in [24, 16, 8, 0] {
    let v = if n == 0 { "word(id)" } else { "word_jushr(word(id),word(\{n}))" }
    out = "list_update(\{out},\{i},word_zx((\{v} : Word[32])))"
  }
  let _ = lemma(
    "se_dict_four",
    "∀ oldid : Word[32], ∀ id : Num, id < 4294967296 → \{out} == store_be32(id)",
    seq([
      strip,
      rw([thm("enc_serial"), thm("list_update_cons")]),
      @tactics.repeat_tac(
        seq([
          @tactics.conv_tac(@equal.changed_conv(@calc_num.num_reduce_conv)),
          rw([thm("list_update_cons")]),
        ]),
      ),
      @simp.asm_simp_tac(
        ths([
          thm("store_be32"),
          @words.thm("word_zx"),
          thm("enc_shift_8"),
          thm("enc_shift_16"),
          thm("enc_shift_24"),
          thm("zval"),
        ]),
      ),
    ]),
  )
}

///|
fn stage_dictionary(
  ctx : Calls,
  s : Framing,
  body : @kernel.Term,
  lc : Array[String],
  op : @kernel.Term,
  cells : Array[String],
) -> Piece raise {
  let code = @basics.dest_list(parts(op)[1]).to_array()
  let state = live_state(s, cells, lc)
  let lenframe = cells.copy()
  ignore(lenframe.remove(lenframe.length() - 3))
  let stack = ["p", "word(8)", "word(1)", "dict", z]
  let len = ctx
    .call(
      body,
      "length",
      [
        word("dict"),
        word("word(" + dict_n + ")"),
        "true",
        init_live(s, lenframe),
      ],
      lc,
      prefix=stack,
    )
    .frame_norm()
  let first = scalar_piece(
    "dictid_length",
    body,
    state,
    code[:6].to_owned(),
    len.entry(),
    rws=[thm("st")],
  )
  let rest = cells.copy()
  ignore(rest.remove(rest.length() - 2))
  let sum = ctx
    .call(
      body,
      "update",
      [
        word("word(1)"),
        word("dict"),
        word(z),
        word("dict"),
        dict_bytes,
        "2147483648",
        "true",
        init_live(s, rest),
      ],
      lc,
      prefix=["p", "word(8)"],
    )
    .frame_norm()
  let args = scalar_piece(
    "dictid_slice",
    body,
    len.exit_(),
    [],
    sum.entry(),
    rws=[@words.thm("WORD_ADD_0")],
    vcs=[@int.asm_arith_tac],
  )
  lc[8] = dic_id
  let other = cells.copy()
  ignore(other.remove(2))
  let write = ctx
    .call(
      body,
      "write",
      [word("p"), word("word(8)"), word(dic_id), word(z), init_live(s, other)],
      lc,
    )
    .frame_norm()
  let tee = scalar_piece(
    "dictid_tee",
    body,
    sum.exit_(),
    [code[8]],
    write.entry(),
    rws=[thm("enc_seed"), thm("adler32_seed_one")],
  )
  cells[2] = put_cell(8, dic_id)
  let after = scalar_piece(
    "dictid_saved",
    body,
    write.exit_(),
    [],
    live_state(s, cells, lc),
    rws=[thm("st")],
  )
  let header = write_cells(
    ctx,
    s,
    body,
    lc,
    code[10:].to_owned(),
    s.writes()[2:].to_owned(),
    cells,
    "dictid",
  )
  first
  .then_(len)
  .then_(args)
  .then_(sum)
  .then_(tee)
  .then_(write)
  .then_(after)
  .then_(header)
  .only(op, "present", true)
}
