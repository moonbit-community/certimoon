// The cursor starts at exactly the bytes named by the point, even
// when the requested field started in a preceding call.

///|
fn sd_point_reader() -> Unit raise {
  let args = sd_point_args()
  let base = "(base : \{bs})"
  let seed = "(seed : \{bs})"
  let out = "(out : \{bs})"
  let view = args[2]
  let c = "APPEND(\{base},\{args[7]})"
  let pre = tm(
    "sd_point(\{args.join(",")}) && val(n) == LENGTH(chunk) && sd_account(view,v,x,y,t,\{seed},\{c},\{out})",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let info = sd_unfold("sd_point", f[0])
  let reader = sd_fields(
    sd_apply(
      at("sd_account_reader", [
        view,
        args[1],
        seed,
        c,
        out,
        args[7],
        args[8],
        args[9],
      ]),
      f,
    ),
  )
  let exact = sd_unfold("dec_exact", reader[0])
  let goal = tm(
    "sd_reader_input(\{view},\{base},dec_bits(\{args[9]}),\{args[3]},\{args[4]}) && take(sd_at(view,0),chunk) == \{args[7]}",
  )
  let proof = sd_under(
    goal,
    [],
    rw(
      [
        thm("sd_reader_input"),
        info[3],
        @equal.sym(info[6]),
        @simp.pure_rewrite_rule(ths([f[1]]))(info[5]),
        f[1],
      ] +
      reader +
      exact,
    ),
  )
  let result = @bool.gen_all(@bool.disch(pre, proof))
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record("sd_point_reader", result, kind="theorem")
}

///|
fn sd_parse_kind_rule(tok : Bool) -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let part = "(part : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let dd = "(dd : \{sd_ns})"
  let ll = "(ll : \{sd_ns})"
  let ph = "sd_at(\{s},12)"
  let prefix_ = if tok {
    "sd_token_prefix(\{s},\{c},\{seed},\{h},\{part},\{p},\{q},\{dd},\{ll})"
  } else {
    "sd_header_prefix(\{s},\{c},\{p},\{q},\{part})"
  }
  let kind = if tok {
    "(\{ph} == 8 && \{part} == NIL) || \{ph} == 9"
  } else {
    "((\{ph} == 2 || \{ph} == 3 || \{ph} == 5 || \{ph} == 6 || \{ph} == 7) && \{part} == NIL) || \{ph} == 4"
  }
  let defs = if tok {
    ["sd_token_prefix", "sd_distance_prefix"]
  } else {
    ["sd_header_prefix", "sd_stored_prefix", "sd_dynamic_prefix"]
  }
  sd_all(
    if tok {
      "sd_token_kind"
    } else {
      "sd_header_kind"
    },
    "\{prefix_} → \{kind}",
    seq([
      gen,
      rw(defs.map(thm)),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_token_kind() -> Unit raise {
  sd_parse_kind_rule(true)
}

///|
fn sd_header_kind() -> Unit raise {
  sd_parse_kind_rule(false)
}

///|
fn sd_parse_open_rule(tok : Bool) -> Unit raise {
  let s = sd_state
  let seed = "(seed : \{bs})"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let t = "(t : StreamDecState)"
  let p = "(p : Num)"
  let dd = "(dd : \{sd_ns})"
  let ll = "(ll : \{sd_ns})"
  let ph = "sd_at(\{s},12)"
  let guard_ = if tok {
    "\{ph} == 8"
  } else {
    "(\{ph} == 2 || \{ph} == 3 || \{ph} == 5 || \{ph} == 6 || \{ph} == 7)"
  }
  let mode = if tok {
    "Tokens(sd_at(\{s},16) == 1,\{ll},\{dd})"
  } else {
    "Header"
  }
  let prefix_ = if tok {
    "sd_token_prefix(\{s},\{c},\{seed},\{out},NIL,\{p},dec_bits(\{t}),\{dd},\{ll})"
  } else {
    "sd_header_prefix(\{s},\{c},\{p},dec_bits(\{t}),NIL)"
  }
  let vars = [p] + (if tok { [ll, dd] } else { [] })
  let pre = tm("sd_residual(\{s},\{t},\{seed},\{c},\{out}) && \{guard_}")
  let goal = @bool.list_mk_exists(
    @list.List(vars.map(tm)),
    tm(
      "sd_boundary(\{t},\{seed},sd_at(\{s},44),\{c},\{out},\{out},\{p},\{mode}) && \{prefix_}",
    ),
  )
  let use_kind = (token : Bool) => {
    @tactics.first_assum(th => {
      let name = if token { "sd_token" } else { "sd_header" }
      guard @logic.head_name(@kernel.concl(th)) == name + "_prefix" else {
        return @tactics.no_tac
      }
      @tactics.strip_assume_tac(@drule.match_mp(thm(name + "_kind"))(th))
    })
  }
  let yes = seq([
    use_kind(tok),
    @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
    @logic.subst_only("part"),
    @logic.subst_only("phase"),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@lists.thm("APPEND_NIL")]))),
    sd_witness(vars),
    @logic.subst_only("out"),
    arw([]),
  ])
  let no = seq([use_kind(!tok), @int.asm_arith_tac])
  let statement = @bool.mk_imp(pre, goal)
  let _ = @logic.lemma_term(
    if tok {
      "sd_parse_token_open"
    } else {
      "sd_parse_header_open"
    },
    @bool.list_mk_forall(@kernel.frees(statement), statement),
    seq([
      gen,
      @tactics.disch_then(h => {
        let (res, phases) = @bool.conj_pair(h)
        let facts = sd_unfold("sd_residual", res)
        let command = @simp.pure_rewrite_rule(ths([thm("sd_command")]))(
          facts[7],
        )
        seq([
          @tactics.assume_tac(phases),
          @tactics.thenl(
            @tactics.strip_assume_tac(command),
            @list.List(if tok { [no, yes] } else { [yes, no] }),
          ),
        ])
      }),
    ]),
  )
}

///|
fn sd_parse_token_open() -> Unit raise {
  sd_parse_open_rule(true)
}

///|
fn sd_parse_header_open() -> Unit raise {
  sd_parse_open_rule(false)
}

///|
/// Apply each reader twice to the same machine result. Its whole-slice
/// view checks the input limit. The shorter view is what the next
/// residual can retain across calls.
fn sd_parse_read_rule(field : Bool) -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let x = "(x : \{bs})"
  let input = "(input : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let len = word("len")
  let need = word("need")
  let rows = "(rows : \{bs})"
  let lens = "(lens : \{sd_ns})"
  let width = "(limit : Num)"
  let cap = word("cap")
  let table = [rows, lens, width, cap]
  let regs = (if field { [0, 48, 52, 64, 68] } else { [0, 48, 52, 72, 76] }).map(i => {
      word("word(sd_at(\{s},\{i}))")
    },
  )
  let start = [s, c, p, q, input, len] +
    (if field { [need] } else { [lens, width] })
  let call = (if field {
      [c, input, p, need, len]
    } else {
      table + [c, input, p, len]
    }) +
    regs
  let name = if field { "sd_field" } else { "sd_symbol" }
  let data = if field {
    "val(\{need}) <= 16 && sd_field_prefix(\{s},APPEND(\{c},\{x}),\{p},\{q},val(need))"
  } else {
    "\{width} <= 15 && sd_code_prefix(\{s},APPEND(\{c},\{x}),\{p},\{q},\{lens},limit) && sd_alphabet(lens,limit) && sd_search_table(\{table.join(",")})"
  }
  let pre = tm(
    "sd_reader_input(\{s},\{c},\{q},\{input},\{len}) && take(sd_at(state,0),input) == \{x} && \{data}",
  )
  let facts = sd_fields(@kernel.assume_rule(pre))
  let entry = @equal.subs(ths([facts[1]]), at(name + "_entry", start))
  let cursor = sd_apply(entry, facts)
  let both = ["_correct", "_consumed"].map(suffix => {
    sd_apply(at(name + suffix, call), facts + sd_fields(cursor))
  })
  let proof = @bool.gen_all(@bool.disch(pre, sd_pack([cursor] + both)))
  assert_true(@kernel.hyp(proof).is_empty())
  @logic.record(name + "_at_point", proof, kind="theorem")
}

///|
fn sd_parse_readers() -> Unit raise {
  sd_parse_read_rule(true)
  sd_parse_read_rule(false)
}

///|
fn sd_token_search_tables() -> Unit raise {
  let s = sd_state
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let tables = [(4096, 768, 288, ll), (5120, 256, 32, dd)].map(t => {
    "sd_alphabet(\{t.3},15) && sd_search_table(take(\{t.1},drop(\{t.0},\{s})),\{t.3},15,word(\{t.2}))"
  })
  let _ = lemma(
    "sd_token_search_tables",
    "∀ state : \{bs}, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, 40960 <= LENGTH(state) && sd_alphabets(state,ll,dd) → " +
    tables.join(" && "),
    seq([
      gen,
      @tactics.disch_then(t => {
        let (room, alpha) = @bool.conj_pair(t)
        let sizes = sd_unfold("sd_alphabets", alpha)
        let slices = @kernel.eq_mp(
          sd_apply(at("sd_alphabet_slices", [s, ll, dd]), sizes + [room]),
          alpha,
        )
        seq([
          seq(sizes[:2].to_owned().map(u => @tactics.assume_tac(u))),
          @tactics.mp_tac(slices),
          rw(
            [
              "sd_alphabet", "sd_search_table", "valid_litlen_tree", "valid_distance_tree",
            ].map(thm),
          ),
          @tactics.conv_tac(@words.word_reduce_conv),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          arw([]),
          g => @tactics.accept_tac(@class.taut(g.1))(g),
        ])
      }),
    ]),
  )
}
