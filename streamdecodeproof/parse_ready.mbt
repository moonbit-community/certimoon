// Combine the mode alternatives with the corresponding concrete
// field or Huffman reader, including the zero-width extra fields.

///|
fn sd_map_alternatives(
  cases : @kernel.Thm,
  index : Int32,
  prove : (Int32, @kernel.Thm) -> @kernel.Thm raise,
) -> @kernel.Thm raise {
  if !@basics.is_disj(@kernel.concl(cases)) {
    return prove(index, cases)
  }
  let (a, b) = @basics.dest_disj(@kernel.concl(cases))
  let left = prove(index, @kernel.assume_rule(a))
  let right = sd_map_alternatives(@kernel.assume_rule(b), index + 1, prove)
  @bool.disj_cases(
    cases,
    @bool.disj1(left, @kernel.concl(right)),
    @bool.disj2(@kernel.concl(left), right),
  )
}

///|
fn sd_pack_witnesses(
  vars : Array[String],
  proof : @kernel.Thm,
) -> @kernel.Thm raise {
  vars.rev_fold(init=proof, (t, s) => {
    let v = tm(s)
    @bool.exists_rule(@bool.mk_exists(v, @kernel.concl(t)), v, t)
  })
}

///|
fn sd_parse_ready_rule(tok : Bool) -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let x = "(x : \{bs})"
  let seed = "(seed : \{bs})"
  let h = "(h : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let hist = "APPEND(\{c},\{x})"
  let phase = "sd_at(\{s},12)"
  let prefix_ = if tok {
    "sd_token_prefix(\{s},\{hist},\{seed},\{h},NIL,\{p},\{q},\{dd},\{ll}) && \{phase} == 8 && !(sd_at(state,108) == 1) && sd_at(state,116) <= 13"
  } else {
    "sd_header_prefix(\{s},\{hist},\{p},\{q},NIL) && !(\{phase} == 4)"
  }
  let pre = tm(
    "40960 <= LENGTH(\{s}) && sd_reader_input(\{s},\{c},\{q},\{input},\{word("len")}) && take(sd_at(state,0),input) == \{x} && \{prefix_}",
  )
  let facts = sd_fields(@kernel.assume_rule(pre))
  let modes = if tok {
    at("sd_token_modes", [s, hist, seed, h, p, q, dd, ll])
  } else {
    at("sd_header_modes", [s, hist, p, q])
  }
  let tables = if tok {
    sd_fields(
      sd_apply(
        at("sd_token_search_tables", [s, ll, dd]),
        facts + sd_unfold("sd_token_prefix", facts[3]),
      ),
    )
  } else {
    []
  }
  let read = sd_map_alternatives(sd_apply(modes, facts), 0, (idx, branch_) => {
    let conditions = sd_fields(branch_)
    let code = conditions[conditions.length() - 1]
    let tree = "cl_lengths(\{hist},\{p}+3+14,sd_at(\{s},96))"
    let more = if !tok && idx == 4 {
      sd_fields(
        sd_apply(at("sd_cl_search_table", [s, tree]), facts + conditions),
      )
    } else {
      tables
    }
    let interpret = (prefix_th : @kernel.Thm) => {
      let args = parts(@kernel.concl(prefix_th))
      let field = @logic.head_name(@kernel.concl(prefix_th)) ==
        "sd_field_prefix"
      let rules = facts + more + [prefix_th]
      let run = if field {
        let w = args[4]
        let n = @kernel.mk_comb(@kernel.rator(tm(word("word(0)"))), w)
        let rule = @kernel.inst_rule(
          @list.List([(n, tm(word("need"))), (args[2], tm(p))]),
          @bool.spec_all(thm("sd_field_at_point")),
        )
        let value = @kernel.mk_comb(
          @kernel.rator(tm("val(\{word("need")})")),
          n,
        )
        let eq = sd_under(
          @basics.mk_eq(value, w),
          [],
          seq([
            rw([thm("sd_cell_val")]),
            @tactics.repeat_tac(@class.cond_cases_tac),
            @tactics.conv_tac(@words.word_reduce_conv),
            rw([]),
          ]),
        )
        sd_apply(@equal.subs(ths([eq]), rule), rules, solve=g => {
          sd_under(
            g,
            if tok {
              [facts[6]]
            } else {
              []
            },
            seq([@tactics.repeat_tac(@class.cond_cases_tac), @int.asm_arith_tac]),
          )
        })
      } else {
        let (offset, size, cap) = if !tok {
          (640, 230, 19)
        } else if idx == 0 {
          (4096, 768, 288)
        } else {
          (5120, 256, 32)
        }
        let rows = "take(\{size},drop(\{offset},\{s}))"
        let sub = [
          (args[2], tm(p)),
          (args[4], tm("(lens : \{sd_ns})")),
          (args[5], tm("(limit : Num)")),
          (tm(rows), tm("(rows : \{bs})")),
          (tm(word("word(\{cap})")), tm(word("cap"))),
        ]
        sd_apply(
          @kernel.inst_rule(
            @list.List(sub),
            @bool.spec_all(thm("sd_symbol_at_point")),
          ),
          rules,
          solve=g => sd_under(g, [], @int.arith_tac),
        )
      }
      @bool.conj(prefix_th, run)
    }
    let answer = if tok && idx == 0 {
      interpret(code)
    } else {
      sd_recover(code, t => sd_pack_witnesses(["(a : Num)"], interpret(t)))
    }
    sd_pack(conditions[:conditions.length() - 1].to_owned() + [answer])
  })
  let result = @bool.gen_all(@bool.disch(pre, read))
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record(
    if tok {
      "sd_token_readers"
    } else {
      "sd_header_readers"
    },
    result,
    kind="theorem",
  )
}

///|
fn sd_token_readers() -> Unit raise {
  sd_parse_ready_rule(true)
}

///|
fn sd_header_readers() -> Unit raise {
  sd_parse_ready_rule(false)
}

///|
fn sd_read_at_point(tok : Bool) -> Unit raise {
  let args = sd_point_args()
  let view = args[2]
  let input = args[3]
  let t = args[9]
  let seed = "(seed : \{bs})"
  let out = "(out : \{bs})"
  let base = "(base : \{bs})"
  let c = "APPEND(\{base},\{args[7]})"
  let ph = "sd_at(\{view},12)"
  let guard_ = if tok {
    "\{ph} == 8 && !(sd_at(view,108) == 1)"
  } else {
    "(\{ph} == 2 || \{ph} == 3 || \{ph} == 5 || \{ph} == 6 || \{ph} == 7)"
  }
  let pre = tm(
    "sd_point(\{args.join(",")}) && 40960 <= LENGTH(\{view}) && val(n) == LENGTH(chunk) && \{guard_}",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let opened = sd_apply(at("sd_point_open", args), f, solve=g => {
    sd_arithmetic([f[3]], g)
  })
  let (run, ex) = @bool.conj_pair(opened)
  let sub = sd_unfold("sd_private", sd_unfold("sd_running", run)[3])[7]
  let path = if tok { "token" } else { "header" }
  let proof = sd_recover(ex, acct => {
    let inputs = f + [acct, sub]
    let cursor = sd_apply(sd_instance("sd_point_reader", []), inputs)
    let residual = sd_unfold("sd_account", acct)[1]
    let command = sd_apply(
      sd_instance("sd_parse_" + path + "_open", [
        (sd_state, view),
        ("(c : \{bs})", c),
      ]),
      [residual, f[3]],
    )
    sd_recover(command, saved => {
      let change = [
        (sd_state, view),
        ("(c : \{bs})", base),
        ("(input : \{bs})", input),
        (word("len"), args[4]),
        ("(q : Num)", "dec_bits(\{t})"),
        ("(h : \{bs})", out),
      ]
      let ready = sd_apply(
        sd_instance("sd_" + path + "_readers", change),
        inputs + sd_fields(cursor) + sd_fields(saved),
        solve=g => sd_arithmetic([f[3]], g),
      )
      let vars = [seed, base, out, "(p : Num)"] +
        (if tok { ["(ll : \{sd_ns})", "(dd : \{sd_ns})"] } else { [] })
      sd_pack_witnesses(vars, sd_pack([run, acct, saved, cursor, ready]))
    })
  })
  let result = @bool.gen_all(@bool.disch(pre, proof))
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record("sd_point_read_" + path, result, kind="theorem")
}

///|
fn sd_point_read_token() -> Unit raise {
  sd_read_at_point(true)
}

///|
fn sd_point_read_header() -> Unit raise {
  sd_read_at_point(false)
}
