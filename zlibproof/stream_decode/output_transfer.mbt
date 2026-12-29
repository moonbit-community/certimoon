// Translate the signed comparisons at the end of a pass into the
// phase of the semantic checkpoint.

///|
fn sd_after_point(
  path : String,
  window : String,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let lit = path == "literal"
  let stored = path == "stored"
  let k = sd_emit_count(path)
  let ph = sd_output_phase(lit, stored, k)
  let rule = (name : String, guards : Array[@kernel.Thm]) => {
    let change = [
      (word("k"), k),
      (word("ph"), ph),
      ("(window : \{bs})", window),
    ]
    if stored {
      change.push(("(b : \{bs})", sd_stored_data("val(\{k})")))
    }
    let data = facts + guards
    let numbers = data.filter(t => {
      let tag = @logic.head_name(@kernel.concl(t))
      tag == "<" ||
      tag == "<=" ||
      tag == "~" ||
      (tag == "=" && @logic.head_name(@equal.lhs(@kernel.concl(t))) == "val")
    })
    sd_apply(sd_instance("sd_image_" + name, change), data, solve=g => {
      sd_under(
        g,
        numbers,
        seq([
          rw([thm("wasm_bool_zero"), @equal.gsym(@words.thm("VAL_EQ"))]),
          @tactics.conv_tac(@words.word_reduce_conv),
          rw([]),
          @tactics.repeat_tac(@class.cond_cases_tac),
          @tactics.conv_tac(@words.word_reduce_conv),
          @int.asm_arith_tac,
        ]),
      )
    })
  }
  if lit {
    let cells = at(
      "sd_payload_cells",
      sd_phase_cells(word("r10"), sd_parts32()),
    )
    return @equal.subs(ths([sd_fields(cells)[28]]), rule(path, []))
  }
  sd_decide(tm("val(\{k}) == val(\{word("c80")})"), (all, h) => {
    if !all {
      rule(path + "_part", [h])
    } else if stored {
      sd_decide(tm("val(\{word("c16")}) == 1"), (final_, f) => {
        rule(if final_ { "stored_done" } else { "stored_block" }, [h, f])
      })
    } else {
      rule(path, [h])
    }
  })
}

///|
fn sd_run_expr(lit : Bool) -> String {
  let z = word("word(0)")
  let k = sd_emit_count(if lit { "literal" } else { "match" })
  let d = if lit { z } else { word("c84") }
  let byte = if lit { word("c112") } else { z }
  "sd_emit_run(val(\{k}),word_add(\{word("off")},\{word("c4")}),\{word("c60")},\{d},\{byte},(ring : \{bs}),\{sd_dst_image("(y : \{bs})")})"
}

///|
fn sd_emit_transfer(path : String) -> Unit raise {
  let lit = path == "literal"
  let k = sd_emit_count(path)
  let run = sd_run_expr(lit)
  let dst = "(dst0 : \{bs})"
  let y = "(y : \{bs})"
  let b = "(b : \{bs})"
  let pre = tm(
    sd_emit_pre(path) +
    " && LENGTH(\{dst}) < 2147483648 && val(\{word("off")})+val(\{word("cap")}) <= LENGTH(dst0)",
  )
  let facts = sd_fields(@kernel.assume_rule(pre))
  let active = sd_fields(
    sd_apply(@bool.spec_all(thm("sd_writable_" + path)), facts),
  )
  let result = sd_recover(active[active.length() - 1], witness => {
    let inputs = facts +
      sd_flat(witness) +
      active[:6].to_owned() +
      active[6:active.length() - 1].to_owned()
    let nums = [facts[facts.length() - 2], facts[facts.length() - 1], active[2]] +
      active[6:active.length() - 1].to_owned()
    let rule = sd_instance("sd_buffer_" + path, [("(k : Num)", "val(\{k})")])
    let output = sd_apply(rule, inputs, solve=g => {
      sd_under(
        g,
        nums,
        seq([
          @tactics.rule_assum_tac(
            @simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")])),
          ),
          @int.asm_arith_tac,
        ]),
      )
    })
    let (len, extra) = @bool.conj_pair(
      if lit {
        @equal.subs(
          ths([@equal.sym(@words.word_reduce_conv(tm("val(\{k})")))]),
          output,
        )
      } else {
        output
      },
    )
    let transfer = (h : @kernel.Thm) => {
      let data = sd_fields(h)
      let point = sd_after_point(path, "FST(\{run})", inputs + [len] + data)
      let byte = if lit {
        "[(word(val(\{word("c112")})) : Word[8])]"
      } else {
        b
      }
      let ph = sd_output_phase(lit, false, k)
      let next = sd_bytes32(
        sd_phase_cells(ph, sd_after_cells(lit, false, k, "FST(\{run})")),
      )
      let args = sd_point_args()
      args[2] = next
      args[7] = "APPEND(\{args[7]},(NIL : \{bs}))"
      args[8] = "APPEND(\{y},\{b})"
      args[9] = "(u : StreamDecState)"
      args[10] = sd_point_work(next)
      let post = tm(
        "∃ b : \{bs}, LENGTH(b) == val(\{k}) && SND(\{run}) == \{sd_dst_image("APPEND(\{y},\{b})")} && (∃ u : StreamDecState, sd_point(\{args.join(",")}))",
      )
      let pack = sd_pack([data[0], data[1], point])
      @bool.conj(len, @bool.exists_rule(post, tm(byte), pack))
    }
    if lit {
      transfer(extra)
    } else {
      sd_recover(extra, transfer)
    }
  })
  let proof = @bool.gen_all(
    @bool.disch(
      pre,
      @bool.conj(sd_pack(active[1:active.length() - 1].to_owned()), result),
    ),
  )
  assert_true(@kernel.hyp(proof).is_empty())
  @logic.record("sd_transfer_" + path, proof, kind="theorem")
}

///|
fn sd_transfer_literal() -> Unit raise {
  sd_emit_transfer("literal")
}

///|
fn sd_transfer_match() -> Unit raise {
  sd_emit_transfer("match")
}
