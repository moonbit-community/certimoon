// Branch-local arithmetic. In particular, the native signed comparisons
// are justified by bounds on the decoded field and the base it extends.

///|
fn sd_numbers(facts : Array[@kernel.Thm]) -> Array[@kernel.Thm] raise {
  facts.filter(h => {
    let t = @kernel.concl(h)
    if @basics.is_eq(t) {
      return @kernel.type_of(@equal.lhs(t)) == @kernel.type_of(tm("0"))
    }
    let k = @logic.head_name(t)
    k == "<" || k == "<="
  })
}

///|
fn sd_token_totals(
  sub : Int32,
  path : String,
  data : Array[@kernel.Thm],
) -> Array[@kernel.Thm] raise {
  if sub == 0 || sub == 3 || path == "wait" {
    return []
  }
  let start = sd_token_bit(sub)
  let field = if sub == 2 { "len" } else { "dist" }
  let idx = if sub == 2 { "(i : Num)" } else { "(j : Num)" }
  let size = "EL(\{idx},\{field}_extra)"
  let first = "EL(\{idx},\{field}_base)"
  let v = "sd_at((view : \{bs}),112)"
  let x = word("a")
  let end_ = sd_token_slice()
  let nums = sd_numbers(data)
  let value = "\{first}+le_bits(\{end_},\{start},\{size})"
  let got = sd_arithmetic(nums, tm("val(\{word("g")}) == \{size}"))
  let eq = @simp.pure_rewrite_rule(ths([got]))
  let extra = if sub == 2 {
    sd_fields(sd_apply(at("sd_length_value", [idx, end_, start]), data))
  } else {
    []
  }
  let context = nums.map(eq) + extra
  let small = sd_arithmetic(context, tm("1 <= \{value} && \{value} <= 32768"))
  let sum = @simp.pure_rewrite_rule(ths([thm("sd_cell_val")]))(
    at("val_add_nowrap", [word("word(\{v})"), x]),
  )
  let limit = sd_apply(sum, context, solve=g => {
    sd_arithmetic(context + sd_fields(small), g)
  })
  [got, limit] + sd_fields(small) + context
}

///|
fn sd_token_reply(
  sub : Int32,
  path : String,
  data : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let law = sd_instance("sd_token_result_\{sub}_\{path}", sd_token_env())
  let nums = sd_numbers(data) +
    data.filter(t => @basics.is_disj(@kernel.concl(t)))
  sd_apply(law, data, solve=g => {
    sd_under(
      g,
      nums,
      seq([
        rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
        @int.asm_arith_tac,
      ]),
    )
  })
}

///|
fn sd_token_pack(sub : Int32, path : String) -> Array[@kernel.Term] raise {
  let (ws, rc) = sd_token_outcome(sub, path)
  let env = @list.List(sd_token_env().map(p => (tm(p.1), tm(p.0))))
  ([rc] + ws).map(w => @kernel.vsubst(env, tm(w)))
}

///|
fn sd_token_image_rule(
  sub : Int32,
  path : String,
  data : Array[@kernel.Thm],
  finish~ : Int32 = 0,
) -> Array[@kernel.Thm] raise {
  let witness = sd_token_pack(sub, path)
  if finish > 0 {
    witness[0] = tm(word("word(\{finish})"))
  }
  let args = sd_token_image_args()[:2].to_owned().map(tm) + witness
  let post = @basics.list_mk_icomb("sd_token_image", @list.List(args))
  let keep = sd_unfold("sd_token_image", @kernel.assume_rule(post))
  let normalize = @simp.rewrite_rule(ths([thm("sd_cell_val")]))
  let image = keep.map(t => {
    normalize(@equal.conv_rule(@words.word_reduce_conv, normalize(t)))
  })
  let span = data.filter(t => {
      @logic.head_name(@kernel.concl(t)) == "sd_read_span"
    })[0]
  let span_facts = sd_unfold("sd_read_span", span)
  let raw = data + image + span_facts
  let numbers = sd_numbers(raw) +
    (if path == "wait" {
      [
        sd_under(
          tm("val(\{word("w")}) == 0"),
          [],
          rw(
            raw.filter(t => @basics.is_eq(@kernel.concl(t))) +
            [@words.thm("VAL_WORD_0")],
          ),
        ),
      ]
    } else {
      []
    })
  let limit = sd_arithmetic(
    [keep[0], data[1]],
    tm("40960 <= LENGTH((next : \{bs}))"),
  )
  let more = sd_apply(
    at("sd_token_scratch_alphabets", [
      "(view : \{bs})",
      "(next : \{bs})",
      "(ll : \{sd_ns})",
      "(dd : \{sd_ns})",
    ]),
    raw + [limit],
  )
  let old = sd_unfold("sd_running", data[2])
  let bounds = sd_unfold("sd_private", old[3])
  let exp = [
    @arith.thm("EXP"),
    @arith.thm("ADD_CLAUSES"),
    @words.thm("VAL_WORD_0"),
  ]
  let solve = g => {
    sd_under(
      g,
      numbers,
      seq([
        @tactics.try_tac(
          @logic.solve(
            rw(
              image +
              data.filter(u => @logic.eq_of(@kernel.concl(u), "val")) +
              bounds +
              exp,
            ),
          ),
        ),
        rw(image + exp),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw([]),
        @int.asm_arith_tac,
      ]),
    )
  }
  let seen = sd_fields(
    sd_apply(sd_instance("sd_token_common", []), raw, solve~),
  )
  let live = if ["invalid", "reserved", "far"].contains(path) || finish == 10 {
    []
  } else {
    [sd_apply(at("sd_token_running", ["(next : \{bs})"]), seen, solve~)]
  }
  [@kernel.assume_rule(post), limit, more] + image + seen + live
}
