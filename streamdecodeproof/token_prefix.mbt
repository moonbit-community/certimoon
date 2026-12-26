// Each token subphase saves exactly one unfinished code or field.
// Reconstitute the representation after the read using only symbols
// and fields that end inside the newly consumed prefix.

///|
fn sd_token_state(sub : Int32, s : String, c : String, q : String) -> String {
  let a = "(a : Num)"
  let b = "(b : Num)"
  let i = "(i : Num)"
  let j = "(j : Num)"
  let p = "(p : Num)"
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let cell = (k : Int32) => "sd_at(\{s},\{k})"
  let common = "\{cell(12)} == \{if sub == 5 {9} else {8}} && \{cell(108)} == \{if sub == 5 {0} else {sub}}"
  let clear = "\{cell(68)} == 0 && \{cell(76)} == 0"
  let first = "decode_symbol(\{c},\{p},\{ll},15)"
  if sub == 0 {
    return "\{common} && sd_code_prefix(\{s},\{c},\{p},\{q},\{ll},15)"
  }
  if sub == 1 {
    return "\{common} && \{clear} && \{first} == (\{cell(112)},\{q}) && \{p} < \{q} && \{cell(112)} < 256"
  }
  let len = "\{first} == (257+\{i},\{a}) && \{p} < \{a} && \{i} < 29"
  let extra = (what : String, idx : String, start : String) => {
    let k = "EL(\{idx},\{what}_extra)"
    "\{cell(112)} == EL(\{idx},\{what}_base) && \{cell(116)} == \{k} && sd_field_prefix(\{s},\{c},\{start},\{q},\{k})"
  }
  if sub == 2 {
    return "\{common} && \{len} && \{extra("len",i,a)}"
  }
  let d = "\{a}+EL(\{i},len_extra)"
  let count = "\{cell(80)} == EL(\{i},len_base)+le_bits(\{c},\{a},EL(\{i},len_extra))"
  let saved = "\{common} && \{len} && \{count}"
  if sub == 3 {
    return "\{saved} && sd_code_prefix(\{s},\{c},\{d},\{q},\{dd},15)"
  }
  let dist = "decode_symbol(\{c},\{d},\{dd},15) == (\{j},\{b}) && \{d} < \{b} && \{j} < 30"
  if sub == 4 {
    return "\{saved} && \{dist} && \{extra("dist",j,b)}"
  }
  "\{saved} && \{dist} && \{clear} && \{q} == \{b}+EL(\{j},dist_extra) && " +
  "\{cell(84)} == EL(\{j},dist_base)+le_bits(\{c},\{b},EL(\{j},dist_extra)) && 1 <= \{cell(84)} && \{cell(84)} <= LENGTH((h : \{bs}))+LENGTH((seed : \{bs})) && \{cell(84)} <= \{cell(44)}"
}

///|
fn sd_token_intro_rule(sub : Int32) -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let q = "(q : Num)"
  let a = "(a : Num)"
  let b = "(b : Num)"
  let i = "(i : Num)"
  let j = "(j : Num)"
  let extra = "sd_alphabets(\{s},(ll : \{sd_ns}),(dd : \{sd_ns})) && sd_at(state,104) == 0"
  let goal = "sd_token_prefix(\{s},\{c},(seed : \{bs}),(h : \{bs}),NIL,(p : Num),\{q},dd,ll)"
  let stage = sd_token_state(sub, s, c, q)
  let prove = @tactics.try_tac(
    @logic.solve(
      seq([
        arw([
          @lists.thm("LENGTH"),
          @lists.thm("APPEND_NIL"),
          @arith.thm("ADD_CLAUSES"),
          thm("seed_copy_step"),
        ]),
        @int.asm_arith_tac,
      ]),
    ),
  )
  let split = seq([@tactics.repeat_tac(@tactics.conj_tac), prove])
  let select = (b_ : Bool) => {
    if b_ {
      @tactics.disj1_tac
    } else {
      @tactics.disj2_tac
    }
  }
  let steps = [
    gen,
    @tactics.disch_tac,
    @logic.split_conjs(),
    rw([thm("sd_token_prefix"), thm("sd_distance_prefix")]),
    split,
    select(sub == 0),
  ]
  if sub == 0 {
    steps.push(split)
  } else {
    steps.push(
      sd_witness(
        if sub == 1 {
          ["sd_at(\{s},112)", q]
        } else {
          ["257+\{i}", a]
        },
      ),
    )
    steps.push(split)
    steps.push(select(sub == 1))
    if sub >= 2 {
      steps.push(sd_witness([i]))
      steps.push(split)
      steps.push(select(sub == 2))
      if sub >= 3 {
        steps.push(select(sub == 3))
        if sub >= 4 {
          steps.push(sd_witness([j, b]))
          steps.push(split)
          steps.push(select(sub == 4))
        }
      }
    }
    steps.push(split)
  }
  sd_all(
    "sd_token_intro_\{sub}",
    "\{extra} && \{stage} → \{goal}",
    seq(steps),
  )
}

///|
fn sd_token_intro_ll() -> Unit raise {
  sd_token_intro_rule(0)
}

///|
fn sd_token_intro_literal() -> Unit raise {
  sd_token_intro_rule(1)
}

///|
fn sd_token_intro_length() -> Unit raise {
  sd_token_intro_rule(2)
}

///|
fn sd_token_intro_dist() -> Unit raise {
  sd_token_intro_rule(3)
}

///|
fn sd_token_intro_extra() -> Unit raise {
  sd_token_intro_rule(4)
}

///|
fn sd_token_intro_match() -> Unit raise {
  sd_token_intro_rule(5)
}

///|
fn sd_token_origin_rule(sub : Int32) -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let q = "(q : Num)"
  let a = "(a : Num)"
  let b = "(b : Num)"
  let i = "(i : Num)"
  let j = "(j : Num)"
  let p = "(p : Num)"
  let z = "(z : \{bs})"
  let dd = "(dd : \{sd_ns})"
  let ll = "(ll : \{sd_ns})"
  let input = "APPEND(\{c},\{z})"
  let before = "sd_token_prefix(\{s},\{c},(seed : \{bs}),(h : \{bs}),NIL,\{p},\{q},\{dd},\{ll}) && sd_at(state,12) == 8 && sd_at(state,108) == \{sub}"
  let stage = sd_token_state(sub, s, c, q)
  let past = sd_token_state(sub, s, input, q)
  let vars = if sub == 0 {
    []
  } else if sub == 4 {
    [a, i, b, j]
  } else {
    [a, i]
  }
  let witnesses = if sub == 4 {
    [a, i, "(a' : Num)", "(sym' : Num)"]
  } else {
    vars
  }
  let goal = @bool.list_mk_exists(@list.List(vars.map(tm)), tm(stage))
  let stmt = @bool.mk_imp(tm(before), goal)
  let _ = @logic.lemma_term(
    "sd_token_origin_\{sub}",
    @bool.list_mk_forall(@kernel.frees(stmt), stmt),
    seq([
      gen,
      rw([thm("sd_token_prefix"), thm("sd_distance_prefix")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      sd_witness(witnesses),
      arw([]),
    ]),
  )
  if sub == 0 {
    return
  }
  let start = @basics.conjuncts(tm(past)).to_array()
  let keep = @bool.list_mk_conj(
    @list.List(start[:start.length() - 1].to_owned()),
  )
  let change = @bool.mk_imp(tm(stage), keep)
  let d = "\{a}+EL(\{i},len_extra)"
  let tac = [
    gen,
    @tactics.disch_tac,
    @logic.split_conjs(),
    sd_fact(
      "sd_symbol_extension",
      [c, z, p, ll, "15", "257+\{i}", a],
      seq([arw([]), @int.asm_arith_tac]),
    ),
  ]
  if sub == 4 {
    tac.push(
      sd_fact(
        "sd_symbol_extension",
        [c, z, d, dd, "15", j, b],
        seq([arw([]), @int.asm_arith_tac]),
      ),
    )
  }
  if sub == 3 {
    tac.push(
      @tactics.first_assum(t => {
        guard @logic.head_name(@kernel.concl(t)) == "sd_code_prefix" else {
          return @tactics.no_tac
        }
        seq(
          sd_unfold("sd_code_prefix", t)[:2]
          .to_owned()
          .map(u => @tactics.assume_tac(u)),
        )
      }),
    )
  }
  if sub >= 3 {
    tac.push(
      sd_fact(
        "dec_prefix_bits",
        ["EL(\{i},len_extra)", c, z, a],
        @int.asm_arith_tac,
      ),
    )
  }
  tac.push(arw([]))
  let _ = @logic.lemma_term(
    "sd_token_extend_\{sub}",
    @bool.list_mk_forall(@kernel.frees(change), change),
    seq(tac),
  )
}

///|
fn sd_token_origin_ll() -> Unit raise {
  sd_token_origin_rule(0)
}

///|
fn sd_token_origin_length() -> Unit raise {
  sd_token_origin_rule(2)
}

///|
fn sd_token_origin_dist() -> Unit raise {
  sd_token_origin_rule(3)
}

///|
fn sd_token_origin_extra() -> Unit raise {
  sd_token_origin_rule(4)
}
