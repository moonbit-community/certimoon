// Rebase the updated permutation on the new state. On a successful
// build the run prefix is empty and its first code starts at this bit.

///|
fn sd_cl_initial() -> Unit raise {
  let q = "(q : Num)"
  let _ = lemma(
    "sd_cl_initial",
    "∀ state : \{bs}, ∀ c : \{bs}, ∀ p : Num, ∀ q : Num, ∀ tree : \{sd_ns}, ∀ target : Num, " +
    "sd_at(state,100) == 0 && sd_at(state,104) == 0 && sd_at(state,68) == 0 && sd_at(state,76) == 0 && sd_at(state,72) == 0 && " +
    "p == q && q <= 8*LENGTH(c) && 0 < target && valid_code_tree(tree) && sd_widths(state,576,tree) && sd_canonical(state,640,tree,7) → " +
    "sd_rle_prefix(state,c,p,q,tree,target)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([thm("sd_rle_prefix")]),
      sd_witness(["0", q, "(NIL : \{sd_ns})"]),
      arw([
        thm("sd_runs"),
        thm("sd_widths"),
        thm("sd_code_prefix"),
        thm("dec_misses"),
        thm("fixed_prefix"),
        @lists.thm("LENGTH"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_cl_follow(
  path : String,
  slice : @kernel.Thm,
  table : @kernel.Thm,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let c = sd_token_slice()
  let pos = sd_header_end(6)
  let wait = path == "wait"
  let next = "(next : \{bs})"
  let tree = sd_cl_written(wait)
  let view = "(view : \{bs})"
  let sizes = sd_numbers(facts)
  let solve = (g : @kernel.Term) => sd_arithmetic(sizes, g)
  let finish = if wait || path == "width" {
    []
  } else {
    [solve(tm("\{sd_cl_seen(false)} == \{sd_cl_length()}"))]
  }
  if path == "bad" {
    let cmd = sd_apply(
      sd_instance("sd_header_dynamic_command", [
        (sd_state, view),
        ("(win : Num)", "sd_at(\{view},44)"),
        ("(c : \{bs})", c),
      ]),
      facts,
      solve~,
    )
    let bad = facts.filter(t => @basics.is_neg(@kernel.concl(t)))
    let done = @bool.gen(
      tm("(z : \{bs})"),
      @simp.rewrite_rule(ths(bad + finish.map(@equal.sym)))(cmd),
    )
    return sd_header_finish(pos, path, "reject", facts + [done])
  }
  let law = sd_apply(
    at("sd_width_slice", [next, "576", "19", tree]),
    facts,
    solve~,
  )
  let raw = sd_fill(@equal.lhs(@kernel.concl(law)), facts, g => {
    sd_under(
      g,
      [],
      rw(
        [slice] +
        facts.filter(t => @logic.head_name(@kernel.concl(t)) == "sd_widths"),
      ),
    )
  })
  let widths = @kernel.eq_mp(law, raw)
  let ready = if path != "rle" {
    [widths]
  } else {
    let valid = sd_fill(tm("valid_code_tree(\{tree})"), facts, solve)
    let accept = sd_fill(
      tm("sd_accept(\{tree},7,\{word("word(0)")}) == valid_code_tree(\{tree})"),
      facts,
      solve,
    )
    let ok = @kernel.eq_mp(@equal.sym(accept), valid)
    let canon = @kernel.eq_mp(
      sd_apply(
        at("sd_table_slice", [next, "640", "230", tree, "7"]),
        facts,
        solve~,
      ),
      @bool.mp(table, ok),
    )
    let init = at("sd_cl_initial", [
      next,
      c,
      sd_header_begin(7),
      pos,
      tree,
      "sd_at(\{view},88)+sd_at(\{view},92)",
    ])
    let start = sd_apply(init, facts + [canon, widths], solve~)
    [@equal.subs(ths(finish), start)]
  }
  let more = facts + ready
  let support = sd_header_continue(if path == "rle" { 7 } else { 6 }, pos, more)
  sd_header_finish(pos, path, "saved", more + support)
}

///|
fn sd_cl_branch_pre(path : String) -> @kernel.Term raise {
  @bool.mk_conj(
    sd_header_branch_pre(6, path, sd_cl_path(path)),
    tm(sd_cl_shape()),
  )
}

///|
fn sd_cl_step(path : String) -> Unit raise {
  let pre = sd_cl_branch_pre(path)
  let wait = path == "wait"
  let built = path == "rle" || path == "bad"
  let data = sd_cl_data(path, pre)
  let tree = sd_cl_written(wait)
  let slot = if wait { sd_cl_slot } else { sd_cl_new_slot() }
  let regs = sd_header_pack(6, path)
  let index = data.filter(t => {
    @basics.is_eq(@kernel.concl(t)) &&
    @logic.head_name(@equal.lhs(@kernel.concl(t))) == "val" &&
    @logic.head_name(@kernel.rand(@equal.lhs(@kernel.concl(t)))) == "word_add"
  })
  let image = sd_header_image_facts(regs, data, path != "bad").map(
    @simp.pure_rewrite_rule(ths(index)),
  )
  let slice = @kernel.assume_rule(
    tm("take(19,drop(576,(next : \{bs}))) == \{sd_cl_merge(slot)}"),
  )
  let rows = @kernel.assume_rule(tm(sd_cl_rows_need(tree)))
  let facts = data + image
  let advance = sd_cl_follow(path, slice, rows, facts)
  let post = [image[0], slice] + (if built { [rows] } else { [] })
  let req = @kernel.concl(sd_pack(post))
  let progress = @bool.gen(
    tm("(next : \{bs})"),
    @bool.disch(
      req,
      sd_fields(@kernel.assume_rule(req)).fold(init=advance, (t, h) => {
        @bool.prove_hyp(h, t)
      }),
    ),
  )
  let actual = sd_cl_response(path, data)
  let vars = regs + [tm(tree), tm(slot)]
  let rules = data.filter(t => {
    @logic.eq_of(@kernel.concl(t), "sd_accept") ||
    @logic.head_name(@kernel.concl(t)) == "valid_code_tree" ||
    @basics.is_neg(@kernel.concl(t))
  })
  let claim = sd_under(
    sd_cl_goal(built),
    [],
    seq([
      seq(vars.map(t => @tactics.exists_tac(t))),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(
          @tactics.first(
            @list.List(
              (data + [progress, actual]).map(t => @tactics.accept_tac(t)),
            ),
          ),
        ),
      ),
      rw([actual, @lists.thm("LENGTH_REPLICATE")] + rules),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  let result = if built {
    @bool.disj2(sd_cl_goal(false), claim)
  } else {
    @bool.disj1(claim, sd_cl_goal(true))
  }
  let proof = @bool.gen_all(@bool.disch(pre, result))
  sd_closed("sd_header_step_6_\{path}", @kernel.concl(proof), proof)
}

///|
fn sd_cl_steps() -> Unit raise {
  for path in ["wait", "width", "bad", "rle"] {
    sd_cl_step(path) catch {
      e => raise Failure("cl " + path + " " + e.to_string())
    }
  }
}
