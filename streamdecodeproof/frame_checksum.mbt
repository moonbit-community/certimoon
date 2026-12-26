// Link the two verified streaming checksum kernels:
// - CRC-32 (funcs 12 & 36) directly from crc32proof::fold_proof()
// - SIMD Adler-32 (func 13) via self-contained adler_*.mbt (~4s, no zlibproof/inflateproof bloat).

///|
using @logic {body_pre, body_post, sassn, solve, have}

///|
let frame : String = "(fp : \{rty})(gs,ms)"

///|
fn i32(x : String) -> String {
  "V_num(ConstInt32((\{x} : Word[32])))"
}

///|
fn v128(v : String) -> String {
  "V_vec(ConstVec128((\{v} : V128)))"
}

///|
fn hol_list(items : Array[String]) -> String {
  if items.is_empty() {
    "NIL"
  } else {
    "[" + items.join(", ") + "]"
  }
}

///|
fn star_rules() -> Array[@kernel.Thm] {
  [thm("star_assoc"), thm("star_comm"), thm("star_left_comm")]
}

///|
fn specialize(th : @kernel.Thm, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), th)
}

///|
fn calc() -> @tactics.Tactic {
  @tactics.conv_tac(@calc_num.num_reduce_conv)
}

///|
fn asimp(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_simp_tac(ths(ts))
}

///|
fn both(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths(ts))), rw(ts)])
}

///|
fn exs(xs : Array[String]) -> @tactics.Tactic raise {
  seq(xs.map(x => @tactics.exists_tac(tm(x))))
}

///|
fn have_tm(t : @kernel.Term, proof : @tactics.Tactic) -> @tactics.Tactic {
  @tactics.thenl(
    @tactics.subgoal_then(t, th => @tactics.assume_tac(th)),
    @list.List([proof, @tactics.all_tac]),
  )
}

///|
fn sd_val_words(t : @kernel.Term, acc : Array[@kernel.Term]) -> Unit {
  match t {
    Comb(Const("val", _), Comb(Const("word", _), _)) =>
      if !acc.iter().any(a => @basics.aconv(a, t)) {
        acc.push(t)
      }
    Comb(f, x) => {
      sd_val_words(f, acc)
      sd_val_words(x, acc)
    }
    _ => ()
  }
}

///|
fn val_words_tac() -> @tactics.Tactic {
  g => {
    let found = []
    for a in g.0 {
      sd_val_words(@kernel.concl(a.1), found)
    }
    sd_val_words(g.1, found)
    let haves = found.map(vw => {
      let m = @kernel.rand(@kernel.rand(vw))
      @tactics.try_tac(
        have_tm(
          @basics.mk_eq(vw, m),
          seq([@tactics.match_mp_tac(@logic.thm("zval")), @int.asm_arith_tac]),
        ),
      )
    })
    let is_val_word = (t : @kernel.Term) => {
      @basics.is_eq(t) &&
      (Some(@equal.lhs(t)) catch { _ => None }) is Some(l) &&
      found.iter().any(vw => @basics.aconv(vw, l))
    }
    seq(haves + [@logic.use_eqs(is_val_word)])(g)
  }
}

///|
#callsite(autofill(loc))
fn prim(
  name : String,
  eqs : String,
  on~ : String = "num",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let recursion = match on {
    "num" => @nums.thm("num_RECURSION")
    "list" => @ind_types.thm("list_RECURSION")
    "option" => @ind_types.thm("option_RECURSION")
    _ => @logic.thm(on + "_recursion")
  }
  let th = @recursion.new_recursive_definition(recursion)(tm(eqs)) catch {
    e => raise Failure("defining " + name + ": " + e.to_string())
  }
  @logic.record(name, th, kind="definition", doc~, loc~)
}

///|
fn split_loop(
  code : @kernel.Term,
) -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  let ops = @basics.dest_list(code).to_array()
  for i, op in ops {
    if @logic.head_name(op) == "Loop" {
      return (ops[:i].to_owned(), @kernel.rand(op), ops[i + 1:].to_owned())
    }
  }
  raise Failure("expected a loop")
}

///|
fn fragment(
  name : String,
  vars : String,
  rp : String,
  p : String,
  ops : Array[@kernel.Term],
  q : String,
  ls : String,
  vcs : Array[@tactics.Tactic],
  rules~ : Array[String] = @logic.step_rules,
  rws~ : Array[@kernel.Thm] = [],
  afters~ : Array[String] = [],
) -> Piece raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let code = @lists.mk_list(@list.List(ops), @kernel.type_of(ops[0]))
  let slot = tm("(fragment_ops : List[B_e])")
  let template = tm(
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, \{vars}sl_triple_g(sd_spec(\{inst}),fs,tabs,inst,\{rp},\{p},(fragment_ops : List[B_e]),\{q},\{ls})",
  )
  let safe = @bool.spec_all(
    @logic.sym_prove_term(
      "sd_" + name,
      @kernel.vsubst(@list.List([(code, slot)]), template),
      [],
      vcs,
      rules~,
      afters~,
      rws~,
      kind="lemma",
    ),
  )
  { safe, term: @logic.term_of_bound(module_ok(), safe) }
}

///|
fn sd_adler_machine_rules() -> Unit raise {
  let w = @words.thm
  let small = lemma(
    "zval",
    "∀ m : Num, m < 4294967296 → val((word(m) : Word[32])) == m",
    seq([strip, rw([w("VAL_WORD"), w("DIMINDEX_32")]), calc(), asimp([@arith.thm("MOD_LT")])]),
  )
  let _ = lemma(
    "zmod",
    "∀ a : Num, a < 4294967296 → word_umod((word(a) : Word[32]),word(65521)) == word(MOD(a,65521))",
    seq([
      strip,
      rw([w("word_umod"), w("modular")]),
      asimp([small, arith("65521 < 4294967296")]),
    ]),
  )
  let _ = lemma(
    "zand_bool",
    "∀ p : Bool, ∀ q : Bool, (word_and(wasm_bool(p),wasm_bool(q)) == word(0)) == !(p && q)",
    seq([
      gen,
      @class.bool_cases_tac(tm("(p : Bool)")),
      @class.bool_cases_tac(tm("(q : Bool)")),
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  @logic.record(
    "zmask_65535",
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @bool.gen(
        tm("(x : Word[32])"),
        at("val_low_mask", ["(x : Word[32])", "16"]),
      ),
    ),
  )
  let mask = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    @bool.ispec(
      tm("16"),
      @bool.ispec(
        tm("(x : Word[32])"),
        @bool.conjunct1(w("WORD_AND_MASK_WORD")),
      ),
    ),
  )
  let disjoint = @words.bitblast_rule(
    tm(
      "word_and(word_shl((y : Word[32]),16),word_and((x : Word[32]),word(65535))) == word(0)",
    ),
  )
  let _ = lemma(
    "adler_pack",
    "∀ a : Num, ∀ b : Num, a < 65521 → word_or(word_jshl((word(b) : Word[32]),word(16)),word(a)) == word(65536*b+a)",
    seq([
      strip,
      have(
        "word_and((word((a : Num)) : Word[32]),word(65535)) == word(a)",
        seq([
          rw([@bool.gen_all(mask)]),
          have("(a : Num) < 4294967296 && a < 65536", @int.asm_arith_tac),
          @logic.split_conjs(),
          asimp([small, @arith.thm("MOD_LT")]),
        ]),
      ),
      rw([w("word_jshl"), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc(),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm("word_shl((word((b : Num)) : Word[32]),16)"),
            tm("(word((a : Num)) : Word[32])"),
          ]),
          w("WORD_ADD_OR"),
        ),
      ),
      @tactics.undisch_then(
        tm("word_and((word((a : Num)) : Word[32]),word(65535)) == word(a)"),
        t => {
          let d = @simp.rewrite_rule(ths([t]))(
            @bool.ispecl(
              @list.List([
                tm("(word((b : Num)) : Word[32])"),
                tm("(word((a : Num)) : Word[32])"),
              ]),
              @bool.genl(
                @list.List([tm("(y : Word[32])"), tm("(x : Word[32])")]),
                disjoint,
              ),
            ),
          )
          rw([d])
        },
      ),
      @tactics.disch_then(t => {
        seq([
          rw([@equal.gsym(t)]),
          rw([@equal.gsym(w("WORD_ADD")), w("WORD_SHL_WORD")]),
        ])
      }),
      calc(),
      rw([]),
    ]),
  )
  prove_adler_math()
  prove_adler_cursor()
  adler_rows()
  adler_lanes()
  adler_dots()
  adler_accumulators()
}

///|
fn sd_crc32_raw_contract() -> Contract raise {
  let (pre, post, _, _) = @crc32proof.fold_proof()
  {
    name: "crc32_update_raw",
    index: 12,
    vars: [
      "c : Word[32]",
      "src : Word[32]",
      "off : Word[32]",
      "n : Word[32]",
      "t : Word[32]",
      "input : " + bs,
      "fp : " + rty,
    ],
    pre,
    post,
  }
}

///|
fn sd_crc32_contract() -> Contract raise {
  let f = sd_crc32_raw_contract()
  { ..f, name: "crc32_update", index: 36 }
}

///|
fn sd_crc32_raw_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let (_, _, raw_safe, raw_term) = @crc32proof.fold_proof()
  let (_, goal) = @basics.strip_forall(tm(f.goal()))
  let a = parts(goal)
  let g = tm("sd_spec(\{inst})")
  let rp = a[4]
  let sub = @list.List([(g, tm("(G : \{@logic.specs_ty})")), (rp, tm("(rp : \{@logic.sassn})"))])
  let safe = normal(@kernel.inst_rule(sub, @bool.spec_all(raw_safe)))
  let term = normal(@kernel.inst_rule(sub, @bool.spec_all(raw_term)))
  let body = Piece::{ safe, term }
  ctx.finish(f, body)
}

///|
fn sd_crc32_wrapper_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let regs = ["c", "src", "off", "n", "t"].map(word)
  let call = ctx.call(body, "crc32_update_raw", f.terms(), regs)
  let args = scalar_piece(
    "crc32_wrap_args",
    body,
    a[5],
    ins[:5].to_owned(),
    call.entry(),
    rws=sd_exp_rws(),
  )
  let end_ = scalar_piece(
    "crc32_wrap_ret",
    body,
    call.exit_(),
    [],
    a[7],
    rws=sd_exp_rws(),
  )
  ctx.finish(f, args.then_(call).then_(end_))
}

///|
fn sd_adler32_contract() -> Contract {
  let out = "(out : \{bs})"
  let mem = "star(pts(val(\{word("dst")}),\{out}),(fp : \{rty})(gs,ms))"
  let req = "word_add(\{word("src")},\{word("off")}) == \{word("dst")} && (zfact : Bool) && LENGTH(\{out}) <= (upper : Num) && LENGTH(\{out}) < 2147483648 && val(\{word("dst")})+LENGTH(\{out}) <= 4294967296"
  exact_contract(
    13,
    ["adler", "src", "off", "dst"],
    ["out : " + bs, "upper : Num", "zfact : Bool"],
    ["adler", "src", "off", "word(LENGTH((out : \{bs})))"],
    ["word(adler32_seed_update(val(\{word("adler")}),(out : \{bs})))"],
    "(gs : List[Value]) => (ms : Num) => \{mem}",
    "(gs : List[Value]) => (ms : Num) => \{mem}",
    req~,
    ensures="(zfact : Bool)",
    name="adler32_update",
  )
}

///|
fn sd_adler32_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let (_, goal) = @basics.strip_forall(tm(f.goal()))
  let a = parts(goal)
  let full = prove_update_loops()
  let rp_sub = @list.List([(a[4], tm("(rp : \{@logic.sassn})"))])
  let safe = normal(@kernel.inst_rule(rp_sub, full.safe))
  let body = Piece::{ safe, term: normal(full.term) }
  ctx.finish(f, body)
}
