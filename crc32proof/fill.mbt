///|
fn fill_frame(fr : String) -> String {
  stars(["pts(val((t : Word[32]))+8192,drop(8192,(buf : \{bs})))",header("t",init_len)],fr)
}

///|
fn fill_mem(words : String) -> String {
  "star(arr(val((t : Word[32])),\{words}),\{fill_frame(frame)})"
}

///|
fn fill_rules() -> Unit raise {
  // The array access rules leave the entire suffix and header in the frame.
  for op in ["load","store"] {
    let args = ["(v : List[Value])","(l : List[Value])","(t : Word[32])",
      "(xs : \{ws})",region(fill_frame(frame)),"(j : Word[32])","0","(offset : Num)"] +
      (if op == "store" { ["(x : Word[32])"] } else { [] })
    let rule = @equal.beta_rule(at("st_arr_\{op}_offset",args))
    @logic.record("crc_fill_" + op,@bool.gen_all(rule))
  }
  let mem = init_mem("(buf : \{bs})","(fr : \{hprop})")
  let _ = lemma("crc_open_dirty",
    "∀ t : Word[32], ∀ buf : \{bs}, ∀ xs : \{ws}, ∀ fr : \{hprop}, 8192 <= LENGTH(buf) && words_bytes(xs) == take(8192,buf) → \{mem} == star(arr(val(t),xs),\{fill_frame("fr")})",
    seq([strip(),
      @tactics.mp_tac(at("bulk_join",["(buf : \{bs})","8192"])),
      @tactics.disch_then(t => @tactics.mp_tac(@equal.ap_term(tm("pts(val((t : Word[32])))"),t))),
      asimp([thm("arr"),thm("pts_split"),thm("length_take"),thm("star_assoc")]),
      @tactics.disch_then(t => rw([@equal.sym(t),thm("star_assoc")]))]))
}

///|
fn fill_inv(base : Bool, rank : String) -> String {
  let n = if base { "i" } else { "i+256" }
  let end = if base { 256 } else { 1792 }
  let lc = values(["t",init_len,"tmp","word(i)"])
  state_lambda +
  "vs == NIL && (∃ i : Num, ∃ xs : \{ws}, ∃ tmp : Word[32], lc == \{lc} && i <= \{end} && \{rank} && 8192 <= LENGTH(buf) && val(t)+8192 <= 4294967296 && crc_prefix(xs,\{n}) && \{fill_mem("xs")}(h))"
}

///|
fn fill_rank(end : Int) -> @tactics.Tactic raise {
  seq([strip(),arw([]),exs(["\{end}-(i : Num)"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([
      @int.asm_arith_tac,
      seq([exs(["(i : Num)","(xs : \{ws})","(tmp : Word[32])"]),arw([])]),
    ]))])
}

///|
fn fill_facts() -> @tactics.Tactic raise {
  seq([both([thm("val_ult")]),val_words_tac(),
    have("LENGTH((xs : \{ws})) == 2048",seq([
      @tactics.first_assum(t => {
        guard @logic.head_name(@kernel.concl(t)) == "crc_prefix" else { return @tactics.no_tac }
        @tactics.accept_tac(@bool.conjunct1(@simp.rewrite_rule(ths([thm("crc_prefix")]))(t)))
      }),
    ])),arw([@arith.thm("ADD_CLAUSES")]),calc(),arw([])])
}

///|
fn fill_vcs(base : Bool) -> Array[@tactics.Tactic] raise {
  let facts = fill_facts()
  let side = seq([facts,@int.asm_arith_tac])
  let index = if base { "(i : Num)" } else { "(i : Num)+256" }
  let end = if base { 256 } else { 1792 }
  let next = seq([
    facts,
    both([@arith.thm("ADD_CLAUSES")]),
    if base {
      have("crc_bits(8,(word((i : Num)) : Word[32])) == crc_entry(i)",
        seq([@tactics.conv_tac(@equal.sym_conv),@tactics.match_mp_tac(thm("crc_row0")),@int.asm_arith_tac]))
    } else {
      have("word_xor(word_jushr(EL((i : Num),(xs : \{ws})),word(8)),EL(val(word_and(EL(i,xs),word(255))),xs)) == crc_entry(i+256)",
        seq([@tactics.match_mp_tac(thm("crc_prefix_row")),arw([])]))
    },
    exs(["(i : Num)+1","list_update((xs : \{ws}),\{index},crc_entry(\{index}))"]),
    take_star(),
    arw([@equal.gsym(@words.thm("WORD_ADD")),arith("∀ i : Num, i+1+256 == i+256+1")]),
    @tactics.disch_tac,arw([]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(@list.List([
      solve(seq([@tactics.match_mp_tac(thm("crc_prefix_step")),arw([]),@int.asm_arith_tac])),
      @int.asm_arith_tac,
    ])),
  ])
  let done = seq([facts,exs(["(i : Num)"]),have("(i : Num) == \{end}",@int.asm_arith_tac),
    @logic.subst_only("i"),exs(["(xs : \{ws})"]),arw([]),calc(),arw([])])
  if base { [side,next,done] } else {
    [side,seq([facts,@tactics.mp_tac(at("val_and255",["EL((i : Num),(xs : \{ws}))"])),@int.asm_arith_tac]),side,next,done]
  }
}

///|
fn prove_fill(f : FunctionSpec) -> Fragment raise {
  let vars = f.binders().map(v => "∀ \{v}, ").join("")
  let q = @term_syntax.print_term(@equal.rhs(@kernel.concl(beta()(tm(body_post("(\{f.post})"))))))
  let p = body_pre("(\{f.pre})","args",f.zeros())
  let (guard_ops,first,rest) = split_loop(@wasm.code_of_wat(role("fill").wat))
  let (reset,more,last) = split_loop(@lists.mk_list(@list.List(rest),@kernel.type_of(rest[0])))
  let init = fill_inv(true,"256-i < 257")
  let fixed = fill_inv(true,"256 <= i")
  let next_row = fill_inv(false,"1792-i < 1793")
  let completed = fill_inv(false,"1792 <= i")
  let guard_vc = seq([both([thm("val_ult")]),val_words_tac(),arw([])])
  let start = fragment("crc_fill_guard",vars+"∀ args : List[Value], ",q,p,guard_ops,init,"[\{q}]",[
    seq([guard_vc,exs(["(NIL : List[Value])"]),rw([@lists.thm("APPEND")])]),
    seq([guard_vc,have("8192 <= LENGTH((buf : \{bs}))",@int.asm_arith_tac),
      @tactics.mp_tac(at("crc_dirty_words",["(buf : \{bs})"])),arw([]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      exs(["0","(xs : \{ws})"]),
      asimp([thm("crc_prefix_start"),@equal.gsym(thm("crc_open_dirty"))]),calc(),arw([]),@int.asm_arith_tac]),
  ])
  // Package one repeated bit step so the symbolic register stays linear
  // in the unroll count. The chunk matcher checks its instruction bytes.
  let bit_code = @wasm.code_of_wat((
    #|local.tee 2
    #|i32.const 1
    #|i32.and
    #|i32.const 3988292384
    #|i32.mul
    #|local.get 2
    #|i32.const 1
    #|i32.shr_u
    #|i32.xor
  ))
  let bit = sym_prove("crc_fill_bit",
    "∀ a : Word[32], ∀ b : Word[32], ∀ d : Word[32], ∀ e : Word[32], ∀ p : Word[32], ∀ x : Word[32], ∀ R : \{rty}, sl_triple(st(\{values(["p","x"])},\{values(["a","b","d","e"])},R),\{@term_syntax.print_term(bit_code)},st(\{values(["p","crc_bit(x)"])},\{values(["a","b","x","e"])},R))",
    [],[],rws=[thm("crc_machine_bit")],kind="lemma")
  let build_loop = (base : Bool, ops : @kernel.Term, entry : String, after : String) => {
    let end = if base { 256 } else { 1792 }
    let name = if base { "crc_fill_base" } else { "crc_fill_rows" }
    let before = fill_inv(base,"\{end}-i == (r : Num)")
    let branch = fill_inv(base,"\{end}-i < (r : Num)")
    let body = fragment(name,vars+"∀ r : Num, ",q,before,@basics.dest_list(ops).to_array(),after,"[\{branch},\{q}]",fill_vcs(base),
      chunks=if base { [bit] } else { [] },
      rules=["crc_fill_store","crc_fill_load"]+@logic.step_rules,
      rws=[thm("crc_machine_bit"),thm("crc_eight_bits")])
    body.ranked(name+"_loop","r",end.to_string(),entry,fill_rank(end),fill_rank(end))
  }
  let base = build_loop(true,first,init,fixed)
  let mid = fragment("crc_fill_reset",vars,q,fixed,reset,next_row,"[\{q}]",[
    seq([have("(i : Num) == 256",@int.asm_arith_tac),@logic.subst_only("i"),exs(["0","(xs : \{ws})"]),calc(),arw([])]),
  ])
  let rows = build_loop(false,more,next_row,completed)
  let finish = fragment("crc_fill_return",vars,q,completed,last,q,"[\{q}]",[
    seq([have("(i : Num)+256 == 2048",@int.asm_arith_tac),have("!(\{short})",@int.asm_arith_tac),
      have("(xs : \{ws}) == crc_slices",seq([@tactics.match_mp_tac(thm("crc_prefix_done")),
        @tactics.first_x_assum(t => if @logic.head_name(@kernel.concl(t)) == "crc_prefix" { @tactics.mp_tac(t) } else { @tactics.no_tac }),arw([])])),
      take_star(),arw([thm("pts_split"),thm("crc_table_size"),thm("arr"),thm("star_assoc")])]),
  ])
  start.then_(base).then_(mid).then_(rows).then_(finish)
}
