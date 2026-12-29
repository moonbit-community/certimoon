// The allocation cursor is indexed by width. Isolating one cursor cell
// and one width cell lets the checked reverse loop write a packed entry
// without changing the rest of either array.

///|
let pack_len = "LENGTH(\{width_ls})"

///|
let pack_at = "word_add(\{merge_lens},word(4*\{width_i}))"

///|
let pack_ptr = "word_add(\{width_c},word_jshl(word(\{width_w}),word(2)))"

///|
let pack_slot = "word(enc_next_code(\{width_ls},SUC(\{width_i}),\{width_w}))"

///|
let pack_word = "enc_field_word(\{width_ls},\{width_i})"

///|
let pack_bases = "\{width_limit} && \{code_ok} && LENGTH(\{code_words}) == \{pack_len} && LENGTH(\{fast_slots}) == 16"

///|
let pack_temps : Array[String] = ["v6","v7","v10","v11","v12"]

///|
let pack_names : Array[String] = (["weights","slots"]+pack_temps).map(typed)

///|
let pack_scope : String = width_scope+"∀ rp : \{sassn}, ∀ v5 : Word[32], ∀ v8 : Word[32], ∀ v9 : Word[32], "

///|
let pack_vars : String = pack_scope+"∀ r : Num, ∀ i : Num, "+pack_names.map(v=>"∀ \{v}, ").join("")

///|
fn pack_mem(ws : String,s : String) -> String {
  stars(["arr(val(\{merge_lens}),\{ws})","arr(val(\{width_c})+64,\{s})"],frame)
}

///|
let pack_area : String = pack_mem(code_words,fast_slots)

///|
fn pack_regs() -> Array[String] {
  let a = width_params+["v5","v6","v7","v8","v9","v10","v11","v12"].map(as_word)
  a[0] = pack_at
  a[1] = "word(\{pack_len}-\{width_i})"
  a
}

///|
fn pack_facts(i : String,extra : String) -> String {
  "\{pack_bases} && \{code_prefix(i,code_words)} && \{code_cursor(i,fast_slots)} && (\{extra})"
}

///|
let pack_fact : String = pack_facts(width_i,"\{width_i} < \{pack_len} && \{pack_len}-i == \{rank}")

///|
fn pack_state(test_ : String,advanced? : Bool = false) -> String {
  let idx = if advanced {"SUC(\{width_i})"} else {width_i}
  let vars = (if advanced {[]} else {["i : Num"]})+pack_names
  state_lambda+"vs == NIL && ("+vars.map(v=>"∃ \{v}, ").join("")+
    "lc == \{values(pack_regs())} && \{pack_facts(idx,test_)} && \{pack_area}(h))"
}

///|
let pack_join : String = pack_state("\{width_i} < \{pack_len} && \{pack_len}-i == \{rank}",advanced=true)

///|
fn pack_bounds() -> Unit raise {
  let c = width_c
  let i = width_i
  let w = @words.thm
  let _ = lemma("enc_pack_address","∀ counts : Word[32], ∀ i : Num, val(counts)+128 <= 4294967296 && i < 16 → "+
    "val(word_add(counts,word_jshl(word(i),word(2))))+64 == val(counts)+64+4*i",
    seq([strip(),get_fact("enc_shl",["2",i]),get_fact("enc_dest",[c,"4*\{i}"]),@tactics.pop_assum(t=>@tactics.mp_tac(t)),
      arw([]),calc(),@int.asm_arith_tac]))
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let rest = region(stars(["arr(val(\{c})+64,\{fast_slots})"],frame))
  let load = @equal.beta_rule(at("st_arr_load_offset",[v,lc,merge_lens,code_words,rest,as_word("word(\{i})"),"0","0"]))
  let mem = region(pack_area)
  let _ = lemma("enc_pack_read","∀ v : List[Value], ∀ l : List[Value], ∀ counts : Word[32], ∀ slots : \{word_list}, "+
    "∀ lens : Word[32], ∀ weights : \{word_list}, ∀ fp : \{rty}, ∀ i : Num, "+
    "val(lens)+4*LENGTH(weights) <= 4294967296 && i < LENGTH(weights) → "+
    "sl_triple(st(APPEND(v,\{values([pack_at])}),l,\{mem}),[Load(T_i32,NONE,0,0)],st(APPEND(v,\{values(["EL(i,weights)"])}),l,\{mem}))",
    seq([strip(),@tactics.mp_tac(load),arw([@class.thm("ETA_AX"),w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]),calc(),
      have("\{i} < 4294967296",@int.asm_arith_tac),asimp([w("WORD_SHL_WORD"),@arith.thm("MOD_LT"),@arith.thm("ADD_CLAUSES")]),calc(),arw([])]))
}

///|
fn pack_active() -> Fragment raise {
  let ls = width_ls
  let i = width_i
  let d = width_d
  let w = width_w
  let ws = code_words
  let s = fast_slots
  let p = "val(\{merge_lens})"
  let a = "val(\{width_c})+64"
  let sides = ["enc_code_rest(\{p},\{ws},\{i})","enc_code_rest(\{a},\{s},\{w})"]
  let valid = pack_fact+" && 0 < \{w} && \{w} <= \{d}"
  let frame_ = build_framed(valid,sides)
  let regs = pack_regs()
  regs[6] = "word(\{w})"
  let yes = checked_fragment("enc_std_assign").subst(only_registers(regs)+[
    (merge_lens,pack_at),("(fp : \{rty})",frame_)])
  let sized = seq([arw([]),@int.asm_arith_tac])
  let focus = seq([get_fact("enc_code_focus",[p,ws,i,pack_word],tac=sized),
    get_fact("enc_code_focus",[a,s,w,as_word(pack_slot)],tac=sized),
    get_fact("enc_dest",[merge_lens,"4*\{i}"]),get_fact("enc_pack_address",[width_c,w]),
    get_fact("enc_code_index",[ls,i,ws],tac=arw([])),get_fact("enc_code_slot",[ls,i,d,s],tac=sized)])
  let norm = build_call_rules()
  let enter = seq([rw(norm),strip(),focus,take_star(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let mid = join_state(regs,valid,pack_area)
  let out = ["list_update(\{ws},\{i},\{pack_word})","list_update(\{s},\{w},\{pack_slot})"]
  let next = [as_word("word(\{w})"),pack_ptr,as_word("x"),as_word("word(dynamic_code(\{ls},\{i}))"),as_word(zero)]
  let write = seq([rw(norm),strip(),arw([]),focus,get_fact("enc_code_update",[ls,i,ws],tac=arw([])),
    get_fact("enc_cursor_update",[ls,i,d,s],tac=sized),exs(out+next),
    take_star(),both([thm("enc_field_word")]),arw([thm("enc_update_length")]+star_rules())])
  yes.pre(tm(mid),enter).post(pack_join,write)
}

///|
fn pack_start() -> String {
  pack_state("\{width_i} < \{pack_len}")
}

///|
fn pack_end() -> String {
  pack_state("\{width_i} <= \{pack_len} && \{pack_len} <= i")
}

///|
fn pack_pass() -> Fragment raise {
  pack_bounds()
  let i = width_i
  let ls = width_ls
  let d = width_d
  let s = fast_slots
  let ws = code_words
  let n = pack_len
  let width = width_w
  let w = @words.thm
  let step = @basics.dest_list(@kernel.rand(std_ops("validate_and_assign_codes")[14])).to_array()
  let dec = pack_state("\{i} < \{n} && \{n}-i < \{rank}")
  let labs = "CONS(\{dec},labs)"
  let inside = "CONS(\{pack_join},CONS(\{dec},\{build_labels}))"
  let yes = pack_active().subst([(build_labels,inside)])
  let regs = pack_regs()
  regs[6] = "word(\{width})"
  let exact = "st(NIL,\{values(regs)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{pack_fact}) && \{pack_area}(h))"
  let enter = seq([rw([thm("st")]),gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),get_fact("enc_code_depth",[ls,i,d,"(allow : Bool)"],tac=arw([])),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))),val_words_tac()])
  let pass = seq([enter,arw([]),@int.asm_arith_tac])
  let skip = seq([enter,have("\{width} == 0",@int.asm_arith_tac),
    get_fact("enc_cursor_skip",[ls,i,d,s],tac=use_hypotheses()),get_fact("enc_code_skip",[ls,i,ws],tac=use_hypotheses()),
    @tactics.thenl(@tactics.conj_tac,@list.List([arw([]),@tactics.all_tac])),
    exs([ws,s,as_word(regs[6])]+pack_temps[1:].to_owned().map(as_word)),use_hypotheses()])
  let choose = guarded_if(yes,yes.skip(),exact,"word(\{width})",pass,skip)
  let start = join_state(pack_regs(),pack_fact,pack_area)
  let after = join_state(regs,pack_fact,pack_area).replace_all(old="vs == NIL",new="vs == \{values(["word("+width+")"])}")
  let load = fragment("pack_width",pack_vars,"rp",start,step[:3].to_owned(),after,labs,
    [seq([get_fact("enc_code_index",[ls,i,ws],tac=arw([])),arw([])])],rules=["enc_pack_read"]+@logic.step_rules)
  let branch = choose.pre(tm(after),seq([rw([thm("st"),@lists.thm("APPEND")]),strip(),arw([])]))
  let bump = seq([get_fact("enc_sub",["\{n}-\{i}","1"]),
    @tactics.pop_assum(t=>both([t])),get_fact("enc_sub",[rank,"1"]),
    have("4*SUC(\{i}) == 4*i+4 && \{n}-SUC(i) == \{n}-i-1",@int.asm_arith_tac),@logic.split_conjs(),
    exs(["SUC(\{i})",ws,s]),arw([@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD"))]),
    both([@equal.gsym(w("VAL_EQ"))]),val_words_tac(),@int.asm_arith_tac])
  let inc = fragment("pack_advance",pack_scope+"∀ i : Num, ∀ r : Num, ","rp",pack_join,step[4:].to_owned(),pack_end(),labs,
    [@int.arith_tac,bump,bump])
  let iter = load.subst([]).then_(branch).then_(inc.subst([])).hide(["i : Num"]+pack_names)
  let project = seq([strip(),arw([]),exs(["\{n}-\{i}"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([i,ws,s]+pack_temps.map(as_word)),arw([])])]))])
  let proof = iter.ranked("pack_loop","r","286",pack_start(),project,project)
  @logic.record("enc_std_packing",@bool.gen_all(proof.safe),kind="theorem")
  std_record_bound("std_packing",proof)
  proof
}
