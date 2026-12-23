// Each outer iteration consumes one frequency and creates at most
// one leaf. The insertion loop may return any cursor in the queue.
// No ordering or weight invariant is needed for this safety contract.

///|
let leaf_n = "(size : Num)"

///|
let leaf_i = "(i : Num)"

///|
let leaf_e = "(e : Num)"

///|
let leaf_queue = "(queue : Word[32])"

///|
let leaf_freq = "(freq : Word[32])"

///|
let leaf_ptr = "word_add(\{leaf_freq},word(4*\{leaf_i}))"

///|
let leaf_weights = "(weights : \{word_list})"

///|
let leaf_args : Array[String] = ["freq","size","queue","scale","weights0","heads0"]

///|
let leaf_bounds = "0 < \{leaf_n} && size <= 286 && val(\{leaf_freq})+4*size <= 4294967296 && val(\{leaf_queue})+1144 <= 4294967296"

///|
fn leaf_mem(w : String,q : String) -> String {
  stars(["arr(val(\{leaf_freq}),\{w})","arr(val(\{leaf_queue}),\{q})"],frame)
}

///|
fn sort_spec() -> FunctionSpec {
  let before = leaf_mem("(weights0 : \{word_list})",fast_heads0)
  let cond = leaf_bounds+" && LENGTH(weights0) == size && LENGTH(heads0) == 286"
  let f = function_spec("sort_leaves",leaf_args,["freq","word(\{leaf_n})","queue","scale"],5,before,zero,frame,requires=cond)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ e : Num, ∃ weights : \{word_list}, ∃ slots : \{word_list}, args == \{values(["word(4*e)"])} && e <= \{leaf_n} && "+
    "LENGTH(weights) == size && LENGTH(slots) == 286 && \{leaf_mem(leaf_weights,fast_slots)}(h)"
  {..f,post}
}

///|
fn leaf_access() -> Unit raise {
  let v = "(v : List[Value])"
  let l = "(l : List[Value])"
  let w = @words.thm
  let mem = (ws : String)=>region(stars(["arr(val(\{leaf_freq}),\{ws})"],frame))
  for write in [false,true] {
    let op = if write {"Store"} else {"Load"}
    let key = if write {"store"} else {"load"}
    let data = if write {[as_word("data")]} else {[]}
    let stack = "APPEND(v,\{values([leaf_ptr]+data)})"
    let top = if write {"v"} else {"APPEND(v,\{values(["EL(i,weights)"])})"}
    let next = if write {"list_update(weights,i,data)"} else {leaf_weights}
    let step = at("st_arr_"+key+"_offset",[v,l,leaf_freq,leaf_weights,"(fp : \{rty})",as_word("word(\{leaf_i})"),"0","0"]+data)
    let _ = lemma("enc_leaf_"+key,"∀ v : List[Value], ∀ l : List[Value], ∀ freq : Word[32], ∀ weights : \{word_list}, "+
      "∀ fp : \{rty}, ∀ i : Num, "+(if write {"∀ data : Word[32], "} else {""})+
      "val(freq)+4*LENGTH(weights) <= 4294967296 && i < LENGTH(weights) → "+
      "sl_triple(st(\{stack},l,\{mem(leaf_weights)}),[\{op}(T_i32,NONE,0,0)],st(\{top},l,\{mem(next)}))",
      seq([strip(),@tactics.mp_tac(step),arw([@class.thm("ETA_AX"),w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]),calc(),
        have("\{leaf_i} < 4294967296",@int.asm_arith_tac),asimp([w("WORD_SHL_WORD"),@arith.thm("MOD_LT"),@arith.thm("ADD_CLAUSES")]),calc(),arw([])]))
  }
}

///|
let leaf_core = "\{leaf_bounds} && \{leaf_i} < size && size-i == \{rank} && \{leaf_e} <= i && LENGTH(\{leaf_weights}) == size"

///|
let leaf_facts = "\{leaf_core} && LENGTH(\{fast_slots}) == 286"

///|
let leaf_regs : Array[String] = [leaf_ptr,"word(\{leaf_n})",leaf_queue,as_word("scale"),"v4","v5","word(4*\{leaf_e})","word(\{leaf_i})","v8"]

///|
let leaf_mem0 : String = leaf_mem(leaf_weights,fast_slots)

///|
let leaf_temps : Array[Int] = [4,5,8]

///|
let leaf_ghosts : Array[String] = ["i : Num","e : Num","weights : \{word_list}","slots : \{word_list}"]+leaf_temps.map(j=>"v\{j} : Word[32]")

///|
let leaf_vars : String = ["freq","size","queue","scale"].map(v=>"∀ \{typed(v)}, ").join("")+
  "∀ r : Num, ∀ rp : \{sassn}, ∀ fp : \{rty}, ∀ labs : List[\{sassn}], "

///|
fn leaf_state(n : String,extra : String) -> String {
  let cond = leaf_facts.replace_all(old="size-i == \{rank}",new=extra).replace_all(old="\{leaf_i} < size",new=n)
  state_lambda+"vs == NIL && ("+leaf_ghosts.map(v=>"∃ \{v}, ").join("")+"lc == \{values(leaf_regs)} && (\{cond}) && \{leaf_mem0}(h))"
}

///|
fn leaf_join() -> String {
  let cond = leaf_facts.replace_all(old="\{leaf_e} <= i",new="\{leaf_e} <= i+1")
  state_lambda+"vs == NIL && ("+leaf_ghosts[1:].to_owned().map(v=>"∃ \{v}, ").join("")+
    "lc == \{values(leaf_regs)} && (\{cond}) && \{leaf_mem0}(h))"
}

///|
fn leaf_insert(active : Array[@kernel.Term]) -> Fragment raise {
  let lc = leaf_regs.copy()
  let scope = leaf_vars+"∀ i : Num, ∀ e : Num, ∀ weights : \{word_list}, ∀ v4 : Word[32], "
  let carried = region("(h : \{heap}) => (\{leaf_core}) && "+stars(["arr(val(\{leaf_freq}),\{leaf_weights})"],frame)+"(h)")
  let push = checked_fragment("enc_std_insert").subst(only_registers(lc)+[("(fp : \{rty})",carried)])
  lc[5] = "word(4*j)"
  let j = "(j : Num)"
  let before = state_lambda+"vs == NIL && (∃ j : Num, ∃ slots : \{word_list}, ∃ v8 : Word[32], "+
    "\{leaf_facts} && j < 286 && lc == \{values(lc)} && "+stars(["arr(val(\{leaf_queue}),\{fast_slots})","arr(val(\{leaf_freq}),\{leaf_weights})"],frame)+"(h))"
  let done = seq([exs(["\{leaf_e}+1",leaf_weights,"list_update(\{fast_slots},\{j},(v4 : Word[32]))"]),
    have("4*(\{leaf_e}+1) == 4*e+4",@int.asm_arith_tac),both(star_rules()),arw([@equal.gsym(@words.thm("WORD_ADD")),thm("enc_update_length")]),@int.asm_arith_tac])
  let place = fragment("std_place_leaf",scope,"rp",before,active[11:].to_owned(),leaf_join(),"labs",
    [seq([arw([]),@int.asm_arith_tac]),done],rules=["enc_queue_store"]+@logic.step_rules)
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let exit = seq([rw(norm),strip(),arw([]),exs(["(i' : Num)",fast_slots,as_word("tmp")]),arw(star_rules())])
  push.then_(place.pre(@logic.triple_l_terms(@kernel.concl(push.safe)).2,exit))
}

///|
let leaf_key = "EL(\{leaf_i},\{leaf_weights})"

///|
fn leaf_loaded() -> Array[String] {
  let lc = leaf_regs.copy()
  lc[4] = leaf_key
  lc
}

///|
let leaf_scope : String = leaf_vars+leaf_ghosts.map(v=>"∀ \{v}, ").join("")

///|
fn leaf_live(active : Array[@kernel.Term]) -> Fragment raise {
  let lc = leaf_loaded()
  let before = join_state(lc,leaf_facts,leaf_mem0)
  lc[4] = "key"
  let state = ()=>state_lambda+"vs == NIL && (∃ weights : \{word_list}, ∃ key : Word[32], "+
    "lc == \{values(lc)} && (\{leaf_facts}) && \{leaf_mem0}(h))"
  let scaled = state()
  lc[5] = "word(4*e)"
  let staged = state()
  let value = "word_jushr(word_add(\{leaf_key},word(1)),word(1))"
  let write = seq([exs(["list_update(\{leaf_weights},\{leaf_i},\{value})"]),arw([thm("enc_update_length")])])
  let keep = (ws : String)=>seq([exs([ws]),arw([])])
  let prefix = fragment("std_leaf_weight",leaf_scope,"rp",before,active[:10].to_owned(),staged,"labs",
    [write,keep(leaf_weights),keep("(weights' : \{word_list})")],
    rules=["enc_leaf_store"]+@logic.step_rules,afters=[scaled])
  let insert = leaf_insert(active).hide(["weights : \{word_list}","v4 : Word[32]"])
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let ready = seq([rw(norm),strip(),arw([]),exs([leaf_weights,as_word("key"),leaf_e,fast_slots,as_word("v8")]),
    both(star_rules()),arw([]),@int.asm_arith_tac])
  prefix.subst([]).then_(insert.pre(tm(staged),ready))
}

///|
fn leaf_body(outer : Array[@kernel.Term]) -> Fragment raise {
  let active = @basics.dest_list(@basics.strip_comb(outer[3]).1.to_array()[1]).to_array()
  let dec = leaf_state("i < size","size-i < r")
  let labs = "CONS(\{dec},labs)"
  let inside = "CONS(\{leaf_join()},CONS(\{dec},(labs : List[\{sassn}])))"
  let yes = leaf_live(active).subst([("(labs : List[\{sassn}])",inside)])
  let lc = leaf_loaded()
  let exact = "st(NIL,\{values(lc)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{leaf_facts}) && \{leaf_mem0}(h))"
  let enter = seq([rw([thm("st")]),strip(),arw([])])
  let skip = seq([enter,exs([leaf_e,leaf_weights,fast_slots,leaf_key,as_word("v5"),as_word("v8")]),arw([]),@int.asm_arith_tac])
  let choose = guarded_if(yes,yes.skip(),exact,leaf_key,enter,skip)
  let initial = join_state(leaf_regs,leaf_facts,leaf_mem0)
  let cut = join_state(lc,leaf_facts,leaf_mem0).replace_all(old="vs == NIL",new="vs == \{values([leaf_key])}")
  let test_ = fragment("std_leaf_load",leaf_scope,"rp",initial,outer[:3].to_owned(),cut,labs,
    [arw([])],rules=["enc_leaf_load"]+@logic.step_rules)
  let ready = choose.pre(tm(cut),seq([rw([thm("st"),@lists.thm("APPEND")]),strip(),arw([])]))
  let w = @words.thm
  let bump = seq([both([thm("wasm_bool_zero"),thm("val_ult"),@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD"))]),
    val_words_tac(),have("4*(\{leaf_i}+1) == 4*i+4",@int.asm_arith_tac),
    exs(["\{leaf_i}+1",leaf_e,leaf_weights,fast_slots]),arw([]),@int.asm_arith_tac])
  let advance = fragment("std_leaf_next",leaf_vars+"∀ i : Num, ","rp",leaf_join(),outer[4:].to_owned(),
    leaf_state("i <= size && size <= i","true"),labs,[@int.arith_tac,bump,bump])
  test_.subst([]).then_(ready).then_(advance.subst([])).hide(leaf_ghosts)
}

///|
fn prove_sort(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  leaf_access()
  let ops = std_ops(f.name)
  let outer = @basics.dest_list(@kernel.rand(ops[0])).to_array()
  let body = leaf_body(outer)
  let ready = leaf_state("i < size","true")
  let vals = [leaf_i,leaf_e,leaf_weights,fast_slots]+leaf_temps.map(j=>as_word("v\{j}"))
  let project = seq([strip(),arw([]),exs(["\{leaf_n}-\{leaf_i}"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs(vals),arw([])])]))])
  let run = body.ranked("std_leaves","r",leaf_n,ready,project,project)
  let finish = body_post("(\{f.post})")
  let end_ = fragment("std_leaves_end",leaf_vars,"rp",leaf_state("i <= size && size <= i","true"),ops[1:].to_owned(),
    finish,"labs",[seq([exs([leaf_e,leaf_weights,fast_slots]),arw([]),@int.asm_arith_tac])])
  let start = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let enter = seq([strip(),arw([@lists.thm("APPEND")]),exs(["0","0","(weights0 : \{word_list})",fast_heads0]+Array::make(3,as_word(zero))),
    calc(),arw([@words.thm("WORD_ADD_0"),@arith.thm("LE_REFL")])])
  let proof = run.then_(end_.subst([])).pre(tm(start),enter)
  proposal_leaf(f,proof.subst([("(labs : List[\{sassn}])","[\{finish}]")]))
}
