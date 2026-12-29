// Safety of the run proposal. The two copies and the subsequent reads
// are word-aligned. Only the run count and the region bounds matter.

///|
let rle_args : Array[String] = ["base","nl","nd","scratch0"]

///|
let rle_req = "\{order_req} && 257 <= (nl : Num) && nl <= 286 && 1 <= (nd : Num) && nd <= 30"

///|
let rle_total = "((nl : Num)+(nd : Num))"

///|
let rle_saved = "LENGTH(\{std_scratch}) == 8192 && HD(scratch) == HD(\{std_scratch0})"

///|
fn rle_spec() -> FunctionSpec {
  let f = function_spec("rle_encode_lengths",rle_args,["base","word(nl)","word(nd)"],9,
    order_mem(std_scratch0),zero,frame,requires=rle_req)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ n : Num, ∃ scratch : \{word_list}, args == \{values(["word(n)"])} && n <= \{rle_total} && "+
    "\{rle_saved} && \{order_mem(std_scratch)}(h)"
  {..f,post}
}

///|
fn rle_array_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let split = [@wasm.thm("take"),@wasm.thm("drop"),thm("words_bytes"),thm("enc_serial"),l("APPEND"),
    a("MULT_CLAUSES"),arith("∀ n : Num, 4+n == SUC(SUC(SUC(SUC(n))))")]
  let _ = lemma("enc_word_slices","∀ n : Num, ∀ slots : \{word_list}, "+
    "take(4*n,words_bytes(slots)) == words_bytes(take(n,slots)) && drop(4*n,words_bytes(slots)) == words_bytes(drop(n,slots))",
    seq([@nums.induct_tac,@lists.list_induct_tac,arw(split)]))
  let _ = lemma("enc_take_hd","∀ n : Num, ∀ slots : \{word_list}, ∀ more : \{word_list}, "+
    "0 < n && n <= LENGTH(slots) → HD(APPEND(take(n,slots),more)) == HD(slots)",
    seq([@nums.induct_tac,@lists.list_induct_tac,rw([@wasm.thm("take"),l("HD"),l("LENGTH"),l("APPEND"),
      arith("!(0 < 0)"),arith("∀ n : Num, !(SUC(n) <= 0)")])]))
  let dst = "(j : Num)"
  let src = "(k : Num)"
  let n = "(n : Num)"
  let shifted = "enc_word_copy(\{fast_slots},\{dst},\{src},\{n})"
  def("enc_word_copy",shifted+" == APPEND(take(j,slots),APPEND(take(n,drop(k,take(j,slots))),drop(n,drop(j,slots))))")
  let space = "0 < n && k+n <= j && j+n <= LENGTH(slots)"
  let _ = lemma("enc_word_copy_size","∀ slots : \{word_list}, ∀ j : Num, ∀ k : Num, ∀ n : Num, "+space+" → "+
    "LENGTH(\{shifted}) == LENGTH(slots) && HD(\{shifted}) == HD(slots)",
    seq([strip(),have("0 < \{dst} && j <= LENGTH(\{fast_slots}) && \{n} <= j-\{src}",@int.asm_arith_tac),@logic.split_conjs(),
      asimp([thm("enc_word_copy"),l("LENGTH_APPEND"),thm("enc_take_hd"),thm("length_take"),thm("length_drop")]),@int.asm_arith_tac]))
  let args = ["(v : List[Value])","(l : List[Value])",order_base,"words_bytes(\{fast_slots})","(fp : \{rty})"]
  let op = at("st_memory_copy_within",args+[dst,src,n].map(i=>as_word("word(4*\{i})")))
  let regs = ["word_add(base,word(4*j))","word_add(base,word(4*k))","word(4*n)"]
  let _ = lemma("enc_word_move","∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ slots : \{word_list}, "+
    "∀ fp : \{rty}, ∀ j : Num, ∀ k : Num, ∀ n : Num, val(base)+32768 <= 4294967296 && LENGTH(slots) == 8192 && "+space+" → "+
    "sl_triple(st(APPEND(v,\{values(regs)}),l,\{region(order_mem(fast_slots))}),[Memory_copy],st(v,l,\{region(order_mem(shifted))}))",
    seq([strip(),@tactics.mp_tac(op),val_words_tac(),arw([thm("length_words_bytes"),thm("arr"),thm("enc_word_copy"),
      thm("words_bytes_append"),thm("enc_word_slices"),@class.thm("ETA_AX")]),calc(),
      @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,rw([])]))]))
}

///|
let rle_bounds = "val(\{order_base})+32768 <= 4294967296 && LENGTH(\{fast_slots}) == 8192"

///|
let rle_ptr = "word_add(\{order_base},word(6656+4*(i : Num)))"

///|
fn rle_moves() -> Unit raise {
  let w = @words.thm
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ slots : \{word_list}, ∀ fp : \{rty}, "
  let args = ["(v : List[Value])","(l : List[Value])",order_base,fast_slots,"(fp : \{rty})"]
  let i = "(i : Num)"
  let j = "(j : Num)"
  let pre = region(order_mem(fast_slots))
  for first in [true,false] {
    let addr = if first {"word_add(base,word(6656))"} else {"word_add(word_add(base,word(6656)),word_jshl(word(i),word(2)))"}
    let off = if first {"384"} else {"672"}
    let n = if first {i} else {j}
    let dst = if first {"1664"} else {"(1664+\{i})"}
    let reg = [addr,"word_add(base,word(\{if first {1536} else {2688}}))","word_jshl(word(\{n}),word(2))"]
    let hyp = " && 257 <= i && i <= 286"+(if first {""} else {" && 1 <= j && j <= 30"})
    let post = region(order_mem("enc_word_copy(\{fast_slots},\{dst},\{off},\{n})"))
    let use_ = at("enc_word_move",args+[dst,off,n])
    let _ = lemma(if first {"enc_run_literals"} else {"enc_run_distances"},vars+"∀ i : Num, "+(if first {""} else {"∀ j : Num, "})+
      rle_bounds+hyp+" → sl_triple(st(APPEND(v,\{values(reg)}),l,\{pre}),[Memory_copy],st(v,l,\{post}))",
      seq([strip(),@tactics.mp_tac(use_),@tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,
        seq([asimp([thm("enc_shl"),arith("2 < 32"),@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD")),
          arith("∀ n : Num, 4*(1664+n) == 6656+4*n")]),calc(),rw([])])]))]))
  }
  for first in [true,false] {
    let idx = if first {"1664+\{i}"} else {"1664+(\{i}+\{j})"}
    let ptr = if first {rle_ptr} else {"word_add(\{rle_ptr},word_jshl(word(j),word(2)))"}
    let post = values(["EL(\{idx},slots)"])
    let use_ = at("st_arr_load_offset",args+[as_word("word(\{idx})"),"0","0"])
    let _ = lemma(if first {"enc_run_read"} else {"enc_run_lookahead"},vars+"∀ i : Num, "+(if first {""} else {"∀ j : Num, "})+
      rle_bounds+" && "+(if first {"i"} else {"i+j"})+" < 316 → sl_triple(st(APPEND(v,\{values([ptr])}),l,\{pre}),"+
      "[Load(T_i32,NONE,0,0)],st(APPEND(v,\{post}),l,\{pre}))",
      seq([strip(),@tactics.mp_tac(use_),val_words_tac(),arw([@class.thm("ETA_AX"),@arith.thm("ADD_CLAUSES")]),calc(),
        asimp([thm("enc_shl"),arith("2 < 32"),@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD")),
          arith("∀ n : Num, 4*(1664+n) == 6656+4*n"),arith("∀ n : Num, ∀ k : Num, 6656+4*(n+k) == 6656+4*n+4*k")]),calc(),
        rw([@arith.thm("ADD_CLAUSES"),arith("∀ n : Num, 4*(1664+n) == 6656+4*n"),arith("∀ n : Num, ∀ k : Num, 6656+4*(n+k) == 6656+4*n+4*k")]),
        @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,rw([])]))]))
  }
}

///|
let rle_left = "(\{rle_total}-(i : Num))"

///|
let rle_width = "EL(1664+(i : Num),\{std_scratch})"

///|
let rle_count = "(c : Num)"

///|
let rle_temps : Array[Int] = [3,4,6,8,10,11]

///|
let rle_ghosts : Array[String] = ["i : Num","c : Num","scratch : \{word_list}"]+rle_temps.map(j=>"v\{j} : Word[32]")

///|
let rle_regs : Array[String] = ["base","word(nl)","word(nd)","v3","v4",rle_ptr,"v6","word(\{rle_left})","v8","word(c)","v10","v11"]

///|
let rle_facts = "\{rle_req} && \{rle_saved} && \{rle_count} <= (i : Num) && i < \{rle_total} && \{rle_left} == \{rank}"

///|
let rle_live = "\{rle_facts} && val(\{rle_width}) <= 15"

///|
let rle_vars : String = rle_args.map(x=>"∀ \{typed(x)}, ").join("")+"∀ fp : \{rty}, ∀ labs : List[\{sassn}], "

///|
let rle_loop_vars : String = rle_vars+"∀ r : Num, ∀ i : Num, ∀ c : Num, ∀ scratch : \{word_list}, ∀ v10 : Word[32], ∀ v11 : Word[32], "

///|
let rle_mem : String = order_mem(std_scratch)

///|
fn rle_current() -> Array[String] {
  let lc = rle_regs.copy()
  lc[3] = "word(j)"
  lc[4] = rle_width
  lc[6] = rle_width
  lc[8] = zero
  lc
}

///|
let rle_range = "1 <= (j : Num) && j <= \{rle_left}"

///|
fn rle_repeated(cond : String) -> String {
  state_lambda+"vs == NIL && (∃ j : Num, (\{rle_live}) && \{rle_range} && (\{cond}) && lc == \{values(rle_current())} && \{rle_mem}(h))"
}

///|
fn rle_same(active : Array[@kernel.Term],rp : String) -> Fragment raise {
  let ops = @basics.dest_list(@kernel.rand(active[0])).to_array()
  let j = "(j : Num)"
  let label = rle_repeated("\{rle_left}-j < z")
  let ready = rle_repeated("true")
  let stop = seq([exs([j]),arw([]),@int.asm_arith_tac])
  let check = seq([both([thm("wasm_bool_zero"),thm("val_uge"),arith("∀ a : Num, ∀ b : Num, (a >= b) == !(a < b)")]),val_words_tac(),both([])])
  let next = seq([check,exs(["\{j}+1"]),arw([@equal.gsym(@words.thm("WORD_ADD"))]),@int.asm_arith_tac])
  let look = seq([check,arw([]),@int.asm_arith_tac])
  let iter = fragment("std_same_body",rle_loop_vars+"∀ z : Num, ",rp,rle_repeated("\{rle_left}-j == z"),
    ops,ready,"CONS(\{label},labs)",[@int.arith_tac,stop,@int.arith_tac,stop,look,@int.arith_tac,stop,@int.arith_tac,next],
    rules=["enc_run_lookahead","enc_select"]+@logic.step_rules)
  let project = seq([strip(),arw([]),exs(["\{rle_left}-\{j}"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([j]),arw([]),@int.asm_arith_tac])]))])
  iter.ranked("std_same","z","316",ready,project,project)
}

///|
fn rle_piece() -> String {
  let lc = rle_current()
  lc[6] = "sym"
  lc[8] = "extra"
  state_lambda+"vs == NIL && (∃ j : Num, ∃ sym : Word[32], ∃ extra : Word[32], (\{rle_live}) && \{rle_range} && "+
    "val(sym) <= 18 && lc == \{values(lc)} && \{rle_mem}(h))"
}

///|
fn rle_propose(active : Array[@kernel.Term],rp : String) -> Fragment raise {
  let j = "(j : Num)"
  let narrow = seq([exs(["1"]),val_words_tac(),arw([]),@int.asm_arith_tac])
  let choice = seq([exs([j]),@tactics.repeat_tac(@class.cond_cases_tac),arw([]),val_words_tac(),@int.asm_arith_tac])
  let select = fragment("std_run_kind",rle_loop_vars,rp,rle_repeated("true"),active[1:].to_owned(),
    rle_piece(),"labs",[narrow,choice,choice],rules=["enc_select"]+@logic.step_rules)
  rle_same(active,rp).then_(select.subst([]))
}

///|
fn rle_state(cond : String) -> String {
  let facts = rle_facts.replace_all(old="i < \{rle_total} && \{rle_left} == \{rank}",new=cond)
  state_lambda+"vs == NIL && ("+rle_ghosts.map(x=>"∃ \{x}, ").join("")+
    "(\{facts}) && lc == \{values(rle_regs)} && \{rle_mem}(h))"
}

///|
let rle_dec : String = rle_state("i < \{rle_total} && \{rle_left} < \{rank}")

///|
fn rle_check(outer : Array[@kernel.Term],rp : String) -> Fragment raise {
  let active = @basics.dest_list(@basics.strip_comb(outer[18]).1.to_array()[1]).to_array()
  let labels = "CONS(\{rle_piece()},CONS(\{rle_dec},(labs : List[\{sassn}])))"
  let yes = rle_propose(active,rp).subst([("(labs : List[\{sassn}])",labels)])
  let lc = rle_current()
  lc[3] = "word(1)"
  let test_ = "word_or(wasm_bool(\{rle_width} == word(0)),wasm_bool(\{rle_width} == (v10 : Word[32])))"
  let exact = "st(NIL,\{values(lc)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{rle_live}) && \{rle_mem}(h))"
  let live = seq([rw([thm("st")]),strip(),arw([]),exs(["1"]),arw([]),@int.asm_arith_tac])
  let skip = seq([rw([thm("st")]),strip(),arw([]),exs(["1",rle_width,as_word(zero)]),arw([]),@int.asm_arith_tac])
  let branch = guarded_if(yes,yes.skip(),exact,test_,live,skip)
  let cut = join_state(lc,rle_live,rle_mem).replace_all(old="vs == NIL",new="vs == \{values([test_])}")
  let before = join_state(rle_regs,rle_facts,rle_mem)
  let regs = rle_regs.copy()
  regs[4] = rle_width
  let checked = join_state(regs,rle_live,rle_mem)
  let vars = rle_loop_vars+"∀ v3 : Word[32], ∀ v4 : Word[32], ∀ v6 : Word[32], ∀ v8 : Word[32], "
  let early = seq([return_value(),exs([values([zero])]),rw([]),exs(["0",std_scratch]),arw([]),@int.asm_arith_tac])
  let read = seq([arw([]),@int.asm_arith_tac])
  let ok = seq([both([thm("wasm_bool_zero"),thm("val_ugt")]),val_words_tac(),arw([]),@int.asm_arith_tac])
  let inspect = fragment("std_run_check",vars,rp,before,outer[:18].to_owned(),cut,"CONS(\{rle_dec},labs)",
    [read,early,ok],rules=["enc_run_read"]+@logic.step_rules,afters=[checked])
  let ready = branch.pre(tm(cut),seq([rw([thm("st"),@lists.thm("APPEND")]),strip(),arw([])]))
  inspect.subst([]).then_(ready)
}

///|
let rle_done : String = rle_state("i <= \{rle_total} && \{rle_total} <= i")

///|
let rle_start : String = rle_state("i < \{rle_total}")

///|
fn rle_advance(outer : Array[@kernel.Term],rp : String) -> Fragment raise {
  let i = "(i : Num)"
  let j = "(j : Num)"
  let w = @words.thm
  let ok = seq([calc(),val_words_tac(),arw([thm("enc_update_length")]),@int.asm_arith_tac])
  let step = seq([get_fact("enc_sub",[rle_left,j]),
    both([@equal.gsym(w("VAL_EQ"))]),val_words_tac(),both([]),
    get_fact("enc_sub",[rank,j]),get_fact("enc_shl",["2",j]),
    have("6656+4*(\{i}+\{j}) == 6656+4*i+4*j && \{rle_total}-(i+j) == \{rank}-j",@int.asm_arith_tac),@logic.split_conjs(),
    exs(["\{i}+\{j}","\{rle_count}+1"]),freq_witness(),
    arw([@equal.gsym(w("WORD_ADD_ASSOC")),@equal.gsym(w("WORD_ADD")),thm("enc_update_length")]),calc(),
    asimp([thm("enc_scratch_saved"),arith("∀ i : Num, 0 < i+336"),arith("∀ i : Num, 0 < i+768")]),
    arw([]),val_words_tac(),@int.asm_arith_tac])
  fragment("std_run_next",rle_loop_vars,rp,rle_piece(),outer[19:].to_owned(),rle_done,"CONS(\{rle_dec},labs)",
    [ok,ok,ok,@int.arith_tac,step,step])
}

///|
fn prove_rle(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  rle_array_rules()
  rle_moves()
  let rp = body_post("(\{f.post})")
  let ops = std_ops(f.name)
  let body = @basics.dest_list(@kernel.rand(ops[29])).to_array()
  let outer = rle_check(body,rp).then_(rle_advance(body,rp).subst([])).hide(rle_ghosts)
  let vals = ["(i : Num)",rle_count,std_scratch]+rle_temps.map(j=>as_word("v\{j}"))
  let rank = seq([strip(),arw([]),exs([rle_left]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs(vals),arw([]),@int.asm_arith_tac])]))])
  let run = outer.ranked("std_runs","r","316",rle_start,rank,rank)
  let begin = join_state(f.params+Array::make(9,zero),rle_req,order_mem(std_scratch0))
  let first = "enc_word_copy(\{std_scratch0},1664,384,(nl : Num))"
  let second = "enc_word_copy(\{first},1664+nl,672,(nd : Num))"
  let first_ok = get_fact("enc_word_copy_size",[std_scratch0,"1664","384","(nl : Num)"])
  let copied = seq([first_ok,get_fact("enc_word_copy_size",[first,"1664+(nl : Num)","672","(nd : Num)"]),
    exs(["0","0",second]),arw([@equal.gsym(@words.thm("WORD_ADD")),@arith.thm("SUB_0")]),calc(),arw([]),@int.asm_arith_tac])
  let init = fragment("std_run_copies",rle_vars,rp,begin,ops[:29].to_owned(),rle_start,"labs",
    [seq([first_ok,arw([])]),copied],rules=["enc_run_literals","enc_run_distances"]+@logic.step_rules)
  let done = fragment("std_run_end",rle_vars,rp,rle_done,ops[30:].to_owned(),rp,"labs",
    [seq([exs([rle_count,std_scratch]),arw([]),@int.asm_arith_tac])])
  let p = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let proof = init.subst([]).then_(run).then_(done.subst([])).pre(tm(p),seq([strip(),arw([@lists.thm("APPEND")])]))
  proposal_leaf(f,proof.subst([("(labs : List[\{sassn}])","[\{rp}]")]))
}
