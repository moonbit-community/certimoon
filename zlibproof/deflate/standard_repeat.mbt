// validate_runs compares each expanded value with the low byte of the
// assigned table. The address calculation switches tables at LENGTH(ll),
// including when one repetition straddles the two alphabets.

///|
let repeat_parts : Array[String] = [
  "arr(val(\{order_base})+1536,\{tariff_ll})",
  "arr(val(\{order_base})+2688,\{tariff_dl})",
]

///|
let repeat_mem : String = stars(repeat_parts,frame)

///|
let repeat_tree : String = "val(\{order_base})+32768 <= 4294967296 && LENGTH(\{alpha_ll}) <= 286 && LENGTH(\{alpha_dl}) <= 30 && "+
  "enc_shape(ll,15,false) && enc_shape(dl,15,true)"

///|
let repeat_ls = "APPEND(\{alpha_ll},\{alpha_dl})"

///|
let repeat_size = "LENGTH(\{alpha_ll})+LENGTH(\{alpha_dl})"

///|
let repeat_scope = "∀ base : Word[32], ∀ ll : List[Num], ∀ dl : List[Num], ∀ fp : \{rty}, "

///|
let repeat_j = "(j : Num)"

///|
let repeat_k = "(k : Num)"

///|
let repeat_len = "(span : Num)"

///|
let repeat_x = "(prev : Num)"

///|
fn repeat_same(k : String) -> String {
  "enc_repeated(\{width_ls},\{repeat_j},\{k},\{repeat_x})"
}

///|
fn repeat_rules() -> Unit raise {
  let l = @lists.thm
  let j = repeat_j
  let k = repeat_k
  let ls = width_ls
  let x = repeat_x
  let vars = "∀ ls : List[Num], ∀ j : Num, ∀ k : Num, ∀ prev : Num, "
  def("enc_repeated",repeat_same(k)+" == (widths_take(j+k,ls) == APPEND(widths_take(j,ls),REPLICATE(k,prev)))")
  let _ = lemma("enc_repeat_zero","∀ ls : List[Num], ∀ j : Num, ∀ prev : Num, "+repeat_same("0"),
    rw([thm("enc_repeated"),l("REPLICATE"),l("APPEND_NIL"),@arith.thm("ADD_CLAUSES")]))
  let _ = lemma("enc_repeat_more",vars+repeat_same(k)+" && j+k < LENGTH(ls) && EL(j+k,ls) == prev → "+repeat_same("k+1"),
    seq([rw([thm("enc_repeated")]),strip(),get_fact("enc_width_prefix",["\{j}+\{k}",ls]),
      @tactics.mp_tac(at("replicate_shift",[k,x,"(NIL : List[Num])"])),
      rw([l("APPEND_NIL")]),@tactics.disch_tac,
      arw([arith("∀ i : Num, ∀ j : Num, i+(j+1) == SUC(i+j)"),@equal.gsym(l("APPEND_ASSOC")),
        arith("∀ i : Num, i+1 == SUC(i)")])]))
  let _ = lemma("enc_repeat_width",repeat_scope.replace_all(old="∀ fp : \{rty}, ",new="")+"∀ j : Num, "+
    repeat_tree+" && j < \{repeat_size} → EL(j,\{repeat_ls}) <= 15",
    seq([strip(),rw([l("EL_APPEND")]),@class.cond_cases_tac,
      @tactics.first(@list.List([false,true].map(dist=>{
        let ls = if dist {alpha_dl} else {alpha_ll}
        let idx = if dist {"\{j}-LENGTH(\{alpha_ll})"} else {j}
        solve(seq([get_fact("enc_code_depth",[ls,idx,"15","(\{dist} : Bool)"],tac=seq([arw([]),@int.asm_arith_tac])),arw([])]))
      })))]))
}

///|
fn repeat_read() -> Unit raise {
  let j = repeat_j
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let w = @words.thm
  let n = "LENGTH(\{alpha_ll})"
  let test_ = "wasm_bool(word_ugt((word(\{n}) : Word[32]),word(\{j}))) == word(0)"
  let p = "word_add(word_jshl(word(\{j}),word(2)),word(1536))"
  let q = "word_add(word_jshl(word_sub(word(\{j}),word(\{n})),word(2)),word(2688))"
  let addr = "word_add((if \{test_} {\{q}} else {\{p}}),\{order_base})"
  let data = region(repeat_mem)
  let cases = [false,true].map(dist=>{
    let ls = if dist {alpha_dl} else {alpha_ll}
    let ws = if dist {tariff_dl} else {tariff_ll}
    let idx = if dist {"\{j}-\{n}"} else {j}
    let ptr = "word_add("+(if dist {q} else {p})+",\{order_base})"
    let start = "val(\{order_base})+"+(if dist {"2688"} else {"1536"})
    let fr = region("star(\{repeat_parts[if dist {0} else {1}]},\{frame})")
    let load = at("enc_index_width",[v,lc,start,fr,ptr,"0",idx,ws])
    let sub = if dist {get_fact("enc_sub",[j,n])} else {@tactics.all_tac}
    let simp = [@equal.gsym(w("WORD_ADD")),w("WORD_ADD_SYM"),@class.thm("ETA_AX")]+star_rules()
    let off = "4*(\{idx})+"+(if dist {"2688"} else {"1536"})
    seq([get_fact("enc_field_access",[ls,"15","(\{dist} : Bool)",ws,idx],
        tac=seq([arw([thm("enc_book_size")]),@int.asm_arith_tac])),
      @tactics.mp_tac(@equal.conv_rule(beta(),load)),
      @tactics.thenl(@tactics.ants_tac,@list.List([seq([sub,get_fact("enc_shl",["2",idx]),
        get_fact("enc_dest",[order_base,off]),arw([thm("enc_book_size"),@equal.gsym(w("WORD_ADD"))]),calc(),
        @tactics.try_tac(@simp.once_rewrite_tac(ths([w("WORD_ADD_SYM")]))),arw([]),@int.asm_arith_tac]),arw(simp)]))])
  })
  let _ = lemma("enc_repeat_read","∀ v : List[Value], ∀ l : List[Value], "+repeat_scope+"∀ j : Num, "+
    repeat_tree+" && j < \{repeat_size} → sl_triple(st(APPEND(v,\{values([addr])}),l,\{data}),"+
    "[Load(T_i32,SOME((Tp_i8,U)),0,0)],st(APPEND(v,\{values(["word(EL(j,"+repeat_ls+"))"])}),l,\{data}))",
    seq([strip(),rw([thm("wasm_bool_zero"),thm("val_ugt"),@lists.thm("EL_APPEND"),
      arith("∀ a : Num, ∀ b : Num, (a > b) == (b < a)")]),val_words_tac(),
      @tactics.thenl(@class.asm_cases_tac(tm("\{j} < \{n}")),@list.List(cases.map(t=>seq([arw([]),t]))))]))
}

///|
fn repeat_ops() -> Array[@kernel.Term] raise {
  @basics.dest_list(@kernel.rand(std_ops("validate_runs")[6])).to_array()
}

///|
fn repeat_pass() -> Fragment raise {
  let k = repeat_k
  let j = repeat_j
  let span = repeat_len
  let x = repeat_x
  let lc = Array::makei(16,i=>"v\{i}")
  lc[0]="base"
  lc[1]="word(LENGTH(\{alpha_ll}))"
  lc[2]="word(LENGTH(\{alpha_dl}))"
  lc[13]="word(\{x})"
  let vars = "∀ base : Word[32], ∀ ll : List[Num], ∀ dl : List[Num], ∀ j : Num, ∀ span : Num, ∀ prev : Num, "+fast_regs(lc)
  let regs = (i : String)=>{
    let a = lc.copy()
    a[6]="word(\{j}+(\{i}))"
    a[9]="word(\{span}-(\{i}))"
    a
  }
  let base = "\{repeat_tree} && \{x} <= 15 && \{j}+\{span} <= \{repeat_size}"
  let same = (i : String)=>repeat_same(i).replace_all(old=width_ls,new=repeat_ls)
  let at_ = (test_ : String)=>join_state(regs(k),"\{base} && \{k} < \{span} && \{same(k)} && (\{test_})",repeat_mem)
    .replace_all(old=state_lambda,new=state_lambda+"∃ k : Num, ")
  let err = state_lambda+"vs == \{values([zero])} && \{repeat_mem}(h)"
  let finish = join_state(regs(span),"\{base} && \{same(span)}",repeat_mem)
  let ops = repeat_ops()
  let outer = ops[48]
  let body = @basics.dest_list(@kernel.rand(outer)).to_array()
  let w = @words.thm
  let n = "\{j}+\{k}"
  let rem = "\{span}-\{k}"
  let checked = seq([get_fact("enc_repeat_width",[order_base,alpha_ll,alpha_dl,n],tac=seq([arw([]),@int.asm_arith_tac])),
    both([thm("wasm_bool_zero"),@equal.gsym(w("WORD_ADD")),@equal.gsym(w("VAL_EQ"))]),
    val_words_tac(),get_fact("enc_repeat_more",[repeat_ls,j,k,x],tac=seq([arw([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac]))])
  let advance = seq([@tactics.undisch_then(tm("\{rem} == (z : Num)"),t=>both([@equal.gsym(t)])),get_fact("enc_sub",[rem,"1"]),@tactics.pop_assum(t=>both([t])),@tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))),val_words_tac(),rw([@equal.gsym(w("WORD_ADD"))])])
  let back = seq([exs(["(NIL : List[Value])","(NIL : List[Value])"]),rw([@lists.thm("APPEND")]),advance,exs(["\{k}+1"]),arw([arith("∀ j : Num, ∀ k : Num, j+k+1 == j+(k+1)"),
    arith("∀ n : Num, ∀ i : Num, n-i-1 == n-(i+1)")]),@int.asm_arith_tac])
  let done = seq([advance,have("\{k}+1 == \{span}",@int.asm_arith_tac),@tactics.pop_assum(t=>both([@equal.gsym(t)])),arw([arith("∀ j : Num, ∀ k : Num, j+k+1 == j+(k+1)"),
    arith("∀ n : Num, ∀ i : Num, n-i-1 == n-(i+1)")]),@int.asm_arith_tac])
  let first = "\{base} && \{k} < \{span} && \{same(k)} && \{rem} == z"
  let mid = join_state(regs(k),first+" && "+same("k+1"),repeat_mem)
  let iter = fragment("repeat_step",vars+"∀ z : Num, ∀ k : Num, ",err,join_state(regs(k),first,repeat_mem),body,finish,"CONS(\{at_("\{rem} < z")},labs)",
    [@int.asm_arith_tac,return_value(),seq([checked,arw([])]),@int.arith_tac,back,done],afters=[mid],
    rules=["enc_repeat_read","enc_select"]+@logic.step_rules).subst([]).hide(["k : Num"])
  let project = seq([strip(),arw([]),exs([rem]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([k]),arw([])])]))])
  let proof = iter.ranked("repeat_loop","z","316",at_("true"),project,project)
  @logic.record("enc_std_repeat",@bool.gen_all(proof.safe),kind="theorem")
  std_record_bound("std_repeat",proof)
  proof
}
