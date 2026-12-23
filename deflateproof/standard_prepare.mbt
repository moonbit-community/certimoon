// The first 1152 words contain the permutation and the three validated
// alphabets. Only the next twenty words are writable here. An early
// return is allowed to leave a partially constructed header in them.

///|
let prep_args : Array[String] = ["base","nl","nd","nc","frontws","heads0"]

///|
let prep_bounds = "257 <= (nl : Num) && nl <= 286 && 1 <= (nd : Num) && nd <= 30 && 4 <= (nc : Num) && nc <= 19"

///|
let prep_room = "val(\{order_base})+4688 <= 4294967296 && LENGTH(\{freq_front}) == 1152"

///|
let prep_req = "\{prep_bounds} && \{prep_room} && LENGTH(\{fast_heads0}) == 20"

///|
let prep_sizes = "word(14+256*(((nl : Num)-257)+32*(((nd : Num)-1)+32*((nc : Num)-4))))"

///|
let prep_eob = "!((word_zx(EL(2560,words_bytes(\{freq_front}))) : Word[32]) == word(0))"

///|
fn prep_mem(slots : String) -> String {
  order_mem("APPEND(\{freq_front},\{slots})")
}

///|
fn prep_prefix(i : String,s : String) -> String {
  "enc_cl_prefix(\{freq_front},(nc : Num),\{prep_sizes},\{i},\{s})"
}

///|
fn prepare_spec() -> FunctionSpec {
  let f = function_spec("prepare_header",prep_args,["base","word(nl)","word(nd)","word(nc)"],2,
    prep_mem(fast_heads0),zero,frame,requires=prep_req)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ rc : Word[32], ∃ slots : \{word_list}, args == \{values(["rc"])} && LENGTH(slots) == 20 && \{prep_mem(fast_slots)}(h) && "+
    "(!(rc == word(0)) → rc == word(1) && \{prep_eob} && \{prep_prefix("19",fast_slots)})"
  {..f,post}
}

///|
fn prep_select(i : String) -> String {
  "(word_zx(EL(\{i}+16,words_bytes(\{freq_front}))) : Word[32])"
}

///|
fn prep_width(i : String) -> String {
  let sym = prep_select(i)
  "(word_zx(EL(val(word_jshl(\{sym},word(2)))+2816,words_bytes(\{freq_front}))) : Word[32])"
}

///|
fn prep_field(i : String) -> String {
  "word_or(word_jshl(\{prep_width(i)},word(8)),word(3))"
}

///|
fn prep_prefix_rules() -> Unit raise {
  let i = "(i : Num)"
  let k = "(k : Num)"
  let j = "(nc : Num)"
  let count = "(countw : Word[32])"
  let l = @lists.thm
  let add = @arith.thm("ADD_CLAUSES")
  let other = thm("el_list_update_other")
  let hit = thm("el_list_update")
  let entry = prep_field(i)
  let data = "list_update(\{fast_slots},\{i}+1,\{entry})"
  let prefix = (n : String,ws : String)=>"enc_cl_prefix(\{freq_front},\{j},\{count},\{n},\{ws})"
  def("enc_cl_prefix",prefix(i,fast_slots)+" == (EL(0,slots) == countw && "+
    "(∀ k : Num, k < i → (if k < nc {EL(k+1,slots) == \{prep_field(k)}} else {\{prep_width(k)} == word(0)})))",
    doc="The header starts with the packed alphabet counts. Each advertised width has a three-bit field, and omitted widths must vanish.")
  let unfold = thm("enc_cl_prefix")
  let vars = "∀ frontws : \{word_list}, ∀ nc : Num, ∀ countw : Word[32], ∀ i : Num, ∀ slots : \{word_list}, "
  let step = prefix(i,fast_slots)+" && LENGTH(slots) == 20 && i < 19 && "
  let _ = lemma("enc_cl_start",vars+"LENGTH(slots) == 20 → "+prefix("0","list_update(slots,0,countw)"),
    seq([strip(),asimp([unfold,hit,arith("0 < 20"),arith("∀ n : Num, !(n < 0)")])]))
  let previous = seq([have("\{k} < \{i}",@int.asm_arith_tac),
    @tactics.first_assum(t=>@tactics.match_mp_tac(t)),arw([])])
  let _ = lemma("enc_cl_write",vars+step+"i < nc → "+prefix("i+1",data),
    seq([rw([unfold]),strip(),asimp([other,arith("∀ n : Num, !(0 == n+1)")]),
      @class.asm_cases_tac(tm("\{k} == \{i}")),arw([]),
      @tactics.first(@list.List([
        solve(seq([have("\{i}+1 < 20",@int.asm_arith_tac),asimp([hit])])),
        seq([have("!(\{k}+1 == \{i}+1)",@int.asm_arith_tac),asimp([other]),previous])]))]))
  let _ = lemma("enc_cl_omit",vars+step+"!(i < nc) && \{prep_width(i)} == word(0) → "+prefix("i+1",fast_slots),
    seq([rw([unfold]),strip(),arw([]),@class.asm_cases_tac(tm("\{k} == \{i}")),arw([]),previous]))
  let _ = lemma("enc_cl_update","∀ frontws : \{word_list}, ∀ slots : \{word_list}, ∀ i : Num, ∀ x : Word[32], "+
    "list_update(APPEND(frontws,slots),i+LENGTH(frontws),x) == APPEND(frontws,list_update(slots,i,x))",
    seq([@lists.list_induct_tac,arw([l("APPEND"),l("LENGTH"),add,@wasm.thm("list_update")])]))
}

///|
fn prep_access() -> Unit raise {
  let w = @words.thm
  let l = @lists.thm
  let p = "(fp : \{rty})"
  let vs = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let j = "(j : Word[32])"
  let x = "(x : Word[32])"
  let i = "(i : Num)"
  let whole = "APPEND(\{freq_front},\{fast_slots})"
  let args = [vs,lc,order_base]
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ frontws : \{word_list}, ∀ slots : \{word_list}, ∀ fp : \{rty}, "
  let fact = prep_room+" && LENGTH(slots) == 20"
  let own = region(prep_mem(fast_slots))
  let limbs = [l("LENGTH_APPEND"),thm("length_words_bytes"),@class.thm("ETA_AX")]
  let read = at("st_load_byte_offset",args+["words_bytes(\{whole})",p,j,"0","(off : Num)"])
  let load = lemma("enc_prepare_load",vars+"∀ j : Word[32], ∀ off : Num, "+fact+" && val(j)+off < 4608 → "+
    "sl_triple(st(APPEND(v,\{values(["word_add(base,j)"])}),l,\{own}),[Load(T_i32,SOME((Tp_i8,U)),0,off)],"+
    "st(APPEND(v,\{values(["word_zx(EL(val(j)+off,words_bytes(frontws)))"])}),l,\{own}))",
    seq([strip(),@tactics.mp_tac(read),rw([@equal.gsym(thm("arr"))]),arw(limbs),calc(),
      have("val(\{j})+(off : Num) < 4688",@int.asm_arith_tac),
      arw([thm("words_bytes_append"),l("EL_APPEND"),thm("length_words_bytes")]),calc(),arw([])]))
  let fixed = @bool.ispecl(@list.List((args+[freq_front,fast_slots,p,as_word(zero),"2560"]).map(tm)),load)
  @logic.record("enc_prepare_eob",@bool.gen_all(@equal.conv_rule(@calc_num.num_reduce_conv,
    @simp.rewrite_rule(ths([w("WORD_ADD_0"),w("VAL_WORD_0"),@arith.thm("ADD_CLAUSES")]))(fixed))))
  for first in [false,true] {
    let idx = if first {"0"} else {i}
    let off = if first {"4608"} else {"4612"}
    let index = if first {"0"} else {"i+1"}
    let addr = if first {"base"} else {"word_add(base,word_jshl(word(i),word(2)))"}
    let out = region(prep_mem("list_update(slots,\{index},x)"))
    let write = at("st_arr_store_offset",args+[whole,p,as_word("word(\{idx})"),"0",off,x])
    let update = at("enc_cl_update",[freq_front,fast_slots,if first {"0"} else {"\{i}+1"},x])
    let small = if first {[]} else {[have("\{i} < 4294967296 && i+1153 < 1172",@int.asm_arith_tac),@logic.split_conjs()]}
    let _ = lemma(if first {"enc_prepare_sizes"} else {"enc_prepare_field"},vars+(if first {""} else {"∀ i : Num, "})+
      "∀ x : Word[32], "+fact+(if first {""} else {" && i < 19"})+" → "+
      "sl_triple(st(APPEND(v,\{values([addr,"x"])}),l,\{own}),[Store(T_i32,NONE,0,\{off})],st(v,l,\{out}))",
      seq([strip()]+small+[@tactics.mp_tac(write),@tactics.mp_tac(update),arw(limbs+[w("VAL_WORD"),w("DIMINDEX_32")]),calc(),
        @tactics.conv_tac(@words.word_reduce_conv),asimp([@arith.thm("MOD_LT"),w("WORD_ADD_0"),@arith.thm("ADD_ASSOC") |> @equal.gsym]),calc(),
        @tactics.disch_tac,arw([])]))
  }
  let _ = lemma("enc_cl_byte_addr","∀ x : Word[32], val(x) < 256 → val(word_jshl(x,word(2)))+2816 < 4608",
    seq([strip(),@tactics.mp_tac(@bool.ispec(tm(x),w("WORD_VAL"))),@tactics.disch_then(t=>@simp.once_rewrite_tac(ths([@equal.gsym(t)]))),
      rw([w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]),calc(),rw([w("WORD_SHL_WORD")]),calc(),val_words_tac(),@int.asm_arith_tac]))
}

///|
let prep_vars : String = prep_args.map(v=>"∀ \{typed(v)}, ").join("")+"∀ fp : \{rty}, ∀ labs : List[\{sassn}], "

///|
let prep_params : Array[String] = ["base","word(nl)","word(nd)","word(nc)"]

///|
fn prep_state(test_ : String, through? : String = "i") -> String {
  let prog = prep_prefix(through,fast_slots)
  state_lambda+"vs == NIL && (∃ i : Num, ∃ slots : \{word_list}, ∃ tmp : Word[32], "+
    "\{prep_req} && \{prep_eob} && LENGTH(slots) == 20 && (\{test_}) && \{prog} && "+
    "lc == \{values(prep_params+["word(i)","tmp"])} && \{prep_mem(fast_slots)}(h))"
}

///|
let prep_rules : Array[String] = ["enc_prepare_load","enc_prepare_eob","enc_prepare_sizes","enc_prepare_field"]+@logic.step_rules

///|
fn prep_iter(f : FunctionSpec) -> Fragment raise {
  let i = "(i : Num)"
  let j = "(i' : Num)"
  let next = "(slots' : \{word_list})"
  let w = @words.thm
  let test_ = seq([both([thm("wasm_bool_zero"),thm("val_ugt"),thm("val_ult"),@equal.gsym(w("WORD_ADD")),
    arith("∀ a : Num, ∀ b : Num, (a > b) == (b < a)")]),val_words_tac()])
  let byte = seq([val_words_tac(),arw([]),@int.asm_arith_tac])
  let lookup = seq([val_words_tac(),arw([]),@tactics.match_mp_tac(thm("enc_cl_byte_addr")),
    rw([thm("enc_byte_index")])])
  let push = seq([test_,exs([i,"list_update(\{fast_slots},\{i}+1,\{prep_field(i)})"]),
    asimp([thm("enc_update_length"),thm("enc_cl_write")])])
  let omit = seq([test_,exs([i,fast_slots]),asimp([thm("enc_cl_omit")])])
  let fail = seq([return_value(),exs([values([zero])]),rw([]),exs([as_word(zero),fast_slots]),arw([])])
  let step = seq([test_,exs(["\{j}+1",next]),arw([]),@int.asm_arith_tac])
  let done = seq([test_,have("\{j}+1 == 19",@int.asm_arith_tac),exs([next]),@tactics.pop_assum(t=>both([t])),arw([])])
  let finish = body_post("(\{f.post})")
  let ops = @basics.dest_list(@kernel.rand(std_ops(f.name)[25])).to_array()
  let loop_ = fragment("std_prepare_loop",prep_vars+"∀ r : Num, ",finish,prep_state("i < 19 && 19-i == r"),
    ops,prep_state("i == 19",through="19"),"CONS(\{prep_state("i < 19 && 19-i < r")},labs)",
    [byte,lookup,push,fail,omit,@int.arith_tac,step,done],rules=prep_rules,
    afters=[prep_state("i < 19 && 19-i == r",through="i+1")])
  let project = seq([strip(),arw([]),exs(["19-\{i}"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([i,fast_slots,as_word("tmp")]),arw([])])]))])
  loop_.ranked("std_prepare","r","19",prep_state("i < 19"),project,project)
}

///|
fn prove_prepare(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let loop_ = prep_iter(f)
  let ops = std_ops(f.name)
  let w = @words.thm
  let begin = join_state(prep_params+[zero,zero],prep_req,prep_mem(fast_heads0))
  let valid = join_state(prep_params+[zero,zero],prep_req+" && "+prep_eob,prep_mem(fast_heads0))
  let finish = body_post("(\{f.post})")
  let ret = seq([return_value(),exs([values([zero])]),rw([]),exs([fast_heads0]),arw([])])
  let ns = ["(nl : Num)","(nd : Num)","(nc : Num)"]
  let limits = ["257","1","4"]
  let enter = seq(ns.mapi((i,v)=>get_fact("enc_sub",[v,limits[i]]))+
    [get_fact("enc_header_packed",ns),exs(["0","list_update(\{fast_heads0},0,\{prep_sizes})"]),
      take_star(),arw([w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32"),thm("enc_update_length")]),calc(),
      asimp([thm("enc_cl_start")])])
  let init = fragment("std_prepare_entry",prep_vars,finish,begin,ops[:25].to_owned(),prep_state("i < 19"),"labs",
    [ret,enter],rules=prep_rules,afters=[valid])
  let done = fragment("std_prepare_done",prep_vars,finish,prep_state("i == 19",through="19"),ops[26:].to_owned(),finish,"labs",
    [seq([subst_vars(),exs([fast_slots]),arw([])])])
  let p = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let proof = init.subst([]).then_(loop_).then_(done.subst([])).pre(tm(p),seq([strip(),arw([@lists.thm("APPEND")])]))
  proposal_leaf(f,proof.subst([("(labs : List[\{sassn}])","[\{finish}]")]))
}

///|
/// Substitute the actual serialized permutation into the byte loads of
/// prepare_header. The field tape uses byte 0 of each packed CL entry.
fn prep_rfc_rules() -> Unit raise {
  let w = @words.thm
  let i = "(i : Num)"
  let j = "(j : Num)"
  let code = "EL(\{i},cl_order)"
  let all = lemma("enc_cl_order_range","ALL((x : Num) => x < 19,cl_order)",
    seq([rw([thm("cl_order"),@lists.thm("ALL")]),calc(),rw([])]))
  let _ = lemma("enc_cl_symbol","∀ i : Num, i < 19 → EL(i,cl_order) < 19",
    seq([@tactics.mp_tac(all),rw([@equal.gsym(@lists.thm("ALL_EL")),thm("rfc_table_sizes")]),strip(),
      @tactics.first_assum(t=>@tactics.match_mp_tac(t)),arw([])]))
  let _ = lemma("enc_cl_widen","∀ j : Num, j < 19 → (word_zx((word(j) : Word[8])) : Word[32]) == word(j)",
    seq([strip(),rw([@equal.gsym(w("VAL_EQ"))]),asimp([w("VAL_WORD_ZX"),w("DIMINDEX_8"),w("DIMINDEX_32"),arith("8 <= 32")]),
      rw([w("VAL_WORD"),w("DIMINDEX_8"),w("DIMINDEX_32")]),calc(),
      have("\{j} < 256 && j < 4294967296",@int.asm_arith_tac),@logic.split_conjs(),asimp([@arith.thm("MOD_LT")])]))
  let ws = "words_bytes(\{freq_front})"
  let width = "(word_zx(EL(4*\{code}+2816,\{ws})) : Word[32])"
  let _ = lemma("enc_cl_width_at","∀ frontws : \{word_list}, ∀ i : Num, enc_cl_ordered(frontws) && i < 19 → "+
    "\{prep_width(i)} == \{width}",
    seq([rw([thm("enc_cl_ordered")]),strip(),get_fact("enc_cl_symbol",[i]),get_fact("enc_cl_widen",[code]),
      asimp([thm("enc_shl"),arith("2 < 32")]),calc(),val_words_tac(),arw([])]))
  let _ = lemma("enc_prepare_rfc","∀ frontws : \{word_list}, ∀ slots : \{word_list}, ∀ nc : Num, ∀ countw : Word[32], "+
    "enc_cl_ordered(frontws) && enc_cl_prefix(frontws,nc,countw,19,slots) → EL(0,slots) == countw && "+
    "(∀ i : Num, i < 19 → (if i < nc { EL(i+1,slots) == word_or(word_jshl(\{width},word(8)),word(3)) } else { \{width} == word(0) }))",
    seq([rw([thm("enc_cl_prefix")]),strip(),arw([]),
      @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm(i),t))),asimp([thm("enc_cl_width_at")])]),kind="theorem")
}
