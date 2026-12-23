// The histogram is rebuilt from the proposed words. A prefix of i
// symbols determines every bin and the count of nonzero widths.

///|
let width_ls = "(ls : List[Num])"

///|
let width_d = "(d : Num)"

///|
let width_i = "(i : Num)"

///|
let width_c = "(counts : Word[32])"

///|
let width_w = "EL(\{width_i},\{width_ls})"

///|
let width_prefix = "widths_take(\{width_i},\{width_ls})"

///|
let width_bins = "(bins : \{word_list})"

///|
let width_zero = "REPLICATE(16,(word(0) : Word[32]))"

///|
let width_words = "MAP((x : Num) => (word(x) : Word[32]),\{width_ls})"

///|
fn width_hist(i : String,h : String) -> String {
  "enc_histogram(widths_take(\{i},\{width_ls}),\{width_d},\{h})"
}

///|
fn histogram_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let ls = width_ls
  let j = "(j : Num)"
  let w = "(w : Num)"
  let h = width_bins
  let d = width_d
  let vars = "∀ ls : List[Num], ∀ d : Num, ∀ bins : \{word_list}, "
  let _ = lemma("enc_width_image","∀ bins : \{word_list}, "+
    "MAP((x : Num) => (word(x) : Word[32]),MAP(val,bins)) == bins && ALL((x : Num) => x < 4294967296,MAP(val,bins))",
    seq([@lists.list_induct_tac,arw([l("MAP"),l("ALL"),@words.thm("WORD_VAL")]),@logic.split_conjs(),arw([]),
      @tactics.mp_tac(@bool.ispec(tm(as_word("h")),@words.thm("VAL_BOUND"))),rw([@words.thm("DIMINDEX_32")]),calc(),rw([])]))
  let _ = lemma("enc_width_read","∀ ls : List[Num], ∀ i : Num, "+
    "ALL((x : Num) => x < 4294967296,ls) && i < LENGTH(ls) → EL(i,ls) < 4294967296",
    seq([rw([@equal.gsym(l("ALL_EL"))]),strip(),@tactics.first_assum(@tactics.match_mp_tac),arw([])]))
  let _ = lemma("enc_width_end","∀ ls : List[Num], widths_take(LENGTH(ls),ls) == ls",
    seq([@lists.list_induct_tac,arw([thm("widths_take"),l("LENGTH"),l("HD"),l("TL")])]))
  let _ = lemma("enc_hist_used","∀ ls : List[Num], ∀ w : Num, "+
    "enc_used(APPEND(ls,[w])) == enc_used(ls)+(if w == 0 {0} else {1})",
    seq([gen(),@class.asm_cases_tac(tm("\{w} == 0")),arw([thm("enc_used"),l("FILTER_APPEND"),l("FILTER"),
      l("LENGTH_APPEND"),l("LENGTH"),arith("SUC(0) == 1")])]))
  let _ = lemma("enc_used_bound","∀ ls : List[Num], enc_used(ls) <= LENGTH(ls)",
    seq([rw([thm("enc_used")]),@lists.list_induct_tac,rw([l("FILTER"),l("LENGTH"),a("LE_REFL")]),
      @class.cond_cases_tac,rw([l("LENGTH")]),@int.asm_arith_tac]))
  let _ = lemma("enc_width_zero_bin","∀ n : Num, ∀ j : Num, j < n → EL(j,REPLICATE(n,(word(0) : Word[32]))) == word(0)",
    seq([@nums.induct_tac,@nums.induct_tac,rw([l("REPLICATE"),l("EL"),l("TL"),l("HD"),a("LT_SUC"),arith("∀ i : Num, !(i < 0)")]),
      @tactics.first_assum(t=>@tactics.match_accept_tac(t))]))
  def("enc_histogram","enc_histogram(\{ls},\{d},\{h}) == (ALL((x : Num) => x <= d,ls) && "+
    "LENGTH(bins) == 16 && (∀ j : Num, j < 16 → EL(j,bins) == word(count(ls,j))))")
  let _ = lemma("enc_hist_initial","∀ ls : List[Num], ∀ d : Num, "+width_hist("0",width_zero)+" && enc_used(widths_take(0,ls)) == 0",
    seq([rw([thm("enc_histogram"),thm("widths_take"),thm("enc_used"),l("LENGTH_REPLICATE"),l("FILTER"),l("LENGTH"),
      l("ALL"),thm("count")]),strip(),asimp([thm("enc_width_zero_bin")]),@class.cond_cases_tac,rw([])]))
  let _ = lemma("enc_hist_info",vars+"enc_histogram(ls,d,bins) → LENGTH(bins) == 16 && "+
    "ALL((x : Num) => x <= d,ls) && (∀ j : Num, j < 16 → EL(j,bins) == word(count(ls,j)))",
    seq([rw([thm("enc_histogram")]),strip(),arw([]),@tactics.first_assum(@tactics.match_mp_tac),arw([])]))
  let _ = lemma("enc_hist_skip",vars+"enc_histogram(ls,d,bins) → enc_histogram(APPEND(ls,[0]),d,bins)",
    rw([thm("enc_histogram"),l("ALL_APPEND"),l("ALL"),thm("enc_hist_snoc"),a("LE_0"),a("ADD_CLAUSES"),
      arith("∀ j : Num, !(!(j == 0) && 0 == j)")]))
  let incr = "list_update(\{h},\{w},word(count(\{ls},\{w})+1))"
  let _ = lemma("enc_hist_add",vars+"∀ w : Num, enc_histogram(ls,d,bins) && 0 < w && w <= d && d <= 15 → "+
    "enc_histogram(APPEND(ls,[w]),d,\{incr})",
    seq([rw([thm("enc_histogram"),l("ALL_APPEND"),l("ALL"),thm("enc_hist_snoc"),thm("enc_update_length")]),strip(),arw([]),
      have("\{w} < LENGTH(\{h}) && !(\{w} == 0)",@int.asm_arith_tac),@logic.split_conjs(),@class.asm_cases_tac(tm("\{j} == \{w}")),
      have("!(\{j} == \{w}) → !(\{w} == j)",@int.asm_arith_tac),
      asimp([thm("el_list_update"),thm("el_list_update_other"),a("ADD_CLAUSES")]),@tactics.try_tac(@class.cond_cases_tac),
      arw([a("ADD_CLAUSES")]),@int.asm_arith_tac]))
  let _ = lemma("enc_hist_advance","∀ ls : List[Num], ∀ i : Num, i < LENGTH(ls) → "+
    "enc_used(widths_take(SUC(i),ls)) == enc_used(\{width_prefix})+(if \{width_w} == 0 {0} else {1})",
    seq([strip(),asimp([thm("enc_width_prefix"),thm("enc_hist_used")])]))
}

///|
let width_entry = "arr(val(\{merge_lens}),\{width_words})"

///|
let width_limit : String = "enc_depth(\{width_d}) && 0 < d && 0 < LENGTH(\{width_ls}) && LENGTH(ls) <= 286 && ALL((x : Num) => x < 4294967296,ls) && d <= 15 && "+
  "val(\{merge_lens})+4*LENGTH(ls) <= 4294967296 && val(\{width_c})+128 <= 4294967296"

///|
let width_scope : String = "∀ lens : Word[32], ∀ ls : List[Num], ∀ d : Num, ∀ allow : Bool, ∀ counts : Word[32], "+
  "∀ fp : \{rty}, ∀ labs : List[\{sassn}], "

///|
let width_params : Array[String] = [merge_lens,"word(LENGTH(\{width_ls}))","word(\{width_d})","wasm_bool((allow : Bool))",width_c]

///|
fn width_mem(h : String) -> String {
  stars(["arr(val(\{width_c}),\{h})",width_entry],frame)
}

///|
let width_error : String = state_lambda+"vs == \{values([zero])} && (∃ bins : \{word_list}, LENGTH(bins) == 16 && \{width_mem(width_bins)}(h))"

///|
fn histogram_access() -> Unit raise {
  let w = @words.thm
  let c = width_c
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ counts : Word[32], ∀ lens : Word[32], "+
    "∀ ls : List[Num], ∀ bins : \{word_list}, ∀ fp : \{rty}, "
  let frame_ = region(stars([width_entry],frame))
  let fill = @equal.beta_rule(at("st_memory_fill_nonempty",[c,as_word(zero),as_word("word(64)"),v,lc,"words_bytes(\{width_bins})",frame_]))
  let mem = region(width_mem(width_bins))
  let _ = lemma("enc_hist_clear",vars+"LENGTH(bins) == 16 && val(counts)+128 <= 4294967296 → "+
    "sl_triple(st(APPEND(v,\{values(["counts",zero,"word(64)"])}),l,\{mem}),[Memory_fill],st(v,l,\{region(width_mem(width_zero))}))",
    seq([strip(),@tactics.mp_tac(fill),have("val(\{c})+64 <= 4294967296",@int.asm_arith_tac),
      arw([thm("length_words_bytes"),w("word_zx"),w("VAL_WORD_0"),@class.thm("ETA_AX")]),
      val_words_tac(),calc(),arw([thm("arr"),thm("enc_zero_heads")]+star_rules()),calc(),rw(star_rules())]))
  let i = width_i
  let keep = region(stars(["arr(val(\{c}),\{width_bins})"],frame))
  let load = @equal.beta_rule(at("st_arr_load_offset",[v,lc,merge_lens,width_words,keep,as_word("word(\{i})"),"0","0"]))
  let addr = "word_add(lens,word_jshl(word(i),word(2)))"
  let _ = lemma("enc_hist_read",vars+"∀ i : Num, i < LENGTH(ls) && val(lens)+4*LENGTH(ls) <= 4294967296 → "+
    "sl_triple(st(APPEND(v,\{values([addr])}),l,\{mem}),[Load(T_i32,NONE,0,0)],st(APPEND(v,\{values(["word("+width_w+")"])}),l,\{mem}))",
    seq([strip(),@tactics.mp_tac(load),val_words_tac(),arw([@class.thm("ETA_AX"),@lists.thm("LENGTH_MAP")]+star_rules()),
      calc(),asimp([@lists.thm("EL_MAP"),@arith.thm("ADD_CLAUSES")]+star_rules())]))
}

///|
fn hist_regs(i : String) -> Array[String] {
  width_params+["word(\{i})","v6","v7","word(enc_used(widths_take(\{i},\{width_ls})))"]+Array::make(4,zero)
}

///|
fn hist_state(test_ : String,last? : Bool = false) -> String {
  let i = width_i
  let cond = if last {"i == LENGTH(ls)"} else {"i < LENGTH(ls)"}
  let facts = "\{width_limit} && \{cond} && (\{test_}) && LENGTH(bins) == 16 && \{width_hist(i,width_bins)}"
  state_lambda+"vs == NIL && (∃ i : Num, ∃ bins : \{word_list}, ∃ v6 : Word[32], ∃ v7 : Word[32], "+
    "lc == \{values(hist_regs(i))} && (\{facts}) && \{width_mem(width_bins)}(h))"
}

///|
fn hist_join(active : Bool) -> String {
  let i = width_i
  let k = if active {i} else {"SUC(\{i})"}
  let regs = hist_regs(k)
  regs[5] = "word(\{i})"
  regs[6] = "word(\{width_w})"
  let fact = "\{width_limit} && i < LENGTH(ls) && LENGTH(ls)-i == \{rank} && "+
    "LENGTH(bins) == 16 && \{width_hist(k,width_bins)} && \{width_w} <= \{width_d}"
  state_lambda+"vs == NIL && (∃ i : Num, ∃ bins : \{word_list}, ∃ v7 : Word[32], "+
    "lc == \{values(regs)} && (\{fact}) && \{width_mem(width_bins)}(h))"
}

///|
fn histogram_pass() -> Fragment raise {
  let f = "validate_and_assign_codes"
  let ops = std_ops(f)
  let body = @basics.dest_list(@kernel.rand(ops[4])).to_array()
  let i = width_i
  let ls = width_ls
  let d = width_d
  let b = width_bins
  let w = @words.thm
  let at_ = "LENGTH(ls)-i == \{rank}"
  let ready = hist_state("true")
  let read = get_fact("enc_width_read",[ls,i],tac=arw([]))
  let bail = seq([return_value(),exs([b]),arw([])])
  let good = seq([read,exs([i,b]),both([thm("wasm_bool_zero"),thm("val_ugt")]),val_words_tac(),arw([]),@int.asm_arith_tac])
  let step = seq([both([thm("wasm_bool_zero"),@equal.gsym(w("VAL_EQ")),thm("val_ult"),@equal.gsym(w("WORD_ADD"))]),
    val_words_tac(),arw([]),@int.asm_arith_tac])
  let k = "(i' : Num)"
  let h = "(bins' : \{word_list})"
  let pref = "widths_take(\{k},\{ls})"
  let sym = "EL(\{k},\{ls})"
  let add = "list_update(\{h},\{sym},word(count(\{pref},\{sym})+1))"
  let before = seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))),val_words_tac(),
    get_fact("enc_hist_advance",[ls,k]),get_fact("enc_hist_info",[pref,d,h],tac=arw([]))])
  let up = seq([before,have("0 < \{sym} && \{sym} < 16",@int.asm_arith_tac),@logic.split_conjs(),
    get_fact("enc_hist_add",[pref,d,h,sym],tac=seq([arw([]),@int.asm_arith_tac])),
    exs([k,add]),take_star(),val_words_tac(),calc(),asimp([thm("enc_width_prefix"),thm("enc_update_length"),@equal.gsym(w("WORD_ADD")),@arith.thm("ADD_CLAUSES")]),arw([])])
  let skip = seq([before,have("\{sym} == 0",@int.asm_arith_tac),
    @tactics.try_tac(@tactics.undisch_then(tm("0 == \{sym}"),_=>@tactics.all_tac)),get_fact("enc_hist_skip",[pref,d,h],tac=arw([])),exs([k,h]),
    asimp([thm("enc_width_prefix"),@arith.thm("ADD_CLAUSES")]),arw([])])
  let n = "(i'' : Num)"
  let after = "(bins'' : \{word_list})"
  let next = seq([both([thm("wasm_bool_zero"),thm("val_ult"),@equal.gsym(w("WORD_ADD")),arith("∀ n : Num, n+1 == SUC(n)")]),val_words_tac()])
  let back = seq([exs(["SUC(\{n})",after]),next,arw([]),@int.asm_arith_tac])
  let exit = seq([exs([after]),next,have("SUC(\{n}) == LENGTH(\{ls})",@int.asm_arith_tac),
    @tactics.pop_assum(t=>both([t])),arw([])])
  let checks = [bail,good,seq([calc(),step]),seq([calc(),step]),up,skip,@int.arith_tac,back,exit]
  let iter = fragment("hist_pass",width_scope+"∀ r : Num, ",width_error,hist_state(at_),body,hist_state("true",last=true),
    "CONS(\{hist_state("LENGTH(ls)-i < "+rank)},labs)",checks,rules=["enc_hist_read"]+@logic.step_rules,
    afters=[hist_join(true),hist_join(false)])
  let project = seq([strip(),arw([]),exs(["LENGTH(\{ls})-\{i}"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs([i,b,as_word("v6"),as_word("v7")]),arw([])])]))])
  let scan = iter.ranked("hist_scan","r","286",ready,project,project)
  let start = join_state(width_params+Array::make(8,zero),width_limit+" && LENGTH(\{b}) == 16",width_mem(b))
  let init = seq([exs(["0",width_zero]),arw([thm("enc_hist_initial"),@lists.thm("LENGTH_REPLICATE")])])
  let begin = fragment("hist_init",width_scope+"∀ bins : \{word_list}, ",width_error,start,ops[:4].to_owned(),ready,"labs",
    [init],rules=["enc_hist_clear"]+@logic.step_rules)
  let proof = begin.subst([]).then_(scan.subst([]))
  @logic.record("enc_std_histogram",@bool.gen_all(proof.safe),kind="theorem")
  std_record_bound("std_histogram",proof)
  proof
}
