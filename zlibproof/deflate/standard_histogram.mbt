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
fn width_mem(h : String) -> String {
  stars(["arr(val(\{width_c}),\{h})",width_entry],frame)
}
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
