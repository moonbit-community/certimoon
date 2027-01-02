// The queue occupies two adjacent 576-word regions. Node indices are in
// words in the proof and byte offsets in the binary. A proposed parent
// pointer can be unaligned, so its checked lookup uses a byte slice.

///|
let merge_base = "(queue : Word[32])"
///|
let merge_lens = "(lens : Word[32])"
///|
let merge_size = "(size : Num)"
///|
fn merge_regions(q : String,w : String) -> String {
  stars(["arr(val(\{merge_base}),\{q})","arr(val(\{merge_lens}),\{w})"],frame)
}
///|
fn merge_unaligned() -> Unit raise {
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let k = "(k : Word[32])"
  let old = "(old : \{bs})"
  let base = "(a : Num)"
  let bytes = "(ys : \{bs})"
  let zs = "(zs : \{bs})"
  let state = "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "vs0 == \{v} && ls == \{lc} && star(star(pts(\{base},\{bytes}),pts(a+LENGTH(ys)+4,\{zs})),\{frame},h)"
  let before = region(stars(["pts(a,APPEND(ys,APPEND(old,zs)))"],frame))
  let focus = lemma("enc_parent_focus","∀ a : Num, ∀ ys : \{bs}, ∀ old : \{bs}, ∀ zs : \{bs}, LENGTH(old) == 4 → "+
    "pts(a,APPEND(ys,APPEND(old,zs))) == star(pts(a+LENGTH(ys),old),star(pts(a,ys),pts(a+LENGTH(ys)+4,zs)))",
    seq([strip(),arw([thm("pts_split"),thm("star_left_comm")])]))
  let rule = at("sl_load_i32",[state,k,"0","2304",old])
  let part = @basics.strip_comb(@basics.dest_imp(@kernel.concl(rule)).1).1.to_array()
  let entail = seq([gen(),rw([thm("st"),thm("star_pure_r"),@class.thm("ETA_AX")]),strip(),subst_vars(),
    @tactics.try_tac(exs([v])),@tactics.mp_tac(specialize(focus,[base,bytes,old,zs])),arw([]),@tactics.disch_tac,
    take_star(),arw([thm("star_assoc"),thm("star_pure_r"),@class.thm("ETA_AX")])])
  let _ = lemma("enc_parent_split","∀ v : List[Value], ∀ l : List[Value], ∀ a : Num, ∀ ys : \{bs}, ∀ old : \{bs}, ∀ zs : \{bs}, "+
    "∀ fp : \{rty}, ∀ k : Word[32], LENGTH(old) == 4 && val(k)+2304 == a+LENGTH(ys) → "+
    "sl_triple(st(APPEND(v,\{values(["k"])}),l,\{before}),[Load(T_i32,NONE,0,2304)],"+
    "st(APPEND(v,\{values(["deserialise_i32(old)"])}),l,\{before}))",
    seq([strip(),@tactics.match_mp_tac(thm("sl_conseq")),@tactics.exists_tac(part[0]),@tactics.exists_tac(part[2]),
      @tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([solve(seq([@tactics.match_mp_tac(rule),arw([])])),entail]))]))
  let j = "(j : Word[32])"
  let q = merge_base
  let all = "words_bytes(\{fast_slots})"
  let at_ = "(val(\{j})+2304)"
  let piece = "take(4,drop(\{at_},\{all}))"
  let view = region(stars(["arr(val(\{q}),\{fast_slots})"],frame))
  let _ = lemma("enc_parent_read","∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ slots : \{word_list}, "+
    "∀ fp : \{rty}, ∀ j : Word[32], val(queue)+4608 <= 4294967296 && LENGTH(slots) == 1152 && val(j) <= 2300 → "+
    "sl_triple(st(APPEND(v,\{values(["word_add(queue,j)"])}),l,\{view}),[Load(T_i32,NONE,0,2304)],"+
    "st(APPEND(v,\{values(["deserialise_i32(\{piece})"])}),l,\{view}))",
    seq([strip(),@tactics.mp_tac(at("enc_parent_split",[v,lc,"val(\{q})","take(\{at_},\{all})",piece,
      "drop(4,drop(\{at_},\{all}))","(fp : \{rty})","word_add(\{q},\{j})"])),
      have("\{at_} <= LENGTH(\{all}) && \{at_}+4 <= LENGTH(\{all}) && val(\{q})+val(\{j}) < 4294967296",
        seq([arw([thm("length_words_bytes")]),@int.asm_arith_tac])),@logic.split_conjs(),
      asimp([thm("arr"),thm("val_add_nowrap"),thm("bulk_join"),thm("length_take"),thm("bulk_slice_length"),@arith.thm("ADD_ASSOC")])]))
}
///|
fn merge_access() -> Unit raise {
  let w = @words.thm
  let q = merge_base
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let fr = "(fp : \{rty})"
  let mem = (ws : String)=>region(stars(["arr(val(\{q}),\{ws})"],frame))
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ slots : \{word_list}, ∀ fp : \{rty}, "
  let i = "(i : Num)"
  let general = "val(queue)+4608 <= 4294967296 && LENGTH(slots) == 1152"
  for off in [0,2304] {
    for write in [false,true] {
      if off == 2304 && !write {continue}
      let extra = if write {[as_word("data")]} else {[]}
      let key = if write {"store"} else {"load"}
      let op = if write {"Store"} else {"Load"}
      let index = if off==0 {i} else {"\{i}+576"}
      let ptr = "word_add(\{q},word(4*\{i}))"
      let entry = "APPEND(v,\{values([ptr]+extra)})"
      let stack = if write {"v"} else {"APPEND(v,\{values(["EL(i,slots)"])})"}
      let out = if write {"list_update(slots,\{index},data)"} else {fast_slots}
      let step = at("st_arr_"+key+"_offset",[v,lc,q,fast_slots,fr,as_word("word(\{i})"),"0","\{off}"]+extra)
      let _ = lemma("enc_node_\{key}_\{off}",vars+"∀ i : Num, "+(if write {"∀ data : Word[32], "} else {""})+
        general+" && i < 576 → sl_triple(st(\{entry},l,\{mem(fast_slots)}),[\{op}(T_i32,NONE,0,\{off})],st(\{stack},l,\{mem(out)}))",
        seq([strip(),@tactics.mp_tac(step),val_words_tac(),arw([@class.thm("ETA_AX")]),calc(),
          asimp([thm("enc_shl"),arith("2 < 32"),@arith.thm("ADD_CLAUSES")]),calc(),
          @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,rw([])]))]))
    }
  }
  let j = "(j : Word[32])"
  let p = merge_lens
  let width = merge_size
  let keep = mem(fast_slots)
  let st = @equal.beta_rule(at("st_arr_store_offset",[v,lc,p,leaf_weights,keep,j,"0","0",as_word("data")]))
  let store = ["word_add(lens,word_jshl(j,word(2)))","data"]
  let state = (ws : String)=>region(merge_regions(fast_slots,ws))
  let args = vars+"∀ lens : Word[32], ∀ weights : \{word_list}, "
  let _ = lemma("enc_node_width",args+"∀ j : Word[32], ∀ data : Word[32], "+
    "val(lens)+4*LENGTH(weights) <= 4294967296 && val(j) < LENGTH(weights) → "+
    "sl_triple(st(APPEND(v,\{values(store)}),l,\{state(leaf_weights)}),[Store(T_i32,NONE,0,0)],"+
    "st(v,l,\{state("list_update(weights,val(j),data)")}))",
    seq([strip(),@tactics.mp_tac(st),arw([@class.thm("ETA_AX")]+star_rules()),calc(),arw([@arith.thm("ADD_CLAUSES")]+star_rules())]))
  let fill = @equal.beta_rule(at("st_memory_fill_nonempty",[p,as_word(zero),as_word("word(4*\{width})"),v,lc,
    "words_bytes(\{leaf_weights})",keep]))
  let _ = lemma("enc_node_zero",args+"∀ size : Num, 0 < size && size <= 286 && val(lens)+4*size <= 4294967296 && LENGTH(weights) == size → "+
    "sl_triple(st(APPEND(v,\{values(["lens",zero,"word_jshl(word(size),word(2))"])}),l,\{state(leaf_weights)}),"+
    "[Memory_fill],st(v,l,\{state("REPLICATE(size,word(0))")}))",
    seq([strip(),@tactics.mp_tac(fill),asimp([thm("enc_shl"),arith("2 < 32"),thm("arr"),thm("enc_zero_heads"),
      thm("length_words_bytes"),w("word_zx"),w("VAL_WORD_0"),@class.thm("ETA_AX")]+star_rules()),
      val_words_tac(),calc(),arw(star_rules()),@tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,rw([])]))]))
}
