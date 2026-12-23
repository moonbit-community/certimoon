// The compiler folds the start of each array into the memory instruction
// offset. Factor that offset out of the address proof so the array itself
// can be framed independently of the rest of the workspace.

///|
fn std_index_rules() -> Unit raise {
  let i = width_i
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ a : Num, ∀ fp : \{rty}, ∀ k : Word[32], ∀ off : Num, ∀ i : Num, "
  let step = (byte : Bool,store : Bool) => {
    let ty = if byte {bs} else {word_list}
    let region_ = if byte {"pts"} else {"arr"}
    let unit = if byte {"i"} else {"4*i"}
    let x = if store {"∀ x : Word[32], "} else {""}
    let access = if byte {"SOME((Tp_i8,U))"} else {"NONE"}
    let op = if store {"Store"} else {"Load"}
    let ins = if store {["k","x"]} else {["k"]}
    let val_ = if byte {"word_zx(EL(i,ws))"} else {"EL(i,ws)"}
    let end_ = if store {"v"} else {"APPEND(v,\{values([val_])})"}
    let next = if store {"list_update(ws,i,x)"} else {"ws"}
    let mem = (data : String)=>region("star(\{region_}(a,\{data}),\{frame})")
    let ys = "(ys : \{ty})"
    let ws = "(ws : \{ty})"
    let eq = "\{ws} == APPEND(\{ys},CONS(EL(\{i},ws),(zs : \{ty})))"
    let l = "LENGTH(\{ys}) == \{i}"
    let base = if byte {"st_load_byte_split"} else if store {"st_arr_store"} else {"st_arr_load"}
    let tag = if byte {"byte"} else if store {"store"} else {"word"}
    let _ = lemma("enc_index_"+tag,vars+"∀ ws : \{ty}, "+x+
      "i < LENGTH(ws) && val(k)+off == a+\{unit} → sl_triple(st(APPEND(v,\{values(ins)}),l,\{mem("ws")}),"+
      "[\{op}(T_i32,\{access},0,off)],st(\{end_},l,\{mem(next)}))",
      seq([strip(),have("∃ ys : \{ty}, ∃ zs : \{ty}, \{l} && \{eq}",
        seq([@tactics.match_mp_tac(thm("split_at")),use_hypotheses()])),
        @tactics.pop_assum(t=>@tactics.strip_assume_tac(t)),
        @tactics.undisch_then(tm(eq),t=>@simp.once_rewrite_tac(ths([t]))),
        @tactics.undisch_then(tm(l),t=>seq([@tactics.assume_tac(t),rw([@equal.gsym(t),thm("el_split"),thm("list_update_split")])])),
        @tactics.match_mp_tac(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(thm(base))),arw([])]))
  }
  step(true,false)
  step(false,false)
  step(false,true)
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let a = "(a : Num)"
  let p = "(fp : \{rty})"
  let k = as_word("k")
  let off = "(off : Num)"
  let ws = feed_words
  let read = at("enc_index_byte",[v,lc,a,p,k,off,"4*\{i}","words_bytes(\{ws})"])
  let mem = region("star(arr(a,ws),\{frame})")
  let _ = lemma("enc_index_width",vars+"∀ ws : \{word_list}, "+
    "i < LENGTH(ws) && val(k)+off == a+4*i → sl_triple(st(APPEND(v,\{values(["k"])}),l,\{mem}),"+
    "[Load(T_i32,SOME((Tp_i8,U)),0,off)],st(APPEND(v,\{values(["word_zx(EL(4*i,words_bytes(ws)))"])}),l,\{mem}))",
    seq([strip(),rw([thm("arr")]),@tactics.mp_tac(read),arw([thm("length_words_bytes")]),
      have("4*\{i} < 4*LENGTH(\{ws})",@int.asm_arith_tac),arw([])]))
}
