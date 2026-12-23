// Price the actual token tape. Coverage and price are separate so that an
// uncovered entry can reject the proposal before either table is indexed.

///|
let tariff_ll = "enc_book(\{alpha_ll})"

///|
let tariff_dl = "enc_book(\{alpha_dl})"

///|
let tariff_n = "(inputsize : Num)"

///|
let tariff_i = "(i : Num)"

///|
let tariff_f = "(fixedbits : Num)"

///|
let tariff_r : String = wire_bits

///|
let tariff_h = "(headerbits : Num)"

///|
let tariff_u = "EL(\{tariff_i},\{workspace_tape})"

///|
fn lit_index(x : String) -> String {
  "val(word_and(\{x},word(511)))"
}

///|
fn dist_index(x : String) -> String {
  "val(word_and(word_jushr(\{x},word(14)),word(31)))"
}

///|
fn tariff_cost(n : String) -> String {
  "enc_dynamic_cost(\{n},\{workspace_tape},\{alpha_ll},\{alpha_dl})"
}

///|
fn tariff_covered(n : String) -> String {
  "enc_covered(\{n},\{workspace_tape},\{alpha_ll},\{alpha_dl})"
}

///|
fn tariff_rate(i : String) -> String {
  "\{tariff_h}+EL(256,\{alpha_ll})+\{tariff_cost(i)}"
}

///|
fn tariff_trees() -> String {
  let table = (ls : String,ws : String,allow : String)=>
    "enc_shape(\{ls},15,\{allow}) && enc_coded(\{ls},LENGTH(\{ls}),\{ws}) && LENGTH(\{ws}) == LENGTH(\{ls})"
  "257 <= LENGTH(\{alpha_ll}) && LENGTH(ll) <= 286 && 1 <= LENGTH(\{alpha_dl}) && LENGTH(dl) <= 30 && "+
    table(alpha_ll,tariff_ll,"false")+" && "+table(alpha_dl,tariff_dl,"true")+" && !(EL(256,ll) == 0)"
}

///|
fn tariff_rules() -> Unit raise {
  let ll = alpha_ll
  let dl = alpha_dl
  let t = workspace_tape
  let i = tariff_i
  let tok = as_word("tok")
  let s = lit_index(tok)
  let j = dist_index(tok)
  let p = "(s : Num)"
  let vs = "∀ i : Num, ∀ tape : \{word_list}, ∀ ll : List[Num], ∀ dl : List[Num], "
  let ab = "∀ ll : List[Num], ∀ dl : List[Num], ∀ tok : Word[32], "
  let ok = "enc_in_tree(\{ll},\{s}) && !(\{s} == 256) && (\{s} > 256 → enc_in_tree(\{dl},\{j}))"
  def("enc_in_tree","enc_in_tree(\{ll},\{p}) == (s < LENGTH(ll) && !(EL(s,ll) == 0))")
  def("enc_covers","enc_covers(\{ll},\{dl},\{tok}) == (\{ok})")
  def("enc_covered",tariff_covered(i)+" == (∀ k : Num, k < i → enc_covers(ll,dl,EL(k,tape)))")
  def("enc_dynamic_charge","enc_dynamic_charge(\{ll},\{dl},\{tok}) == EL(\{s},ll)+"+
    "(if \{s} > 256 { enc_lbits(\{s})+EL(\{j},dl)+enc_dbits(\{j}) } else {0})")
  prim("enc_dynamic_cost",tariff_cost("0")+" == 0 && "+tariff_cost("SUC("+i+")")+" == "+
    tariff_cost(i)+"+enc_dynamic_charge(ll,dl,\{tariff_u})")
  let l = @lists.thm
  def("enc_book","enc_book(\{width_ls}) == list_of_seq((j : Num) => enc_field_word(ls,j),LENGTH(ls))")
  let book = lemma("enc_book_size","∀ ls : List[Num], LENGTH(enc_book(ls)) == LENGTH(ls) && "+
    "enc_coded(ls,LENGTH(ls),enc_book(ls))",
    seq([rw([thm("enc_book"),thm("enc_coded"),l("LENGTH_LIST_OF_SEQ")]),strip(),asimp([l("EL_LIST_OF_SEQ")])]))
  let _ = lemma("enc_book_unique","∀ ls : List[Num], ∀ weights : \{word_list}, enc_coded(ls,LENGTH(ls),weights) → weights == enc_book(ls)",
    seq([rw([thm("enc_coded")]),strip(),@simp.pure_once_rewrite_tac(ths([l("LIST_EQ")])),arw([book]),strip(),
      asimp([thm("enc_book"),l("EL_LIST_OF_SEQ")])]))
  let _ = lemma("enc_cover_step",vs+"enc_covered(i,tape,ll,dl) && enc_covers(ll,dl,EL(i,tape)) → enc_covered(SUC(i),tape,ll,dl)",
    seq([rw([thm("enc_covered")]),strip(),@class.asm_cases_tac(tm("(k : Num) == \{i}")),arw([]),
      @tactics.first_assum(@tactics.match_mp_tac),@int.asm_arith_tac]))
  let _ = lemma("enc_extra_limit","∀ s : Num, ∀ j : Num, s <= 285 && j < 30 → enc_lbits(s) <= 5 && enc_dbits(j) <= 13",
    seq([rw([thm("enc_lbits"),thm("enc_dbits")]),strip(),@class.cond_cases_tac,@int.asm_arith_tac]))
  let _ = lemma("enc_charge_max",ab+"enc_shape(ll,15,false) && enc_shape(dl,15,true) && "+
    "LENGTH(ll) <= 286 && LENGTH(dl) <= 30 && enc_covers(ll,dl,tok) → enc_dynamic_charge(ll,dl,tok) <= 48",
    seq([rw([thm("enc_covers"),thm("enc_in_tree"),thm("enc_dynamic_charge")]),strip(),
      get_fact("enc_code_depth",[ll,s,"15","(false : Bool)"],tac=arw([])),@class.cond_cases_tac,arw([]),
      @tactics.try_tac(solve(@int.asm_arith_tac)),
      have("\{j} < LENGTH(\{dl}) && !(EL(\{j},dl) == 0)",seq([@tactics.first_assum(@tactics.match_mp_tac),arw([])])),
      @logic.split_conjs(),get_fact("enc_code_depth",[dl,j,"15","(true : Bool)"],tac=arw([])),
      get_fact("enc_extra_limit",[s,j]),@int.asm_arith_tac]))
  let _ = lemma("enc_charge_bound",vs+"enc_shape(ll,15,false) && enc_shape(dl,15,true) && "+
    "LENGTH(ll) <= 286 && LENGTH(dl) <= 30 && enc_covered(i,tape,ll,dl) → enc_dynamic_cost(i,tape,ll,dl) <= 48*i",
    seq([@nums.induct_tac,rw([thm("enc_dynamic_cost"),@arith.thm("MULT_CLAUSES"),@arith.thm("LE_REFL")]),gen(),
      @tactics.first_x_assum(h=>@tactics.mp_tac(specialize(h,[t,ll,dl]))),rw([thm("enc_covered")]),
      @tactics.disch_tac,strip(),have("enc_covers(\{ll},\{dl},\{tariff_u})",seq([@tactics.first_assum(@tactics.match_mp_tac),@int.arith_tac])),
      get_fact("enc_charge_max",[ll,dl,tariff_u],tac=arw([])),
      have("\{tariff_cost(i)} <= 48*\{i}",seq([@tactics.first_assum(@tactics.match_mp_tac),arw([]),
        strip(),@tactics.first_assum(@tactics.match_mp_tac),@int.asm_arith_tac])),@int.asm_arith_tac]))
}

///|
let tariff_parts : Array[String] = [
  "arr(val(\{wp})+64,\{workspace_tape})",
  "arr(val(\{wp})+329280,\{tariff_ll})",
  "arr(val(\{wp})+330432,\{tariff_dl})",
]

///|
let tariff_mem : String = stars(tariff_parts,frame)

///|
let tariff_space = "val(\{wp})+360512 <= 4294967296 && LENGTH(\{workspace_tape}) == 32768"

///|
let tariff_arrays = "∀ work : Word[32], ∀ tape : \{word_list}, ∀ ll : List[Num], ∀ dl : List[Num], ∀ fp : \{rty}, "

///|
let tariff_names : Array[String] = ["enc_price_token","enc_price_literal","enc_price_distance","enc_price_eob"]

///|
fn tariff_reads() -> Unit raise {
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let i = tariff_i
  let x = as_word("index")
  let j = "val(\{x})"
  let p = "word_add(\{wp},word_jshl(\{x},word(2)))"
  let w = @words.thm
  let _ = lemma("enc_work_index","∀ work : Word[32], ∀ index : Word[32], val(work)+360512 <= 4294967296 && val(index) < 32768 → "+
    "val(\{p}) == val(work)+4*val(index)",
    seq([strip(),get_fact("enc_shl",["2",j]),@tactics.pop_assum(t=>@tactics.mp_tac(t)),rw([w("WORD_VAL")]),calc(),
      @tactics.disch_then(t=>rw([t])),@tactics.match_mp_tac(thm("enc_dest")),@int.asm_arith_tac]))
  let args = "∀ v : List[Value], ∀ l : List[Value], "+tariff_arrays
  let data = region(tariff_mem)
  for k in [0,1,2,3] {
    let eob = k==3
    let key = if eob {1} else {k}
    let off = ["64","329280","330432","330304"][k]
    let pos = "val(\{wp})+"+["64","329280","330432"][key]
    let ws = [workspace_tape,tariff_ll,tariff_dl][key]
    let fr = region(stars(Array::makei(3,n=>n).filter(n=>n!=key).map(n=>tariff_parts[n]),frame))
    let idx = if eob {"256"} else if k==0 {i} else {j}
    let arg = if eob {wp} else if k==0 {p.replace_all(old=x,new=as_word("word(\{i})"))} else {p}
    let ls = if k==2 {alpha_dl} else {alpha_ll}
    let decl = if k==0 {"∀ i : Num, "} else if eob {""} else {"∀ index : Word[32], "}
    let cond = if k==0 {"i < 32768"} else {tariff_trees()+" && \{idx} < LENGTH(\{ls})"}
    let val_ = if k==0 {tariff_u} else {"word(EL(\{idx},\{ls}))"}
    let ty = if k==0 {"NONE"} else {"SOME((Tp_i8,U))"}
    let inst = at(if k==0 {"enc_index_word"} else {"enc_index_width"},[v,lc,pos,fr,arg,off,idx,ws])
    let read = @equal.conv_rule(beta(),inst)
    let address = if eob {@tactics.all_tac} else if k==0 {
      seq([get_fact("enc_work_index",[wp,as_word("word(\{i})")],tac=seq([val_words_tac(),@int.asm_arith_tac])),val_words_tac()])
    } else {get_fact("enc_work_index",[wp,x])}
    let fields = if k==0 {@tactics.all_tac} else {
      get_fact("enc_field_access",[ls,"15",if k==2 {"(true : Bool)"} else {"(false : Bool)"},ws,idx],
        tac=seq([arw([]),@int.asm_arith_tac]))
    }
    let _ = lemma(tariff_names[k],args+decl+"\{tariff_space} && \{cond} → "+
      "sl_triple(st(APPEND(v,\{values([arg])}),l,\{data}),[Load(T_i32,\{ty},0,\{off})],st(APPEND(v,\{values([val_])}),l,\{data}))",
      seq([strip(),address,fields,@tactics.mp_tac(read),
        @tactics.thenl(@tactics.ants_tac,@list.List([seq([arw([]),@int.asm_arith_tac]),
          arw([@class.thm("ETA_AX")]+star_rules())]))]))
  }
}
