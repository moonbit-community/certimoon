// The dictionary decision precedes every DEFLATE command. Only a valid
// FDICT header with four complete ID bytes can request a dictionary.

///|
let size = "val((nw : Word[32]))"

///|
let seed = "(seed : List[Word[8]])"

///|
let has = "(has : Word[32])"

///|
let need = "zneed(\{source},\{size})"

///|
let present = "!(\{has} == word(0))"

///|
let id_ok = "zid_ok(\{source},\{seed},\{has})"

///|
let pending = "zpending(\{source},\{size},\{seed},\{has})"

///|
let gate = "zgate(\{source},\{size},\{seed},\{has})"

///|
let active = "zactive(\{source},\{size},\{seed},\{has})"

///|
let dict_start = "zorigin(\{source},\{size})"

///|
let history_seed = "zseed(\{source},\{size},\{seed})"

///|
let dict_raw = "zraw(\{source},LENGTH((buf : \{bs})),\{size},zwindow(input),\{dict_start},\{history_seed})"

///|
let dict_res = "zdict_member(\{source},LENGTH((buf : \{bs})),\{size},\{seed},\{has})"

///|
let dict_status = "zdict_status(\{source},LENGTH((buf : \{bs})),\{size},\{seed},\{has})"

///|
let dict_data : Array[String] = [
  "zdata(buf,zout(\{dict_res}))","zcount(\{dict_res},(m0 : Word[32]))",
  "zexpected(input,\{dict_res},(m1 : Word[32]))",pending,
]

///|
let dict_observation = "if \{size} < 4096 { \{dict_status} == word(4294967292) } else { zreported(spec_zlib_dict_into((if \{present} { SOME(\{seed}) } else { NONE }),input,LENGTH(buf)),\{dict_status},zout(\{dict_res}),\{dict_data[1]}) }"

///|
let dict_facts = "\{limits} && zfits(input,buf,nw,\{dict_res})"

///|
fn define_dictionary() -> Unit raise {
  def("zneed","zneed(input,size) == (!(size < 4096) && zheader_valid(input) && has_dictionary(input))")
  def("zid_ok","zid_ok(input,seed,\{has}) == (!(has == word(0)) && adler_trailer(input,2) == adler32(seed))")
  def("zpending","zpending(input,size,seed,has) == (zneed(input,size) && !(LENGTH(input) < 6) && !zid_ok(input,seed,has))")
  def("zactive","zactive(input,size,seed,has) == (zready(input,size) || zneed(input,size) && !(LENGTH(input) < 6) && zid_ok(input,seed,has))")
  def("zorigin","zorigin(input,size) == (if zneed(input,size) { 6 } else { 2 })")
  def("zseed","zseed(input,size,\{seed}) == (if zneed(input,size) { seed } else { NIL })")
  def("zid_result","zid_result(input,seed,has) == (if zid_ok(input,seed,has) { word(zwindow(input)) } else if has == word(0) { word(4294967291) } else { word(4294967290) } : Word[32])")
  def("zgate","zgate(input,size,seed,has) == (if zneed(input,size) { if LENGTH(input) < 6 { word(4294967295) } else { zid_result(input,seed,has) } } else { zhead(input,size) })")
  def("zdict_member",
    "zdict_member(input,cap,size,seed,has) == (if zactive(input,size,seed,has) { zframed(input,zraw(input,cap,size,zwindow(input),zorigin(input,size),zseed(input,size,seed))) } else { zearly(input,size) })")
  def("zverified","zverified(input,r) == (if word(adler_trailer(input,zpos(r))) == (word(adler32(zout(r))) : Word[32]) {word(LENGTH(zout(r)))} else {word(4294967289)} : Word[32])")
  def("zdict_return","zdict_return(input,r) == (if zkind(r) == 0 { zverified(input,r) } else if zkind(r) == 2 { word(4294967294) } else { word(4294967295) })")
  def("zdict_status",
    "zdict_status(input,cap,size,seed,has) == (if zactive(input,size,seed,has) { zdict_return(input,zdict_member(input,cap,size,seed,has)) } else { zgate(input,size,seed,has) })")
}

///|
fn dict_refinement() -> Unit raise {
  let raw = "(raw : MemberResult)"
  let r = "zframed(\{source},\{raw})"
  let ok = lemma("zdict_framed_report",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ nw : Word[32], ∀ m0 : Word[32], ∀ raw : MemberResult, zfits(input,buf,nw,\{r}) && !(val(nw) < 4096) → zreported(finish_dict(raw_observe(raw),input),zdict_return(input,\{r}),zout(\{r}),zcount(\{r},m0))",
    seq([
      rw([thm("zfits"),thm("zframed")]),gen(),
      @class.asm_cases_tac(tm("zkind(\{raw}) == 0")),
      @class.asm_cases_tac(tm("zpos(\{raw})+4 <= LENGTH(\{source})")),
      arw(["raw_observe","zcount","zdict_return","zverified","zmember_ret","zkind","zpos","zout","ztag_equal","finish_dict","check_dict_trailer","zreported"].map(thm)),
      calc(),rw([]),strip(),
      @tactics.repeat_tac(seq([@class.cond_cases_tac,arw(["finish_dict","zreported"].map(thm))])),
      @int.asm_arith_tac,
    ]))
  let payload = lemma("zdict_report",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ nw : Word[32], ∀ m0 : Word[32], ∀ seed : \{bs}, ∀ has : Word[32], \{active} && zfits(input,buf,nw,\{dict_res}) && !(val(nw) < 4096) → zreported(dict_payload(\{history_seed},input,LENGTH(buf),\{dict_start}),\{dict_status},zout(\{dict_res}),\{dict_data[1]})",
    seq([
      strip(),have("4096 <= \{size}",@int.asm_arith_tac),
      @tactics.mp_tac(at("zraw_refines_spec",[source,"LENGTH((buf : \{bs}))",size,history_seed,"zwindow(\{source})",dict_start])),
      arw([thm("dict_payload")]),@tactics.disch_then(t=>rw([@equal.gsym(t)])),
      both([thm("zdict_status"),thm("zdict_member")]),
      @tactics.first_assum(t=>if @logic.head_name(@kernel.concl(t))=="zactive" {both([t])} else {@tactics.no_tac}),
      @tactics.match_mp_tac(specialize(ok,[source,"(buf : \{bs})",as_word("nw"),as_word("m0"),dict_raw])),
      arw([]),
    ]))
  let _ = lemma("zlib_dict_refinement",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ nw : Word[32], ∀ m0 : Word[32], ∀ seed : \{bs}, ∀ has : Word[32], zfits(input,buf,nw,\{dict_res}) → (\{dict_observation})",
    seq([
      strip(),@tactics.mp_tac(@bool.spec_all(payload)),arw([]),
      rw(["zactive","zseed","zorigin","zneed","zready","zid_ok","spec_zlib_dict_into"].map(thm)),
      @class.asm_cases_tac(tm("\{size} < 4096")),
      @class.asm_cases_tac(tm("zheader_valid(\{source})")),
      @class.asm_cases_tac(tm("has_dictionary(\{source})")),
      arw([thm("dict_request")]),
      @tactics.first(@list.List([
        solve(seq([strip(),arw([])])),
        seq([
          @class.asm_cases_tac(tm("LENGTH(\{source}) < 6")),
          @class.asm_cases_tac(tm("\{has} == word(0)")),
          @class.asm_cases_tac(tm("adler_trailer(\{source},2) == adler32(\{seed})")),
          arw([thm("dict_request")]),strip(),arw([]),
          arw(["zdict_status","zactive","zready","zneed","zgate","zid_result","zid_ok","zhead","zearly","zmember_ret","zkind","zreported"].map(thm)),
          calc(),rw([]),
        ]),
      ])),
    ]),kind="theorem")
}
