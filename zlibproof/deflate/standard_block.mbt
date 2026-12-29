// The caller needs a price for the carry-aware budget even when the
// block does not fit. The tag and count are private to the transaction.

///|
let before_scratch = "(before_scratch : \{word_list})"

///|
fn std_space(tape : String,slots : String,links : String,scratch : String) -> String {
  fast_space(tape,slots)+" && LENGTH(\{links}) == 32768 && LENGTH(\{scratch}) == 8192"
}

///|
let std_charge = "FST(\{std_bill})"

///|
let std_room = "LENGTH(\{wire_bytes})+\{std_charge} <= \{cap}"

///|
let std_block_result = "(if \{std_room} { word(\{std_charge}) } else { \{full} })"

///|
let std_changed : Array[String] = ["word_add(m0,word(\{chunk}))","word_add(m1,word(\{std_charge}))",
  "word(y)","word(s)","tcount","btag"]

///|
let std_block_exists : String = "∃ rate : Num, ∃ tape : \{word_list}, ∃ slots : \{word_list}, ∃ links : \{word_list}, ∃ scratch : \{word_list}, "+
  "∃ next : \{bs}, ∃ y : Num, ∃ s : Num, ∃ tcount : Word[32], ∃ btag : Word[32], "

///|
let std_block_req : String = "(zfact : Bool) && \{block_stable} && \{fast_bounds} && val(\{wp})+360512 <= 4294967296 && "+
  "\{std_space(fast_tape0,fast_heads0,std_links0,std_scratch0)}"

///|
fn std_block_spec() -> FunctionSpec {
  let args = fast_args+["links0","scratch0"]
  let before = stars(controls(block_old)+fast_spans+[output(wire_bytes)]+std_private(fast_tape0,fast_heads0,std_links0,std_scratch0),frame)
  let f = function_spec("std_encode_block",args,std_scan_regs()[:9].to_owned(),2,before,zero,frame,requires=std_block_req)
  {..f,post:std_block_post(true)}
}

///|
/// The dynamic proposal frames the completed link table. Only the
/// enclosing block contract quantifies over its new contents.
fn std_block_post(with_links : Bool) -> String {
  let keep = (p : String,ws : Array[String])=>{
    let private_ = if with_links {std_private(workspace_tape,fast_slots,std_links,std_scratch)}
      else {fast_private(workspace_tape,fast_slots)+["arr(val(\{std_tree_ptr}),\{std_scratch})"]}
    stars(controls(ws)+fast_spans+[output(p)]+private_,frame)
  }
  let binds = if with_links {std_block_exists} else {std_block_exists.replace_all(old="∃ links : \{word_list}, ",new="")}
  let space = if with_links {std_space(workspace_tape,fast_slots,std_links,std_scratch)} else {
    fast_space(workspace_tape,fast_slots)+" && LENGTH(\{std_scratch}) == 8192"
  }
  "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    binds+"args == \{values([std_block_result])} && (zfact : Bool) && \{space} && "+
    "(if \{std_room} { \{std_plan} && \{keep(packet_next,std_changed)}(h) } else { \{keep(wire_bytes,block_old)}(h) })"
}
