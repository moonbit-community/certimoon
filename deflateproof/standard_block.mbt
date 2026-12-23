// The caller needs a price for the carry-aware budget even when the
// block does not fit. The tag and count are private to the transaction.

///|
let before_scratch = "(before_scratch : \{word_list})"

///|
fn std_space(tape : String,slots : String,scratch : String) -> String {
  fast_space(tape,slots)+" && LENGTH(\{scratch}) == 8192"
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
let std_block_exists : String = "∃ rate : Num, ∃ tape : \{word_list}, ∃ slots : \{word_list}, ∃ scratch : \{word_list}, "+
  "∃ next : \{bs}, ∃ y : Num, ∃ s : Num, ∃ tcount : Word[32], ∃ btag : Word[32], "

///|
let std_block_req : String = "(zfact : Bool) && \{block_stable} && \{fast_bounds} && val(\{wp})+360512 <= 4294967296 && "+
  "\{std_space(fast_tape0,fast_heads0,std_scratch0)}"

///|
fn std_block_spec() -> FunctionSpec {
  let args = fast_args+["scratch0"]
  let before = stars(controls(block_old)+fast_spans+[output(wire_bytes)]+std_private(fast_tape0,fast_heads0,std_scratch0),frame)
  let f = function_spec("std_encode_block",args,std_scan_regs()[:9].to_owned(),2,before,zero,frame,requires=std_block_req)
  let keep = (p : String,ws : Array[String])=>stars(controls(ws)+fast_spans+[output(p)]+std_private(workspace_tape,fast_slots,std_scratch),frame)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    std_block_exists+"args == \{values([std_block_result])} && (zfact : Bool) && \{std_space(workspace_tape,fast_slots,std_scratch)} && "+
    "(if \{std_room} { \{std_plan} && \{keep(packet_next,std_changed)}(h) } else { \{keep(wire_bytes,block_old)}(h) })"
  {..f,post}
}
