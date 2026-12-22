// Entry points are polymorphic in the caller's frame. The two scratch
// arrays are separated only for Fast calls which pass the early gates.

///|
let active_base : String = stars(fast_private(fast_tape0,fast_heads0),base_mem)

///|
let active_written = "(written : \{bs})"

///|
let active_size = "LENGTH(\{active_written})"

///|
let active_words : Array[String] = ["word(\{idx})","word(\{active_size})","u2","u3","u4","u5"]

///|
let active_result = "(if (accepted : Bool) { word(\{active_size}) } else { \{full} })"

///|
let active_exists : String = "∃ accepted : Bool, ∃ written : \{bs}, ∃ idx : Num, ∃ tape : \{word_list}, ∃ slots : \{word_list}, "+
  "∃ u2 : Word[32], ∃ u3 : Word[32], ∃ u4 : Word[32], ∃ u5 : Word[32], "

///|
fn Format::fast_seed(f : Format) -> String {
  if f.gzip {nil} else {"(if \{has} == word(0) { \{nil} } else { \{table_data} })"}
}

///|
fn Format::fast_valid(f : Format) -> String {
  let table = if f.gzip {" && \{table_valid}"} else {""}
  "\{common} && 196672 <= \{nw}\{table} && \{fast_space(fast_tape0,fast_heads0)}"
}

///|
fn Format::fast_args(f : Format) -> Array[String] {
  f.args.map(x=>if x=="mode" {"word(1)"} else {x})
}

///|
fn Format::fast_payload(f : Format) -> String {
  "APPEND(\{f.head},\{fast_wire_out})"
}

///|
fn Format::fast_outcome(f : Format) -> String {
  let pay = "APPEND(\{f.fast_payload()},\{f.tail})"
  let bound = "deflate_bound(\{source_len},\{f.framing()})"
  let ok = "\{idx} == \{source_len} && u2 == word(0) && u3 == word(0) && \{active_size} <= \{bound} && "+
    "(∃ out : \{bs}, \{active_written} == \{pay} && fast_wire(\{f.fast_seed()},\{source},\{fast_wire_out}))"
  "\{active_size} <= \{cap} && \{fast_space(workspace_tape,fast_slots)} && "+
    "(if (accepted : Bool) { \{ok} } else { !(\{bound} <= \{cap}) })"
}

///|
let active_post : String = stars(fast_private(workspace_tape,fast_slots)+[source_mem,output(active_written),workspace(active_words),table_mem]+headers,frame)

///|
fn Format::fast_spec(f : Format,inner : Bool) -> FunctionSpec {
  let name = "fast_"+f.name+(if inner {"_entry"} else {""})
  let vars = f.vars.filter(x=>x!="mode")+["tape0","heads0"]
  let spec = function_spec(name,vars,f.fast_args(),if inner {f.locals} else {0},active_base,zero,frame,requires=f.fast_valid())
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    active_exists+"args == \{values([active_result])} && (\{f.fast_outcome()}) && \{active_post}(h)"
  {..spec,post}
}

