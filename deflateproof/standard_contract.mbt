// A third specification for the same native exports. The caller's frame
// holds the control gap and unused workspace suffix.

///|
fn std_native(f : FunctionSpec,i : Int) -> FunctionSpec raise {
  let g = attach({..f,name:f.native_name()})
  {..g,name:f.name,ordinal:i}
}

///|
fn std_image(p : String,ws : Array[String],tape : String,slots : String,links : String,scratch : String,m : String) -> String {
  "region_image(\{std_regions(p,ws,tape,slots,links,scratch)},(outside : \{heap}),\{m})"
}

///|
fn Format::std_valid(f : Format) -> String {
  let table = if f.gzip {" && \{table_valid}"} else {""}
  "\{common} && 360512 <= \{nw}\{table} && \{fast_space(fast_tape0,fast_heads0)} && LENGTH(\{std_links0}) == 32768 && LENGTH(\{std_scratch0}) == 8192"
}

///|
let std_fields : Array[String] = active_fields+[std_links,std_scratch]

///|
let std_exists : String = active_exists+"∃ links : \{word_list}, ∃ scratch : \{word_list}, "

///|
fn Format::std_outcome(f : Format) -> String {
  "LENGTH(\{std_links}) == 32768 && LENGTH(\{std_scratch}) == 8192 && "+f.fast_outcome().replace_all(old="fast_wire(",new="standard_wire(")
}

///|
fn Format::std_spec(f : Format,inner : Bool) -> FunctionSpec {
  let name = "std_"+f.name+(if inner {"_entry"} else {""})
  let vars = f.vars.filter(x=>x!="mode")+["tape0","heads0","links0","scratch0"]
  let args = f.args.map(x=>if x=="mode" {"word(2)"} else {x})
  let before = stars(std_private(fast_tape0,fast_heads0,std_links0,std_scratch0),base_mem)
  let after = stars(std_private(workspace_tape,fast_slots,std_links,std_scratch)+
    [source_mem,output(active_written),workspace(active_words),table_mem]+headers,frame)
  let spec = function_spec(name,vars,args,if inner {f.locals} else {0},before,zero,frame,requires=f.std_valid())
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    std_exists+"args == \{values([active_result])} && (\{f.std_outcome()}) && \{after}(h)"
  {..spec,post}
}

///|
/// Both active entry points use the same header, checksum and trailer
/// instructions. Only their mode, private arrays and wire relation differ.
fn Format::active_prefix(f : Format) -> String {
  if f.standard { "std_" } else { "fast_" }
}

///|
fn Format::active_name(f : Format) -> String {
  f.active_prefix()+f.name
}

///|
fn Format::active_wire(f : Format) -> String {
  if f.standard { "standard_wire" } else { "fast_wire" }
}

///|
fn Format::active_valid(f : Format) -> String {
  if f.standard { f.std_valid() } else { f.fast_valid() }
}

///|
fn Format::active_space(f : Format) -> String {
  let base = fast_space(workspace_tape,fast_slots)
  if f.standard { base+" && LENGTH(\{std_links}) == 32768 && LENGTH(\{std_scratch}) == 8192" } else { base }
}

///|
fn Format::active_private(f : Format, initial : Bool) -> Array[String] {
  let tape = if initial { fast_tape0 } else { workspace_tape }
  let heads = if initial { fast_heads0 } else { fast_slots }
  if f.standard {
    std_private(tape,heads,if initial { std_links0 } else { std_links },if initial { std_scratch0 } else { std_scratch })
  } else { fast_private(tape,heads) }
}

///|
fn Format::scratch_witness(f : Format, initial : Bool) -> Array[String] {
  if !f.standard { [] } else if initial { [std_links0,std_scratch0] } else { [std_links,std_scratch] }
}
