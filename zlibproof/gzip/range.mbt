///|
let parameters : Array[String] = ["src","dst","t","work"]

///|
let public_vars : Array[String] = ["src","dst","work","nw","input","buf","m0","m1","t","tab"]

///|
let range_vars : Array[String] = public_vars+["prefix","origin","zfact"]

///|
let range_params : Array[String] = parameters+["word(\{start})","word(\{offset})"]

///|
let work_size = "(if \{table_len} < 8192 { word(0) } else { (nw : Word[32]) })"

///|
let before_work = "zmeta(\{work_size},(work : Word[32]),(m0 : Word[32]),(m1 : Word[32]))"

///|
let after_work : String = "(if \{publication} { " +
  stars([cell("work",0,"word(\{consumed})"),cell("work",4,"gzip_le32(\{source},\{cursor})"),
    cell("work",8,"gzip_le32(\{source},\{cursor}+4)"),cell("work",12,"word(\{body_pos})"),
    cell("work",4092,"word(\{cursor})")],"gtail((work : Word[32]))") +
  " } else { \{before_work} })"

///|
fn header_cells(data : String) -> Array[String] {
  let xs = [source_len,"LENGTH(\{data})","",table_len]
  ["src","dst","work","t"].mapi((k,p) => {
    let len = if k == 2 { "nw" } else { "word(\{xs[k]})" }
    "(val(word_sub(\{as_word(p)},word(4))),serialise_i32(\{as_word(len)}))"
  })
}

///|
fn hdrs(data : String) -> Array[String] {
  let cells = header_cells(data)
  ["zheaders(\{cells[:3].to_owned().join(",")})","zextra(\{cells.join(",")})"]
}

///|
fn constraints(data : String) -> String {
  "\{src_bounds} && LENGTH(\{data}) < 2147483648 && val((dst : Word[32]))+LENGTH(\{data}) <= 4294967296 && " +
  "\{table_len} < 2147483648 && val((t : Word[32]))+\{table_len} <= 4294967296 && "+
  "(!(\{table_len} < 8192) → crc_table_ok(take(8192,tab))) && " +
  "(!(\{window} < 4096) → val((work : Word[32]))+4096 <= 4294967296)"
}

///|
fn dst_mem(data : String) -> String {
  "pts(val((dst : Word[32])),\{data})"
}

///|
fn image(data : String, dst : String, work : String, fr : String) -> String {
  stars([src_mem,dst_mem(dst),table_mem,work]+hdrs(data),fr)
}

///|
let range_pre : String = image(full,full,before_work,frame)

///|
let range_req : String = "(zfact : Bool) && \{constraints(full)} && \{start} <= \{source_len}"

///|
let range_dst = "APPEND(\{prefix_bytes},zdata(\{remaining},\{written}))"

///|
let range_post : String = image(full,range_dst,after_work,frame)

///|
fn range_spec() -> FunctionSpec {
  function_spec("range",range_vars,range_params,10,range_pre,range_result,range_post,
    requires=range_req,ensures="\{range_req} && \{active_fits}")
}

///|
fn load_length(k : Int, data : String, fact : String) -> (Int,Array[String]) raise {
  let hd = header_cells(data)
  let cells = [src_mem,dst_mem(data),table_mem,before_work]
  let rest = stars(cells+(if k == 3 { [] } else { [hdrs(data)[1]] }),frame)
  let args = (if k == 3 { hd } else { hd[:3].to_owned() }).join(",")
  let fp = region("zborrow\{k}(\{args},\{rest})")
  let p = ["src","dst","work","t"][k]
  let n = ["word(\{source_len})","word(LENGTH(\{data}))","nw","word(\{table_len})"][k]
  (role("length").ordinal,["(inst : Inst)",as_word(p),as_word(n),fact,fp])
}
