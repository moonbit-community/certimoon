///|
let inst = "(inst : Inst)"

///|
let suffix_ptr = "word_add((dst : Word[32]),word(\{offset}))"

///|
let count_word = "word(\{span})"

///|
let raw_dest = "APPEND(\{prefix_bytes},zdata(\{remaining},\{produced}))"

///|
let work_raw = "zraw_meta((nw : Word[32]),(work : Word[32]),(m0 : Word[32]),(m1 : Word[32]),\{raw})"

///|
let state_raw : String = image(full,raw_dest,work_raw,frame)

///|
let extra_ready = "\{range_req} && !\{short}"

///|
let body_ready = "\{extra_ready} && \{valid}"

///|
let crc_ready = "\{body_ready} && \{fits} && \{raw_ok}"

///|
fn has_pos(x : String) -> String {
  "\{extra_ready} && \{start}+10 <= \{x} && \{x} <= \{source_len}"
}

///|
fn range_calls() -> Array[(Int,Array[String])] raise {
  let calls = [0,1,2,3].map(k=>load_length(k,full,range_req))
  let push = (s : String,args : Array[String]) => calls.push((role(s).ordinal,[inst]+args))
  let s = as_word("src")
  let t = as_word("t")
  let w = as_word("work")
  let nw = as_word("nw")
  let m0 = as_word("m0")
  let m1 = as_word("m1")
  let headers = hdrs(full)
  let fr = (parts : Array[String]) => region(stars(parts+headers,frame))
  let read = fr([dst_mem(full),table_mem,before_work])
  let args = [s,source,start]
  push("gate",[nw,as_word("word(\{table_len})"),range_req,region(range_pre)])
  push("fixed",args+[extra_ready,read])
  push("string",args+[fixed,"8",has_pos(fixed),read])
  push("string",args+[name_end,"16",has_pos(name_end),read])
  push("count",args+[has_pos(comment),comment,read])
  push("crc",args+[span,t,table_data,has_pos(comment),fr([dst_mem(full),before_work])])
  push("check",args+[has_pos(comment),comment,span,read])
  push("raw",[s,suffix_ptr,w,nw,source,remaining,m0,m1,"32768",body_pos,s,"(NIL : \{bs})",
    body_ready,as_word("dst"),as_word("word(\{offset})"),fr([dst_mem(prefix_bytes),table_mem])])
  push("crc",[as_word("dst"),raw_dest,offset,"LENGTH(\{produced})",t,table_data,crc_ready,fr([src_mem,work_raw])])
  push("trailer",[s,w,source,produced,cursor,body_pos,m0,m1,crc_ready,fr([dst_mem(raw_dest),table_mem])])
  calls
}

///|
/// Registers at a call after eliminating the short or invalid branches.
/// Local 13 always denotes capacity remaining in this member.
fn regs(k : Int) -> Array[String] {
  let r = range_params + Array::make(10,"word(0)")
  if k >= 1 { r[6] = "word(\{source_len})" }
  if k >= 2 { r[13] = "word_sub(word(LENGTH(\{full})),word(\{offset}))" }
  if k >= 3 { r[14] = "nw" }
  if k >= 5 { r[13] = "word(\{cap})" }
  if k >= 6 { r[11] = "word(\{fixed})" }
  if k >= 7 { r[12] = "word(\{name_end})" }
  if k >= 8 { r[8] = "word(\{comment})" }
  if k >= 9 { r[15] = count_word }
  if k >= 11 { r[9] = "word(\{body_pos})" }
  if k >= 12 { r[10] = "word(LENGTH(\{produced}))" }
  r
}

///|
fn range_stack(k : Int) -> Array[String] {
  match k {
    3 => ["nw"]
    8 => ["src","word(\{source_len})","word(\{comment})"]
    9 => ["src","word(\{source_len})","word(\{comment})",count_word]
    12 => ["src","word(\{source_len})","work","word(\{body_pos})","word(LENGTH(\{produced}))"]
    _ => []
  }
}

///|
fn joins() -> Array[String] {
  [5,6,7,8,11,12].mapi((j,k)=>{
    let facts = [extra_ready,has_pos(fixed),has_pos(name_end),has_pos(comment),body_ready,crc_ready][j]
    let mem = if j == 5 { state_raw } else { range_pre }
    state_lambda+"vs == NIL && lc == \{values(regs(k))} && (\{facts}) && \{mem}(h)"
  })
}

///|
fn prove_range(f : FunctionSpec,specs : Array[@kernel.Thm]) -> @kernel.Thm raise {
  sym_prove("gzip_range_body",f.body(),[],range_vcs()+raw_conditions(),afters=joins(),calls=range_calls(),specs~,
    rws=@inflateproof.call_rules(),kind="lemma")
}
