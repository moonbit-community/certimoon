///|
fn update_spec(name : String) -> FunctionSpec {
  let leaf = name == "update"
  function_spec(
    name,["adler","src","off","dst","out","upper","zfact"],
    ["adler","src","off","word(LENGTH((out : List[Word[8]])))"],if leaf {4} else {0},
    adler_mem,"word(adler32_seed_update(val((adler : Word[32])),out))",adler_mem,
    vectors=if leaf {8} else {0},requires="word_add(src,off) == dst && \{adler_limits}",ensures="zfact",
  )
}

///|
let finish_mem : String = stars(["pts(val((dst : Word[32])),(out : \{bs}))",cell("work",4,"tag")],frame)

///|
fn finish_spec() -> FunctionSpec {
  function_spec(
    "finish",
    ["dst", "work", "out", "tag", "upper", "zfact"],
    ["dst", "word(LENGTH((out : List[Word[8]])))", "work"],
    0,
    finish_mem,
    "zcheck(out,tag)",
    finish_mem,
    requires=adler_limits,
    ensures="zfact",
  )
}

///|
let res : String = "zmember((input : List[Word[8]]),LENGTH((buf : List[Word[8]])),val((nw : Word[32])))"

///|
let member_result : String = "zmember_ret(\{res})"

///|
let result : String = "zreturn(input,\{res})"

///|
let produced : String = "zout(\{res})"

///|
let written : Array[String] = [
  "zdata(buf,\{produced})",
  "zcount(\{res},(m0 : Word[32]))",
  "zexpected(input,\{res},(m1 : Word[32]))",
]

///|
let post_facts : String = "\{limits} && zfits(input,buf,nw,\{res})"


///|
let ready : String = "zready((input : \{bs}),val((nw : Word[32])))"

///|
let head_result : String = "zhead((input : \{bs}),val((nw : Word[32])))"

///|
let payload : String = "zraw((input : \{bs}),LENGTH((buf : \{bs})),val((nw : Word[32])),zwindow(input),2,NIL)"

///|
let payload_facts : String = "\{ready} && \{limits} && zraw_fits(input,buf,nw,\{payload})"

///|
fn functions() -> Array[FunctionSpec] raise {
  let before = memory(original,frame)
  let raw = "(raw : MemberResult)"
  let final_ = "(member : MemberResult)"
  let spec = (name : String, locals : Int) => function_spec(
    name,dict_vars+["has"],["src","dst","dp","has","work"],locals,
    memory(original,dict_frame(frame)),dict_status,memory(dict_data,dict_frame(frame)),
    requires=dict_limits,ensures=dict_facts)
  let specs = [
    length_spec(),
    finish_spec(),expected_spec(),update_spec("update"),update_spec("adler32_update"),
    function_spec("header",abi_vars+["zfact"],["src",reg_vars[1],"nw"],1,before,head_result,before,
      requires="zfact && "+limits,ensures="zfact && "+limits),
    raw_spec(true),
    function_spec("trailer",abi_vars+["raw","member","zfact"],["src",reg_vars[1],"work","word(LENGTH(zout(\{raw})))"],
      1,cursor_mem(raw),"zmember_ret(\{final_})",
      memory(["zdata(buf,zout(\{final_}))","zcount(\{final_},m0)","zexpected(input,\{final_},m1)"],frame),
      requires="zfact && \{limits} && zraw_fits(input,buf,nw,\{raw}) && zkind(\{raw}) == 0 && \{final_} == zframed(input,\{raw})",
      ensures="zfact && \{limits} && zfits(input,buf,nw,\{final_})"),
    spec("inflate_dict",0),spec("dispatch_dict",10),check_spec(),
    public_spec("inflate",0,result,written,post_facts),
    public_spec("dispatch",6,result,written,post_facts),
  ]
  let roles = zlib_manifest.roles()
  specs.sort_by_key(f=>roles[f.name].ordinal)
  specs.map(f=>{ ..f,scope:"zlib",index:roles[f.name].index,ordinal:roles[f.name].ordinal })
}

///|
fn define_abi() -> Unit raise {
  def(
    "zfits",
    "zfits((input : \{bs}),(buf : \{bs}),(nw : Word[32]),res) == (!(zkind(res) == 6) && (zkind(res) == 4 → val(nw) < 4096) && LENGTH(zout(res)) <= LENGTH(buf) && (zkind(res) == 0 → !(val(nw) < 4096) && zpos(res)+4 <= LENGTH(input)))",
  )
  def(
    "zcount", "zcount(res,(m0 : Word[32])) == (if zkind(res) == 0 { word(zpos(res)+4) } else { m0 })",
  )
  def(
    "zexpected", "zexpected(input,res,(m1 : Word[32])) == (if zkind(res) == 0 { word(adler_trailer(input,zpos(res))) } else { m1 })",
  )
  def(
    "zreturn", "zreturn(input,res) == (if zkind(res) == 0 { zcheck(zout(res),word(adler_trailer(input,zpos(res)))) } else { zmember_ret(res) })",
  )
}
