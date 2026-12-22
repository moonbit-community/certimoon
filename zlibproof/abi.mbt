///|
fn finish_spec() -> FunctionSpec {
  function_spec(
    "finish",
    ["dst", "work", "out", "tag", "upper", "zfact"],
    ["dst", "word(LENGTH(out))", "work"],
    4,
    adler_mem,
    "zcheck(out,tag)",
    adler_mem,
    vectors=8,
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
let payload : String = "zraw((input : \{bs}),LENGTH((buf : \{bs})),val((nw : Word[32])),zwindow(input),2)"

///|
let payload_facts : String = "\{ready} && \{limits} && zraw_fits(input,buf,nw,\{payload})"

///|
fn functions() -> Array[FunctionSpec] raise {
  let before = memory(original,frame)
  let specs = [
    length_spec(),
    finish_spec(),
    function_spec("header",abi_vars,["src",reg_vars[1],"nw"],1,before,head_result,before,
      requires=limits,ensures=limits),
    raw_spec(true),
    function_spec("trailer",abi_vars,["src",reg_vars[1],"work","word(LENGTH(zout(\{payload})))"],
      1,cursor_mem(payload),member_result,memory(written,frame),
      requires="\{payload_facts} && zkind(\{payload}) == 0",ensures=post_facts),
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
