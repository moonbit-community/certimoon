///|
fn i32(x : String) -> String {
  "V_num(ConstInt32((\{x} : \{w32})))"
}

///|
fn hol_list(items : Array[String]) -> String {
  if items.is_empty() {
    "NIL"
  } else {
    "[" + items.join(", ") + "]"
  }
}

///|
fn values(xs : Array[String]) -> String {
  hol_list(xs.map(i32))
}

///|
let zero : String = "word(0)"

///|
let module_vars : String = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
let reg_vars : Array[String] = [
  "src", "word(LENGTH((input : List[Word[8]])))", "dst", "word(LENGTH((buf : List[Word[8]])))",
  "work", "nw",
]

///|
fn as_word(s : String) -> String {
  "(\{s} : \{w32})"
}

///|
fn stars(parts : Array[String], frame : String) -> String {
  parts.rev_fold(init=frame, (q, p) => "star(\{p},\{q})")
}

///|
fn cell(p : String, off : Int32, x : String) -> String {
  let addr = "val(\{as_word(p)})" + (if off == 0 { "" } else { " + \{off}" })
  "pts(\{addr},serialise_i32(\{as_word(x)}))"
}

///|
fn header(p : String, n : String) -> String {
  cell("word_sub(\{as_word(p)},word(4))", 0, n)
}

///|
let frame : String = "(fp : \{rty})(gs,ms)"

///|
fn region(mem : String) -> String {
  "(gs : List[Value]) => (ms : Num) => \{mem}"
}

///|
fn star_rules() -> Array[@kernel.Thm] {
  [thm("star_assoc"), thm("star_comm"), thm("star_left_comm")]
}

///|
fn specialize(th : @kernel.Thm, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), th)
}

///|
priv struct FunctionSpec {
  name : String
  vars : Array[String]
  params : Array[String]
  locals : Int32
  vectors : Int32
  pre : String
  post : String
}

///|
fn function_spec(
  name : String,
  vars : Array[String],
  params : Array[String],
  locals : Int32,
  before : String,
  ret : String,
  after : String,
  vectors~ : Int32 = 0,
  requires~ : String = "true",
  ensures~ : String = "true",
) -> FunctionSpec {
  let assertion = (args : Array[String], mem : String, fact : String) => {
    "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == \{values(args)} && (\{fact}) && \{mem}(h)"
  }
  {
    name,
    vars,
    params,
    locals,
    vectors,
    pre: assertion(params, before, requires),
    post: assertion([ret], after, ensures),
  }
}

///|
fn FunctionSpec::binders(self : FunctionSpec) -> Array[String] {
  self.vars.map(typed) + ["fp : \{rty}"]
}

///|
fn FunctionSpec::terms(self : FunctionSpec) -> Array[String] {
  self.binders().map(v => "(\{v})")
}

///|
fn FunctionSpec::code(self : FunctionSpec) -> String {
  "zlib_" + self.name + "_code"
}

///|
fn v128(v : String) -> String {
  "V_vec(ConstVec128((\{v} : V128)))"
}

///|
fn FunctionSpec::zeros(self : FunctionSpec) -> String {
  hol_list(Array::make(self.locals, i32(zero)) + Array::make(self.vectors, v128(vec_zero)))
}

///|
fn FunctionSpec::body(self : FunctionSpec) -> String {
  let p = body_pre("(\{self.pre})", "args", self.zeros())
  let q = body_post("(\{self.post})")
  let vars = self.binders().map(v => "∀ \{v}, ").join("")
  "\{module_vars}\{vars}∀ args : List[Value], sl_triple_g(zlib_spec(inst),fs,tabs,inst,\{q},\{p},\{self.code()},\{q},[\{q}])"
}

///|
fn typed(v : String) -> String {
  let ty = match v {
    "input" | "out" | "buf" => bs
    "upper" => "Num"
    "zfact" => "Bool"
    _ => w32
  }
  "\{v} : \{ty}"
}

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
let abi_vars : Array[String] = [
  "src", "dst", "work", "nw", "input", "buf", "m0", "m1",
]

///|
let zvars : String = abi_vars.map(v => "∀ \{typed(v)}, ").join("") +
  "∀ fp : \{rty}, "

///|
let limits : String = "LENGTH((input : List[Word[8]])) < 2147483648 && LENGTH((buf : List[Word[8]])) < 2147483648 && val((src : Word[32]))+LENGTH(input) <= 4294967296 && val((dst : Word[32]))+LENGTH(buf) <= 4294967296 && (!(val((nw : Word[32])) < 4096) → val((work : Word[32]))+4096 <= 4294967296)"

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
let original : Array[String] = [
  "(buf : List[Word[8]])", "(m0 : Word[32])", "(m1 : Word[32])",
]

///|
fn memory(
  data : Array[String],
  fr : String,
  open_work~ : Bool = false,
  scratch~ : String = "zroom((work : Word[32]))",
) -> String {
  let fields = if open_work {
    [cell("work", 0, data[1]), cell("work", 4, data[2]), scratch]
  } else {
    ["zmeta((nw : Word[32]),(work : Word[32]),\{data[1]},\{data[2]})"]
  }
  stars(
    [
      "pts(val((src : Word[32])),(input : \{bs}))",
      "pts(val((dst : Word[32])),\{data[0]})",
    ] +
    fields +
    headers(),
    fr,
  )
}

///|
let post_facts : String = "\{limits} && zfits(input,buf,nw,\{res})"

///|
fn functions() -> Array[FunctionSpec] raise {
  let len = stars([header("p", "n")], frame)
  let args = ["src", "dst", "work"]
  let before = memory(original, frame)
  let after = memory(written, frame)
  let specs = [
    function_spec(
      "length",
      ["p", "n", "zfact"],
      ["p"],
      0,
      len,
      "n",
      len,
      requires="zfact",
      ensures="zfact",
    ),
    finish_spec(),
    function_spec(
      "member",
      abi_vars,
      reg_vars,
      23,
      before,
      member_result,
      after,
      requires=limits,
      ensures=post_facts,
    ),
    function_spec(
      "inflate",
      abi_vars,
      args,
      0,
      before,
      result,
      after,
      requires=limits,
      ensures=post_facts,
    ),
    function_spec(
      "dispatch",
      abi_vars,
      args,
      1,
      before,
      result,
      after,
      requires=limits,
      ensures=post_facts,
    ),
  ]
  let roles = zlib_manifest.roles()
  specs.sort_by_key(f => roles[f.name].ordinal)
  specs
}

///|
fn define_abi() -> Unit raise {
  define_headers()
  def(
    "zcheck", "zcheck(out,(tag : Word[32])) == (if tag == word(adler32(out)) { word(LENGTH(out)) } else { word(4294967295) } : Word[32])",
  )
  def(
    "zroom",
    "zroom((work : Word[32]),(h : \{heap})) == (∃ ws : \{ws_ty}, LENGTH(ws) == 1022 && arr(val(work)+8,ws,h))",
  )
  def(
    "zmeta",
    "zmeta((nw : Word[32]),(work : Word[32]),(m0 : Word[32]),(m1 : Word[32])) == (if val(nw) < 4096 { emp } else { star(\{cell("work",0,"m0")},star(\{cell("work",4,"m1")},zroom(work))) })",
  )
  def(
    "zfits",
    "zfits((input : \{bs}),(buf : \{bs}),(nw : Word[32]),res) == (!(zkind(res) == 6) && (zkind(res) == 4 → val(nw) < 4096) && LENGTH(zout(res)) <= LENGTH(buf) && (zkind(res) == 0 → !(val(nw) < 4096) && zpos(res)+4 <= LENGTH(input)))",
  )
  def("zdata", "zdata(buf,(out : \{bs})) == APPEND(out,zrest(LENGTH(out),buf))")
  def(
    "zcount", "zcount(res,(m0 : Word[32])) == (if zkind(res) == 0 { word(zpos(res)+4) } else { m0 })",
  )
  def(
    "zexpected", "zexpected(input,res,(m1 : Word[32])) == (if zkind(res) == 0 { word(adler_trailer(input,zpos(res))) } else { m1 })",
  )
  def(
    "zmember_ret", "zmember_ret(res) == (if zkind(res) == 0 { word(LENGTH(zout(res))) } else if zkind(res) == 2 { word(4294967294) } else if zkind(res) == 3 { word(4294967293) } else if zkind(res) == 4 { word(4294967292) } else { word(4294967295) } : Word[32])",
  )
  def(
    "zreturn", "zreturn(input,res) == (if zkind(res) == 0 { zcheck(zout(res),word(adler_trailer(input,zpos(res)))) } else { zmember_ret(res) })",
  )
}

///|
let abi_all : String = abi_vars.map(v => "∀ \{typed(v)}, ").join("")
