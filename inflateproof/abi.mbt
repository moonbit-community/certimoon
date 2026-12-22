///|
pub fn i32(x : String) -> String {
  "V_num(ConstInt32((\{x} : \{w32})))"
}

///|
pub fn hol_list(items : Array[String]) -> String {
  if items.is_empty() {
    "NIL"
  } else {
    "[" + items.join(", ") + "]"
  }
}

///|
pub fn values(xs : Array[String]) -> String {
  hol_list(xs.map(i32))
}

///|
pub let zero : String = "word(0)"

///|
let module_vars : String = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
pub let reg_vars : Array[String] = [
  "src", "word(LENGTH((input : List[Word[8]])))", "dst", "word(LENGTH((buf : List[Word[8]])))",
  "work", "nw",
]

///|
pub fn as_word(s : String) -> String {
  "(\{s} : \{w32})"
}

///|
pub fn stars(parts : Array[String], frame : String) -> String {
  parts.rev_fold(init=frame, (q, p) => "star(\{p},\{q})")
}

///|
pub fn cell(p : String, off : Int32, x : String) -> String {
  let addr = "val(\{as_word(p)})" + (if off == 0 { "" } else { " + \{off}" })
  "pts(\{addr},serialise_i32(\{as_word(x)}))"
}

///|
fn header(p : String, n : String) -> String {
  cell("word_sub(\{as_word(p)},word(4))", 0, n)
}

///|
pub let frame : String = "(fp : \{rty})(gs,ms)"

///|
pub fn region(mem : String) -> String {
  "(gs : List[Value]) => (ms : Num) => \{mem}"
}

///|
pub fn star_rules() -> Array[@kernel.Thm] {
  [thm("star_assoc"), thm("star_comm"), thm("star_left_comm")]
}

///|
pub fn specialize(th : @kernel.Thm, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), th)
}

///|
pub(all) struct FunctionSpec {
  scope : String
  index : Int
  ordinal : Int
  name : String
  vars : Array[String]
  params : Array[String]
  locals : Int32
  vectors : Int32
  pre : String
  post : String
}

///|
pub fn function_spec(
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
    scope: "",
    index: -1,
    ordinal: -1,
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
pub fn FunctionSpec::terms(self : FunctionSpec) -> Array[String] {
  self.binders().map(v => "(\{v})")
}

///|
pub fn FunctionSpec::code(self : FunctionSpec) -> String {
  self.scope + "_" + self.name + "_code"
}

///|
pub fn v128(v : String) -> String {
  "V_vec(ConstVec128((\{v} : V128)))"
}

///|
pub fn FunctionSpec::zeros(self : FunctionSpec) -> String {
  hol_list(Array::make(self.locals, i32(zero)) + Array::make(self.vectors, v128("mk_v128(word(0))")))
}

///|
pub fn FunctionSpec::body(self : FunctionSpec) -> String {
  let p = body_pre("(\{self.pre})", "args", self.zeros())
  let q = body_post("(\{self.post})")
  let vars = self.binders().map(v => "∀ \{v}, ").join("")
  "\{module_vars}\{vars}∀ args : List[Value], sl_triple_g(\{self.scope}_spec(inst),fs,tabs,inst,\{q},\{p},\{self.code()},\{q},[\{q}])"
}

///|
pub fn typed(v : String) -> String {
  let ty = match v {
    "input" | "out" | "buf" | "seed" | "dict" | "tab" | "prefix" => bs
    "upper" | "win" | "origin" | "pos" | "mask" | "nhead" | "endpos" => "Num"
    "zfact" => "Bool"
    "raw" | "member" => "MemberResult"
    _ => w32
  }
  "\{v} : \{ty}"
}

///|
pub let abi_vars : Array[String] = [
  "src", "dst", "work", "nw", "input", "buf", "m0", "m1",
]

///|
pub let limits : String = "LENGTH((input : List[Word[8]])) < 2147483648 && LENGTH((buf : List[Word[8]])) < 2147483648 && val((src : Word[32]))+LENGTH(input) <= 4294967296 && val((dst : Word[32]))+LENGTH(buf) <= 4294967296 && (!(val((nw : Word[32])) < 4096) → val((work : Word[32]))+4096 <= 4294967296)"

///|
let res : String = "zraw((input : List[Word[8]]),LENGTH((buf : List[Word[8]])),val((nw : Word[32])),(win : Num),(origin : Num),(seed : List[Word[8]]))"

///|
let member_result : String = "zmember_ret(\{res})"

///|
let raw_binders : Array[String] = abi_vars + ["win", "origin", "dp", "seed", "zfact"]

///|
let raw_vars : String = raw_binders.map(v => "∀ \{typed(v)}, ").join("") + "∀ fp : \{rty}, "

///|
pub let original : Array[String] = [
  "(buf : List[Word[8]])", "(m0 : Word[32])", "(m1 : Word[32])",
]

///|
pub fn memory(
  data : Array[String],
  fr : String,
  open_work~ : Bool = false,
  cursor~ : String? = None,
  scratch~ : String = "zroom((work : Word[32]))",
) -> String {
  let fields = if open_work {
    [cell("work", 0, data[1]), cell("work", 4, data[2])] + (match cursor {
      Some(v) => [cell("work",4092,v),"zfront((work : Word[32]))"]
      None => [scratch]
    })
  } else {
    if data.length() == 4 {
      ["zidmeta((nw : Word[32]),(work : Word[32]),\{data[1]},\{data[2]},\{data[3]},(input : \{bs}))"]
    } else { ["zmeta((nw : Word[32]),(work : Word[32]),\{data[1]},\{data[2]})"] }
  }
  stars(
    [
      "pts(val((src : Word[32])),(input : \{bs}))",
      "pts(val((dst : Word[32])),\{data[0]})",
    ] +
    fields +
    leaf_headers(),
    fr,
  )
}

///|
let post_facts : String = "(zfact : Bool) && \{limits} && zraw_fits(input,buf,nw,\{res})"

///|
pub fn raw_memory(r : String, fr~ : String = frame) -> String {
  stars(
    [
      "pts(val((src : Word[32])),(input : \{bs}))",
      "pts(val((dst : Word[32])),zdata((buf : \{bs}),zout(\{r})))",
      "zraw_meta((nw : Word[32]),(work : Word[32]),(m0 : Word[32]),(m1 : Word[32]),\{r})",
    ] + leaf_headers(), fr,
  )
}

///|
fn raw_params_for(framed : Bool) -> Array[String] {
  ["src"] + (if framed { ["word((origin : Num))"] } else { [] }) +
  reg_vars[1:4].to_owned() + ["dp","word(LENGTH((seed : \{bs})))"] +
  (if framed { ["word((win : Num))"] } else { [] }) +
  reg_vars[4:].to_owned()
}

///|
fn raw_params() -> Array[String] {
  if ranged_leaf() { range_params(false) } else { raw_params_for(active_leaf.val.unwrap().framed) }
}

///|
fn window_limit() -> String {
  if active_leaf.val.unwrap().framed && !ranged_leaf() { "win <= 32768" } else { "win <= 32768 && 32768 <= win" }
}

///|
fn fragment_name(name : String) -> String {
  if ranged_leaf() { "gzip_" + name } else if active_leaf.val is Some({ framed: true, .. }) { "zlib_" + name } else { name }
}

///|
fn raw_setup(framed : Bool) -> String {
  seed_limits + " && " + (if ranged_leaf() { range_setup } else if framed {
    "origin <= LENGTH(input) && win <= 32768"
  } else {
    "origin == 0 && win == 32768"
  })
}

///|
pub let seed_limits : String = "LENGTH((seed : \{bs})) < 2147483648 && val((dp : Word[32])) + LENGTH(seed) <= 4294967296"

///|
let seed_frame : String = "star(pts(val((dp : Word[32])),(seed : \{bs})),\{frame})"

///|
pub fn raw_spec(framed : Bool) -> FunctionSpec {
  let setup = raw_setup(framed)
  function_spec(
    "raw", raw_binders, raw_params_for(framed), if framed { 21 } else { 22 }, memory(original,seed_frame),
    member_result, raw_memory(res,fr=seed_frame),
    requires="(zfact : Bool) && \{limits} && \{setup}",
    ensures=post_facts,
  )
}

///|
fn define_abi() -> Unit raise {
  define_headers()
  prim(
    "zreported",
    (
      $|zreported(Ok(out,k),(status : Word[32]),(bytes : \{bs}),(consumed : Word[32])) == (status == word(LENGTH(out)) && bytes == out && consumed == word(k)) &&
      #|zreported(Invalid,status,bytes,consumed) == (status == word(4294967295)) &&
      #|zreported(OutputFull,status,bytes,consumed) == (status == word(4294967294)) &&
      #|zreported(UnsupportedDictionary,status,bytes,consumed) == (status == word(4294967293)) &&
      #|zreported(Exhausted,status,bytes,consumed) == false &&
      #|zreported(NeedDictionary(id),status,bytes,consumed) == (status == word(4294967291)) &&
      #|zreported(WrongDictionary(id),status,bytes,consumed) == (status == word(4294967290)) &&
      #|zreported(ChecksumMismatch,status,bytes,consumed) == (status == word(4294967289))
    ),
    on="decodeResult",
  )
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
    "zraw_fits",
    "zraw_fits((input : \{bs}),(buf : \{bs}),(nw : Word[32]),res) == (!(zkind(res) == 6) && !(zkind(res) == 3) && (zkind(res) == 4 → val(nw) < 4096) && LENGTH(zout(res)) <= LENGTH(buf) && (zkind(res) == 0 → !(val(nw) < 4096) && zpos(res) <= LENGTH(input)))",
  )
  def("zdata", "zdata(buf,(out : \{bs})) == APPEND(out,zrest(LENGTH(out),buf))")
  def(
    "zmember_ret", "zmember_ret(res) == (if zkind(res) == 0 { word(LENGTH(zout(res))) } else if zkind(res) == 2 { word(4294967294) } else if zkind(res) == 3 { word(4294967293) } else if zkind(res) == 4 { word(4294967292) } else { word(4294967295) } : Word[32])",
  )
  def(
    "zfront",
    "zfront((work : Word[32]),(h : \{heap})) == (∃ ws : \{ws_ty}, LENGTH(ws) == 1021 && arr(val(work)+8,ws,h))",
  )
  def(
    "zraw_meta",
    "zraw_meta(nw,work,m0,m1,res) == (if zkind(res) == 0 { star(\{cell("work",0,"m0")},star(\{cell("work",4,"m1")},star(\{cell("work",4092,"word(zpos(res))")},zfront(work)))) } else { zmeta(nw,work,m0,m1) })",
  )
}

///|
let abi_all : String = abi_vars.map(v => "∀ \{typed(v)}, ").join("")

///|
pub fn length_spec() -> FunctionSpec {
  let len = stars([header("p", "n")], frame)
  function_spec("length",["p","n","zfact"],["p"],0,len,"n",len,requires="zfact",ensures="zfact")
}

///|
pub fn public_spec(
  name : String,
  locals : Int,
  result : String,
  written : Array[String],
  facts : String,
) -> FunctionSpec {
  function_spec(name,abi_vars,["src","dst","work"],locals,memory(original,frame),
    result,memory(written,frame),requires=limits,ensures=facts)
}

///|
fn pick(funcs : Array[FunctionSpec], name : String) -> FunctionSpec raise {
  guard funcs.filter(f => f.name == name) is [f] else { raise Failure("missing or duplicate role " + name) }
  f
}

///|
pub let dict_limits : String = "(\{limits}) && (\{seed_limits})"

///|
pub let dict_vars : Array[String] = abi_vars + ["dp","seed"]
