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
  requires~ : String = "true",
  ensures~ : String = "true",
) -> FunctionSpec {
  let assertion = (args : Array[String], mem : String, fact : String) => {
    let pure = if fact == "true" { "" } else { "(\{fact}) && " }
    "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == \{values(args)} && \{pure}\{mem}(h)"
  }
  {
    name,
    vars,
    params,
    locals,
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
  "crc32_" + self.name + "_code"
}

///|
fn FunctionSpec::zeros(self : FunctionSpec) -> String {
  hol_list(Array::make(self.locals, i32(zero)))
}

///|
fn FunctionSpec::body(self : FunctionSpec) -> String {
  let p = body_pre("(\{self.pre})", "args", self.zeros())
  let q = body_post("(\{self.post})")
  let vars = self.binders().map(v => "∀ \{v}, ").join("")
  "\{module_vars}\{vars}∀ args : List[Value], sl_triple_g(crc32_spec(inst),fs,tabs,inst,\{q},\{p},\{self.code()},\{q},[\{q}])"
}

///|
fn typed(v : String) -> String {
  let ty = match v {
    "input" | "buf" => bs
    "fact" => "Bool"
    _ => w32
  }
  "\{v} : \{ty}"
}

///|
let init_len = "word(LENGTH((buf : \{bs})))"

///|
let short = "LENGTH((buf : \{bs})) < 8192"

///|
let init_result = "(if \{short} { word(4294967292) } else { word(0) } : Word[32])"

///|
let written = "(if \{short} { buf } else { APPEND(words_bytes(crc_slices),drop(8192,buf)) })"

///|
let init_limits = "LENGTH((buf : \{bs})) < 2147483648 && val((t : Word[32]))+LENGTH(buf) <= 4294967296"

///|
let update_limits = "LENGTH((input : \{bs})) < 2147483648 && val((off : Word[32]))+val((n : Word[32])) <= LENGTH(input) && val((src : Word[32]))+LENGTH(input) <= 4294967296 && val((t : Word[32]))+8192 <= 4294967296"

///|
let update_result = "crc32_public(c,take(val((n : Word[32])),drop(val((off : Word[32])),input)))"

///|
fn init_mem(data : String, fr : String) -> String {
  stars(["pts(val((t : Word[32])),\{data})",header("t",init_len)],fr)
}

///|
fn update_mem(fr : String) -> String {
  stars(["arr(val((t : Word[32])),crc_slices)","pts(val((src : Word[32])),(input : \{bs}))"],fr)
}

///|
fn functions() -> Array[FunctionSpec] raise {
  let len = stars([header("p","n")],frame)
  let specs = [function_spec("length",["p","n","fact"],["p"],0,len,"n",len,
    requires="fact",ensures="fact")]
  for name in ["init","prepare","fill"] {
    let raw = name == "fill"
    specs.push(function_spec(name,["t","buf"],if raw { ["t",init_len] } else { ["t"] },
      if raw { 2 } else { 0 },init_mem("buf",frame),init_result,init_mem(written,frame),requires=init_limits))
  }
  for name in ["update","stream","fold"] {
    let args = ["c","src","off","n","t"]
    specs.push(function_spec(name,args+["input"],args,0,update_mem(frame),update_result,update_mem(frame),requires=update_limits))
  }
  let roles = crc32_manifest.roles()
  specs.sort_by_key(f => roles[f.name].ordinal)
  specs
}
