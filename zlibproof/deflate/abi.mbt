///|
let module_vars : String = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
fn header(p : String, n : String) -> String {
  cell("word_sub(\{as_word(p)},word(4))", 0, n)
}

///|
priv struct FunctionSpec {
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
fn FunctionSpec::terms(self : FunctionSpec) -> Array[String] {
  self.binders().map(v => "(\{v})")
}

///|
fn FunctionSpec::code(self : FunctionSpec) -> String {
  "enc_" + self.native_name() + "_code"
}

///|
fn FunctionSpec::zeros(self : FunctionSpec) -> String {
  hol_list(Array::make(self.locals, i32(zero)) + Array::make(self.vectors, v128("mk_v128(word(0))")))
}

///|
fn FunctionSpec::body(self : FunctionSpec) -> String {
  let p = body_pre("(\{self.pre})", "args", self.zeros())
  let q = body_post("(\{self.post})")
  let vars = self.binders().map(v => "∀ \{v}, ").join("")
  "\{module_vars}\{vars}∀ args : List[Value], sl_triple_g(\{self.scope}_spec(inst),fs,tabs,inst,\{q},\{p},\{self.code()},\{q},[\{q}])"
}

///|
fn typed(v : String) -> String {
  let ty = match v {
    "input" | "out" | "buf" | "seed" | "dict" | "tab" | "prefix" => bs
    "upper" | "win" | "origin" | "pos" | "mask" | "nhead" | "endpos" => "Num"
    "zfact" | "stop" | "allow" => "Bool"
    "ls" | "ll" | "dl" | "cl" => "List[Num]"
    "d" | "inputsize" | "fixedbits" | "headerbits" | "nr" => "Num"
    "cmds" | "pool" | "headerw" => word_list
    "numhdr" => "Num"
    "fields" => fast_fields_ty
    "carry" | "rembits" => "Num"
    "hist" | "wire" | "lead" => bs
    "links" | "links0" | "before_links" | "tape0" | "heads0" | "before_tape" | "before_heads" | "before_scratch" | "frontws" | "bins" | "endws" | "weights" | "weights0" | "runsw" | "fields0" | "scratch" | "scratch0" | "tape" | "slots" => word_list
    "nw" | "idx" | "lower" | "leaves" | "size" | "nl" | "nd" | "nc" | "id" | "hlen" | "flag" => "Num"
    "head" | "suffix" | "xs" => bs
    _ => w32
  }
  "\{v} : \{ty}"
}

///|
fn length_spec() -> FunctionSpec {
  let len = stars([header("p", "n")], frame)
  function_spec("length",["p","n","zfact"],["p"],0,len,"n",len,requires="zfact",ensures="zfact")
}

///|
fn pick(funcs : Array[FunctionSpec], name : String) -> FunctionSpec raise {
  guard funcs.filter(f => f.name == name) is [f] else { raise Failure("missing or duplicate role " + name) }
  f
}

///|
/// Multiple contracts for one native share its extracted code equation.
fn FunctionSpec::native_name(self : FunctionSpec) -> String {
  self.name.replace_all(old="fast_",new="").replace_all(old="std_",new="")
}
