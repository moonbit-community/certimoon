///|
let module_vars : String = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
fn typed(v : String) -> String {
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
let abi_vars : Array[String] = [
  "src", "dst", "work", "nw", "input", "buf", "m0", "m1",
]

///|
let limits : String = "LENGTH((input : List[Word[8]])) < 2147483648 && LENGTH((buf : List[Word[8]])) < 2147483648 && val((src : Word[32]))+LENGTH(input) <= 4294967296 && val((dst : Word[32]))+LENGTH(buf) <= 4294967296 && (!(val((nw : Word[32])) < 4096) → val((work : Word[32]))+4096 <= 4294967296)"

///|
let res : String = "zraw((input : List[Word[8]]),LENGTH((buf : List[Word[8]])),val((nw : Word[32])),(win : Num),(origin : Num),(seed : List[Word[8]]))"

///|
let member_result : String = "zmember_ret(\{res})"

///|
let raw_binders : Array[String] = abi_vars +
  ["win", "origin", "dp", "seed", "zfact"]

///|
let raw_vars : String = raw_binders.map(v => "∀ \{typed(v)}, ").join("") +
  "∀ fp : \{rty}, "

///|
let original : Array[String] = [
  "(buf : List[Word[8]])", "(m0 : Word[32])", "(m1 : Word[32])",
]

///|
fn memory(
  data : Array[String],
  fr : String,
  open_work~ : Bool = false,
  cursor~ : String? = None,
  scratch~ : String = "zroom((work : Word[32]))",
) -> String {
  let fields = if open_work {
    [cell("work", 0, data[1]), cell("work", 4, data[2])] +
    (match cursor {
      Some(v) => [cell("work", 4092, v), "zfront((work : Word[32]))"]
      None => [scratch]
    })
  } else {
    ["zmeta((nw : Word[32]),(work : Word[32]),\{data[1]},\{data[2]})"]
  }
  stars(
    [
      "pts(val((src : Word[32])),(input : \{bs}))",
      "pts(val((dst : Word[32])),\{data[0]})",
    ] +
    fields +
    ["emp"],
    fr,
  )
}

///|
let post_facts : String = "(zfact : Bool) && \{limits} && zraw_fits(input,buf,nw,\{res})"

///|
fn raw_memory(r : String, fr~ : String = frame) -> String {
  stars(
    [
      "pts(val((src : Word[32])),(input : \{bs}))",
      "pts(val((dst : Word[32])),zdata((buf : \{bs}),zout(\{r})))",
      "zraw_meta((nw : Word[32]),(work : Word[32]),(m0 : Word[32]),(m1 : Word[32]),\{r})",
      "emp",
    ],
    fr,
  )
}

///|
let source_setup : String = "origin <= LENGTH(input) && win <= 32768 && word_add((base : Word[32]),(shift : Word[32])) == dst"

///|
fn source_params(initial : Bool) -> Array[String] {
  [
    "src",
    "word((origin : Num))",
    "word(LENGTH((input : List[Word[8]])))",
    if initial {
      "base"
    } else {
      "dst"
    },
    if initial {
      "shift"
    } else {
      ""
    },
    "word(LENGTH((buf : List[Word[8]])))",
    "dp",
    "word(LENGTH((seed : List[Word[8]])))",
    "word((win : Num))",
    "work",
    "nw",
  ]
}

///|
fn raw_params() -> Array[String] {
  source_params(false)
}

///|
fn window_limit() -> String {
  "win <= 32768"
}

///|
fn fragment_name(name : String) -> String {
  "source_" + name
}

///|
let seed_limits : String = "LENGTH((seed : \{bs})) < 2147483648 && val((dp : Word[32])) + LENGTH(seed) <= 4294967296"

///|
fn raw_setup() -> String {
  seed_limits + " && " + source_setup
}

///|
let seed_frame : String = "star(pts(val((dp : Word[32])),(seed : \{bs})),\{frame})"

///|
fn define_abi() -> Unit raise {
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
  def(
    "fcount", "fcount(res,(m0 : Word[32])) == (if zkind(res) == 0 { word(zpos(res)) } else { m0 })",
  )
  let _ = lemma(
    "flate_reported",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ nw : Word[32], ∀ m0 : Word[32], ∀ res : MemberResult, zraw_fits(input,buf,nw,res) && !(val(nw) < 4096) → zreported(raw_observe(res),zmember_ret(res),zout(res),fcount(res,m0))",
    seq([
      rw([thm("zraw_fits")]),
      strip(),
      rw(["raw_observe", "zmember_ret", "fcount"].map(thm)),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([thm("zreported")])])),
      arw([thm("zreported")]),
      @int.asm_arith_tac,
    ]),
  )
}
