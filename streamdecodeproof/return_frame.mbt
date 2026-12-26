// Modular contract for raw_body (function 17): borrows only state, src, and dst
// alongside an arbitrary caller frame fp, and returns the exact raw answer.

///|
fn sd_dst_image(y : String) -> String {
  let dest = "(dst0 : \{bs})"
  let off = "val(\{word("off")})"
  "APPEND(take(\{off},\{dest}),APPEND(\{y},drop(\{off}+LENGTH(\{y}),\{dest})))"
}

///|
fn sd_raw_cells(xs : String, y : String) -> Array[String] {
  [
    "pts(val(\{word("p")}),\{xs})",
    "pts(val(\{word("src")}),(input : \{bs}))",
    "pts(val(\{word("dst")}),\{sd_dst_image(y)})",
  ]
}

///|
let sd_raw_frame : String = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => ms == (ms0 : Num) && (fp : \{rty})(gs,ms,h)"

///|
fn sd_raw_mem(xs : String, y : String) -> String {
  region(sd_raw_cells(xs, y)).replace_all(
    old="(fp : \{rty})",
    new="(" + sd_raw_frame + ")",
  )
}

///|
let sd_raw_ready : String = "40960 <= LENGTH((state : \{bs})) && val(\{word("p")})+LENGTH(state) <= 4294967296 && val(p)+40960 <= (ms0 : Num) && " +
  "LENGTH((input : \{bs})) < 2147483648 && val(\{word("src")})+LENGTH(input) <= 4294967296 && val(src)+LENGTH(input) <= ms0 && val(\{word("i")})+val(\{word("n")}) <= LENGTH(input) && " +
  "LENGTH((dst0 : \{bs})) < 2147483648 && val(\{word("dst")})+LENGTH(dst0) <= 4294967296 && val(dst)+LENGTH(dst0) <= ms0 && val(\{word("off")})+val(\{word("cap")}) <= LENGTH(dst0) && " +
  "val(\{word("eof")}) <= 1 && sd_running_rep(state,(v : StreamDecState))"

///|
fn sd_raw_contract_vars() -> Array[String] {
  sd_raw_regs.map(x => x + " : Word[32]") +
  [
    "state : " + bs,
    "input : " + bs,
    "dst0 : " + bs,
    "v : StreamDecState",
    "ms0 : Num",
    "fp : " + rty,
  ]
}

///|
fn sd_raw_contract_terms() -> Array[String] {
  sd_raw_contract_vars().map(v => "(\{v})")
}

///|
fn sd_raw_contract_defs() -> Unit raise {
  let args = sd_raw_contract_terms().join(",")
  let pre_mem = sd_raw_mem(sd_state, "(NIL : \{bs})")
  def(
    "sd_raw_pre",
    "sd_raw_pre(\{args}) == ((args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "args == \{values(sd_raw_regs)} && (\{sd_raw_ready}) && (\{pre_mem})(gs,ms,h))",
  )
  let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
  let post_mem = sd_raw_mem("(next : \{bs})", "(y : \{bs})")
  def(
    "sd_raw_post",
    "sd_raw_post(\{args}) == ((res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "∃ code : Word[32], ∃ next : \{bs}, ∃ x : \{bs}, ∃ y : \{bs}, " +
    "res == \{values(["code"])} && " +
    "sd_raw_answer(sd_rep,(state : \{bs}),(v : StreamDecState),\{chunk},val(\{word("cap")}),val(\{word("eof")}) == 1,val(code),next,x,y) && " +
    "(\{post_mem})(gs,ms,h))",
  )
}

///|
fn sd_raw_return_sassn() -> @kernel.Term raise {
  let args = sd_raw_contract_terms().join(",")
  tm(@logic.body_post("sd_raw_post(\{args})"))
}

///|
fn sd_live_cells(xs : String, y : String) -> Array[String] {
  let cells = sd_control_data(xs)
  cells[4] = "pts(val(\{word("dst")}),\{sd_dst_image(y)})"
  cells
}

///|
fn sd_return_frame() -> Unit raise {
  let y = "(y : \{bs})"
  let x = "(x : \{bs})"
  let off = word("off")
  let dst = "(dst0 : \{bs})"
  let cap = word("cap")
  let image = sd_dst_image(y)
  let _ = lemma(
    "sd_dst_length",
    "∀ dst0 : \{bs}, ∀ off : Word[32], ∀ cap : Word[32], ∀ y : \{bs}, val(off)+val(cap) <= LENGTH(dst0) && LENGTH(y) <= val(cap) → LENGTH(\{image}) == LENGTH(dst0)",
    seq([
      strip,
      @logic.have("val(\{off}) <= LENGTH(\{dst})", @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths([
          @lists.thm("LENGTH_APPEND"),
          thm("length_take"),
          thm("length_drop"),
        ]),
      ),
      @int.asm_arith_tac,
    ]),
  )
  let next = "(next : \{bs})"
  let code = word("code")
  let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
  let result = tm(
    "st(\{values([code])},(locals : List[Value]),\{sd_raw_mem(next,y)})",
  )
  let ready = tm(
    "sd_raw_answer(sd_rep,\{sd_state},(v : StreamDecState),\{chunk},val(\{cap}),val(\{word("eof")}) == 1,val(\{code}),\{next},\{x},\{y})",
  )
  let conclusion = @basics.list_mk_icomb(
    "sd_entails",
    @list.List([result, sd_raw_return_sassn()]),
  )
  let step = @bool.mk_imp(ready, conclusion)
  let _ = @logic.lemma_term(
    "sd_return_frame",
    @bool.list_mk_forall(@kernel.frees(step), step),
    seq([
      gen,
      @tactics.disch_tac,
      rw([thm("sd_entails"), thm("st"), thm("sd_raw_post")]),
      @logic.beta_goal(),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_witness([code, next, x, y]),
      arw([]),
    ]),
    kind="theorem",
  )
}
