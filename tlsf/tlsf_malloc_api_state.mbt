// One allocation contract for both a ready allocator and its zeroed startup
// suffix. The original client frame is always evaluated at lim, even on growth.

///|
fn malloc_api_args() -> Array[String] {
  [
    "(d : \{w32})",
    "(n : \{w32})",
    "(lim : Num)",
    "(before : \{heap})",
    "(fp : \{rty})",
  ]
}

///|
fn malloc_api_heap() -> String {
  "tlsf_malloc_api_heap((d : \{w32}),(lim : Num),(before : \{heap}),(fp : \{rty}))"
}

///|
fn malloc_api_post(full : Bool) -> String {
  "tlsf_" +
  (if full { "full" } else { "try" }) +
  "_malloc_api_post(" +
  malloc_api_args().join(",") +
  ")"
}

///|
fn malloc_api_abort() -> String {
  "tlsf_malloc_api_abort((d : \{w32}),(lim : Num),(before : \{heap}),(fp : \{rty}))"
}

///|
fn malloc_api_call_pre(caller : String) -> String {
  "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => lc == " +
  caller +
  " && tlsf_malloc_api_pre(" +
  malloc_api_args().join(",") +
  ")(vs,gs,ms,h)"
}

///|
fn malloc_api_call_post(full : Bool, caller : String) -> String {
  "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => lc == " +
  caller +
  " && " +
  malloc_api_post(full) +
  "(vs,gs,ms,h)"
}

///|
fn define_tlsf_malloc_api_state() -> Unit raise {
  let a = block_model_args()
  let ex = page_model_variables()[2:]
    .to_owned()
    .map(x => "∃ " + x.0 + " : " + x.1 + ", ")
    .join("")
  let hp = "(d : \{w32}),(lim : Num),(before : \{heap}),(fp : \{rty})"
  let ready = "tlsf_malloc_api_ready(" + hp + ")"
  def(
    "tlsf_malloc_api_ready",
    ready +
    " == ((gs : List[Value]) => (ms : Num) => (h : \{heap}) => ms == lim && h == before && (" +
    ex +
    "star(tlsf_allocator(" +
    a.join(",") +
    "),fp(gs,lim),h)))",
  )
  def(
    "tlsf_malloc_api_heap",
    malloc_api_heap() +
    " == ((gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    ready +
    "(gs,ms,h) || (tlsf_initialize_valid(d,lim) && tlsf_initialize_saved(d,lim,before,fp,gs,ms,h)))",
  )
  def(
    "tlsf_malloc_api_pre",
    "tlsf_malloc_api_pre(" +
    malloc_api_args().join(",") +
    ") == ((vs : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == [" +
    malloc_i("(n : \{w32})") +
    "] && val(n) <= 4160749568 && " +
    malloc_api_heap() +
    "(gs,ms,h))",
  )
  let zero = "(n : \{w32}) == word(0) && vs == [" +
    malloc_i("word(0)") +
    "] && " +
    malloc_api_heap() +
    "(gs,ms,h)"
  let success = "∃ ptr : \{w32}, !(n == word(0)) && vs == [" +
    malloc_i("(ptr : \{w32})") +
    "] && tlsf_malloc_result(d,n,lim,fp,ptr,gs,ms,h)"
  let failure = "!(n == word(0)) && vs == [" +
    malloc_i("word(4294967295)") +
    "] && tlsf_malloc_state(d,lim,fp,gs,ms,h)"
  for full in [false, true] {
    let name = "tlsf_" +
      (if full { "full" } else { "try" }) +
      "_malloc_api_post"
    def(
      name,
      malloc_api_post(full) +
      " == ((vs : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (" +
      zero +
      ") || (" +
      success +
      ")" +
      (if full { "" } else { " || (" + failure + ")" }) +
      ")",
    )
  }
  def(
    "tlsf_malloc_api_abort",
    malloc_api_abort() + " == tlsf_malloc_start_abort(" + hp + ")",
  )
}

///|
fn prove_tlsf_malloc_api_state() -> Unit raise {
  let a = block_model_args()
  let point = [("gs", "List[Value]"), ("ms", "Num"), ("h", heap)]
  let _ = startup_lemma(
    "tlsf_malloc_api_ready_model",
    page_quantify(
      page_model_variables() + [("before", heap), ("fp", rty)] + point,
    ) +
    "tlsf_malloc_ro(" +
    (a + ["(before : \{heap})", "(fp : \{rty})"]).join(",") +
    ")(gs,ms,h) → tlsf_malloc_api_ready(d,lim,before,fp,gs,ms,h)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(
        ths([thm("tlsf_malloc_ro"), thm("tlsf_malloc_api_ready")]),
      ),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      subst_vars(),
      @simp.asm_rewrite_tac(ths([])),
      seq(a[2:].to_owned().map(x => @tactics.exists_tac(tm(x)))),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
  let _ = startup_lemma(
    "tlsf_malloc_api_initialize_state",
    page_quantify(
      [("d", w32), ("lim", "Num"), ("before", heap), ("fp", rty)] + point,
    ) +
    "tlsf_initialize_valid((d : \{w32}),(lim : Num)) && tlsf_initialize_post(d,lim,before,fp,NIL,gs,ms,h) → tlsf_malloc_state(d,lim,fp,gs,ms,h)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("tlsf_malloc_start_initialized")])),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      g => {
        @tactics.strip_assume_tac(
          block_under(
            inst(thm("tlsf_initialize_limit_bounds"), [
              "(d : \{w32})",
              "(lim : Num)",
            ]),
            g,
          ),
        )(g)
      },
      free_apply(
        inst(
          thm("tlsf_malloc_frame_state"),
          malloc_start_model("(d : \{w32})", "(ms : Num)") +
          [
            "(lim : Num)",
            "(fp : \{rty})",
            "(gs : List[Value])",
            "(ms : Num)",
            "(h : \{heap})",
          ],
        ),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @int.asm_arith_tac,
    ]),
  )
  for full in [false, true] {
    let _ = startup_lemma(
      "tlsf_" + (if full { "full" } else { "try" }) + "_malloc_api_arity",
      page_quantify(
        [
          ("d", w32),
          ("n", w32),
          ("lim", "Num"),
          ("before", heap),
          ("fp", rty),
          ("vs", "List[Value]"),
        ] +
        point,
      ) +
      malloc_api_post(full) +
      "(vs,gs,ms,h) → LENGTH(vs) == 1",
      seq([
        @simp.rewrite_tac(
          ths([
            thm(
              "tlsf_" + (if full { "full" } else { "try" }) + "_malloc_api_post",
            ),
          ]),
        ),
        @tactics.repeat_tac(@tactics.strip_tac),
        subst_vars(),
        @simp.rewrite_tac(ths([@lists.thm("LENGTH")])),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
      ]),
    )
  }
}
