// The unified allocation outcome supplies the same handle consumed by public
// free, irrespective of whether this call initialized or grew the allocator.

///|
fn prove_tlsf_malloc_api_free() -> Unit raise {
  let a = block_model_args()
  a[1] = "(ms : Num)"
  let ptr = "(ptr : \{w32})"
  let frozen = malloc_start_frozen()
  let ex = page_model_variables()[2:]
    .to_owned()
    .map(x => "∃ " + x.0 + " : " + x.1 + ", ")
    .join("")
  let vars = [
    ("d", w32),
    ("n", w32),
    ("lim", "Num"),
    ("before", heap),
    ("fp", rty),
    ("vs", "List[Value]"),
    ("gs", "List[Value]"),
    ("ms", "Num"),
    ("h", heap),
  ]
  let _ = startup_lemma(
    "tlsf_full_malloc_api_free",
    page_quantify(vars) +
    "!(n == (word(0) : \{w32})) && " +
    malloc_api_post(true) +
    "(vs,gs,ms,h) → (∃ ptr : \{w32}, vs == [" +
    malloc_i(ptr) +
    "] && (" +
    ex +
    "tlsf_public_free_pre(" +
    (a + [ptr, frozen]).join(",") +
    ")(vs,gs,ms,h)))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.first_assum(th => {
        if head_name(@kernel.concl(th)) == "tlsf_full_malloc_api_post" {
          @tactics.mp_tac(
            @decl.pure_rewrite_rule(ths([thm("tlsf_full_malloc_api_post")]))(th),
          )
        } else {
          @tactics.no_tac
        }
      }),
      @decl.asm_rewrite_tac(ths([])),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      subst_vars(),
      @tactics.exists_tac(tm(ptr)),
      @decl.asm_rewrite_tac(ths([])),
      free_apply(
        @equal.beta_rule(
          inst(thm("tlsf_public_free_malloc_result"), [
            "(d : \{w32})",
            "(n : \{w32})",
            "(lim : Num)",
            "(fp : \{rty})",
            ptr,
            "(gs : List[Value])",
            "(ms : Num)",
            "(h : \{heap})",
          ]),
        ),
      ),
    ]),
  )
}
