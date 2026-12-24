// Recover the field or code being read from each saved command. Distinguish
// the two extra fields, since they have different effects at zero width.

///|
fn sd_cl_search_table() -> Unit raise {
  let tree = "(tree : \{sd_ns})"
  let _ = lemma(
    "sd_cl_search_table",
    "∀ state : \{bs}, ∀ tree : \{sd_ns}, 40960 <= LENGTH(state) && valid_code_tree(tree) && sd_canonical(state,640,tree,7) → " +
    "sd_alphabet(tree,7) && sd_search_table(take(230,drop(640,state)),tree,7,word(19))",
    seq([
      gen,
      rw([thm("valid_code_tree")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact(
        "sd_table_slice",
        [sd_state, "640", "230", tree, "7"],
        @int.asm_arith_tac,
      ),
      arw([thm("sd_alphabet"), thm("sd_search_table")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_token_modes() -> Unit raise {
  let s = sd_state
  let sub = "sd_at(\{s},108)"
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let reads = [
    "\{sub} == 0 && sd_code_prefix(\{s},\{c},\{p},\{q},\{ll},15)",
    "\{sub} == 2 && (∃ a : Num, sd_field_prefix(\{s},\{c},a,\{q},sd_at(state,116)))",
    "\{sub} == 3 && (∃ a : Num, sd_code_prefix(\{s},\{c},a,\{q},\{dd},15))",
    "\{sub} == 4 && (∃ a : Num, sd_field_prefix(\{s},\{c},a,\{q},sd_at(state,116)))",
  ]
  let _ = lemma(
    "sd_token_modes",
    "∀ state : \{bs}, ∀ c : \{bs}, ∀ seed : \{bs}, ∀ h : \{bs}, ∀ p : Num, ∀ q : Num, ∀ dd : \{sd_ns}, ∀ ll : \{sd_ns}, " +
    "sd_token_prefix(state,c,seed,h,NIL,p,q,dd,ll) && sd_at(state,12) == 8 && !(sd_at(state,108) == 1) → " +
    reads.map(s => "(\{s})").join(" || "),
    seq([
      gen,
      rw([thm("sd_token_prefix"), thm("sd_distance_prefix")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      arw([]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
      @tactics.first_assum(t => {
        let key = @logic.head_name(@kernel.concl(t))
        guard key == "sd_field_prefix" || key == "sd_code_prefix" else {
          return @tactics.no_tac
        }
        seq([
          @tactics.exists_tac(parts(@kernel.concl(t))[2]),
          @tactics.accept_tac(t),
        ])
      }),
    ]),
  )
}

///|
fn sd_header_modes() -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let ph = "sd_at(\{s},12)"
  let code = "cl_lengths(\{c},\{p}+3+14,sd_at(\{s},96))"
  let r = "sd_at(\{s},104)"
  let width = "if \{r} == 16 { 2 } else if \{r} == 17 { 3 } else { 7 }"
  let field = (k : String) => {
    "(∃ a : Num, sd_field_prefix(\{s},\{c},a,\{q},\{k}))"
  }
  let reads = [
    "\{ph} == 2 && \{field("3")}",
    "\{ph} == 3 && \{field("16")}",
    "\{ph} == 5 && \{field("14")}",
    "\{ph} == 6 && \{field("3")}",
    "\{ph} == 7 && \{r} == 0 && valid_code_tree(\{code}) && sd_canonical(\{s},640,\{code},7) && (∃ a : Num, sd_code_prefix(\{s},\{c},a,\{q},\{code},7))",
    "\{ph} == 7 && !(\{r} == 0) && \{field(width)}",
  ]
  let _ = lemma(
    "sd_header_modes",
    "∀ state : \{bs}, ∀ c : \{bs}, ∀ p : Num, ∀ q : Num, sd_header_prefix(state,c,p,q,NIL) && !(sd_at(state,12) == 4) → " +
    reads.map(s => "(\{s})").join(" || "),
    seq([
      gen,
      rw(
        [
          "sd_header_prefix", "sd_dynamic_prefix", "sd_stored_prefix", "sd_rle_prefix",
        ].map(thm),
      ),
      @tactics.disch_then(t => {
        let (prefix_, mode) = @bool.conj_pair(t)
        seq([@tactics.assume_tac(mode), @tactics.mp_tac(prefix_)])
      }),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          arw([]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          rw([]),
        ]),
      ),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(
        @tactics.first_assum(t => {
          guard @class.is_cond(@kernel.concl(t)) else { return @tactics.no_tac }
          @tactics.thenl(
            @class.asm_cases_tac(tm("\{r} == 0")),
            @list.List(
              [true, false].map(_ => {
                @tactics.pop_assum(u => {
                  seq([
                    @tactics.assume_tac(u),
                    @tactics.strip_assume_tac(@simp.rewrite_rule(ths([u]))(t)),
                  ])
                })
              }),
            ),
          )
        }),
      ),
      @logic.use_eqs(t => @logic.eq_of(t, "sd_at")),
      arw([]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
      @tactics.first_assum(t => {
        let key = @logic.head_name(@kernel.concl(t))
        guard key == "sd_field_prefix" || key == "sd_code_prefix" else {
          return @tactics.no_tac
        }
        seq([
          @tactics.exists_tac(parts(@kernel.concl(t))[2]),
          @tactics.accept_tac(t),
        ])
      }),
    ]),
  )
}
