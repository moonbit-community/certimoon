// Writing a new width changes exactly one entry in transmission order.
// The index bound also certifies the one-byte store into scratch.

///|
fn sd_cl_write_index() -> Unit raise {
  let _ = lemma(
    "sd_cl_write_index",
    "∀ c : \{bs}, ∀ p : Num, ∀ n : Num, n < 19 → " +
    "EL(n,cl_order) < 19 && cl_width(cl_order,c,p,n+1,EL(n,cl_order)) == le_bits(c,p+3*n,3)",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("cl_order")]),
      @tactics.conv_tac(
        @equal.repeatc(
          @equal.changed_conv(
            @equal.thenc(
              @simp.rewrite_conv(ths([@lists.thm("EL_CONS")])),
              @calc_num.num_reduce_conv,
            ),
          ),
        ),
      ),
      rw([
        thm("cl_width"),
        @equal.gsym(@arith.thm("ADD_ASSOC")),
        @arith.thm("ADD_CLAUSES"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn sd_cl_other_index() -> Unit raise {
  let zero = @tactics.prove(
    tm(
      "∀ order : \{sd_ns}, ∀ c : \{bs}, ∀ p : Num, ∀ s : Num, cl_width(order,c,p,0,s) == 0",
    ),
    seq([@lists.list_induct_tac, rw([thm("cl_width")])]),
  )
  let _ = lemma(
    "sd_cl_other_index",
    "∀ order : \{sd_ns}, ∀ c : \{bs}, ∀ p : Num, ∀ n : Num, ∀ s : Num, n < LENGTH(order) && !(s == EL(n,order)) → " +
    "cl_width(order,c,p,n+1,s) == cl_width(order,c,p,n,s)",
    seq([
      @lists.list_induct_tac,
      gen,
      rw([thm("cl_width"), @lists.thm("LENGTH"), @lists.thm("EL_CONS")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @logic.have("!((n : Num)+1 == 0) && n+1-1 == n", @int.arith_tac),
      @logic.split_conjs(),
      @class.asm_cases_tac(tm("(n : Num) == 0")),
      arw([zero]),
      @class.cond_cases_tac,
      arw([zero]),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @logic.have("(n : Num)-1+1 == n", @int.asm_arith_tac),
      @tactics.first_x_assum(t => {
        guard @basics.is_forall(@kernel.concl(t)) else {
          return @tactics.no_tac
        }
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List(
              ["(c : \{bs})", "(p : Num)+3", "(n : Num)-1", "(s : Num)"].map(tm),
            ),
            t,
          ),
        )
      }),
      @tactics.undisch_tac(
        tm(
          "!((s : Num) == (if (n : Num) == 0 { (h : Num) } else { EL(n-1,(t : \{sd_ns})) }))",
        ),
      ),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_cl_new_slot() -> String {
  "REPLICATE(1,(word_zx(\{word("a")}) : Word[8]))"
}

///|
fn sd_cl_byte() -> Unit raise {
  let _ = lemma(
    "sd_cl_byte",
    "∀ a : Word[32], val(a) < 256 → val((word_zx(a) : Word[8])) == val(a)",
    seq([
      strip,
      rw([
        @words.thm("word_zx"),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_8"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
}

///|
fn sd_cl_update() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let n = "(n : Num)"
  let j = "(i : Num)"
  let old = sd_cl_merge(sd_cl_slot)
  let fresh = sd_cl_merge(sd_cl_new_slot())
  let _ = lemma(
    "sd_cl_update",
    "∀ c : \{bs}, ∀ p : Num, ∀ n : Num, ∀ a : Word[32], ∀ lo : \{bs}, ∀ slot0 : \{bs}, ∀ hi : \{bs}, " +
    "n < 19 && LENGTH(lo) == EL(n,cl_order) && LENGTH(slot0) == 1 && sd_widths(\{old},0,cl_lengths(c,p,n)) && val(a) == le_bits(c,p+3*n,3) && val(a) < 256 → " +
    "sd_widths(\{fresh},0,cl_lengths(c,p,n+1))",
    seq([
      gen,
      rw([
        thm("sd_widths"),
        thm("zbyte"),
        thm("cl_lengths"),
        @lists.thm("LENGTH_LIST_OF_SEQ"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      strip,
      @tactics.first_x_assum(t => @tactics.mp_tac(@bool.spec(tm(j), t))),
      @simp.asm_simp_tac(
        ths([
          @lists.thm("EL_LIST_OF_SEQ"),
          @lists.thm("EL_APPEND"),
          @lists.thm("LENGTH_REPLICATE"),
        ]),
      ),
      sd_fact("sd_cl_write_index", [c, p, n], arw([])),
      @class.asm_cases_tac(tm("\{j} == EL(\{n},cl_order)")),
      @tactics.try_tac(
        @logic.solve(
          seq([
            arw([
              @arith.thm("SUB_REFL"),
              arith("∀ j : Num, !(j < j)"),
              arith("0 < 1"),
            ]),
            @simp.asm_simp_tac(
              ths([thm("sd_el_fill"), thm("sd_cl_byte"), arith("0 < 1")]),
            ),
          ]),
        ),
      ),
      sd_fact(
        "sd_cl_other_index",
        ["cl_order", c, p, n, j],
        arw([thm("rfc_table_sizes")]),
      ),
      arw([]),
      @logic.have(
        "!(\{j} < EL(\{n},cl_order)) → !(\{j}-EL(n,cl_order) < 1)",
        @int.asm_arith_tac,
      ),
      @class.cond_cases_tac,
      @simp.asm_simp_tac(ths([])),
    ]),
  )
}
