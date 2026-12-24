// A run can cross the literal/distance boundary. Prove the whole
// staged prefix first and split both lists at HLIT only at completion.

///|
fn sd_run_buffer_split() -> Unit raise {
  let x = "(buf : \{bs})"
  let i = "(i : Num)"
  let k = "(k : Num)"
  let sub = "drop(\{i},\{x})"
  let _ = lemma(
    "sd_run_buffer_split",
    "∀ buf : \{bs}, ∀ i : Num, ∀ k : Num, i+k <= LENGTH(buf) → " +
    "(∃ pre : \{bs}, ∃ old : \{bs}, ∃ rest : \{bs}, LENGTH(pre) == i && LENGTH(old) == k && buf == APPEND(pre,APPEND(old,rest)))",
    seq([
      gen,
      @tactics.disch_tac,
      sd_witness(["take(\{i},\{x})", "take(\{k},\{sub})", "drop(\{k},\{sub})"]),
      rw([at("bulk_join", [sub, k]), at("bulk_join", [x, i])]),
      sd_fact("length_take", [x, i], @int.asm_arith_tac),
      sd_fact(
        "length_take",
        [sub, k],
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      arw([]),
    ]),
  )
}

///|
fn sd_run_width_head() -> Unit raise {
  let _ = lemma(
    "sd_run_width_head",
    "∀ pre : \{bs}, ∀ rest : \{bs}, ∀ lens : \{sd_ns}, LENGTH(pre) == LENGTH(lens) → " +
    "(sd_widths(APPEND(pre,rest),0,lens) == sd_widths(pre,0,lens))",
    seq([
      strip,
      rw([
        thm("sd_widths"),
        thm("zbyte"),
        @arith.thm("ADD_CLAUSES"),
        @lists.thm("EL_APPEND"),
      ]),
      @tactics.ap_term_tac,
      @tactics.abs_tac,
      arw([]),
      @class.cond_cases_tac,
      arw([]),
    ]),
  )
}

///|
fn sd_run_width_fill() -> Unit raise {
  let _ = lemma(
    "sd_run_width_fill",
    "∀ a : Word[32], ∀ k : Num, val(a) <= 15 → " +
    "sd_widths(REPLICATE(k,(word_zx(a) : Word[8])),0,REPLICATE(k,val(a)))",
    seq([
      gen,
      rw([
        thm("sd_widths"),
        thm("zbyte"),
        @lists.thm("LENGTH_REPLICATE"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      strip,
      sd_fact("sd_cl_byte", [word("a")], @int.asm_arith_tac),
      @simp.asm_simp_tac(ths([thm("sd_el_fill")])),
    ]),
  )
}

///|
fn sd_run_width_split() -> Unit raise {
  let _ = lemma(
    "sd_run_width_split",
    "∀ ls : \{bs}, ∀ ds : \{bs}, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, " +
    "LENGTH(ls) == LENGTH(ll) && sd_widths(APPEND(ls,ds),0,APPEND(ll,dd)) → sd_widths(ls,0,ll) && sd_widths(ds,0,dd)",
    seq([
      gen,
      rw([
        thm("sd_widths"),
        thm("zbyte"),
        @lists.thm("LENGTH_APPEND"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.conj_tac,
      strip,
      @tactics.first_x_assum(t => {
        guard @basics.is_forall(@kernel.concl(t)) else {
          return @tactics.no_tac
        }
        seq([
          @tactics.mp_tac(@bool.spec(tm("(i : Num)"), t)),
          @tactics.mp_tac(@bool.spec(tm("LENGTH(\{sd_ll})+(i : Num)"), t)),
        ])
      }),
      arw([
        @lists.thm("EL_APPEND"),
        arith("∀ x : Num, ∀ y : Num, x+y-x == y"),
        arith("∀ x : Num, ∀ y : Num, !(x+y < x)"),
      ]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_run_previous() -> Unit raise {
  let i = "(i : Num)"
  let lens = "(lens : \{sd_ns})"
  let _ = lemma(
    "sd_run_previous",
    "∀ i : Num, ∀ pre : \{bs}, ∀ pad : Word[8], ∀ lens : \{sd_ns}, " +
    "sd_widths(pre,0,lens) && LENGTH(lens) == i && !(i == 0) → val((word_zx(EL(i,APPEND([pad],pre))) : Word[32])) == LAST(lens)",
    seq([
      gen,
      rw([
        thm("sd_widths"),
        thm("zbyte"),
        @arith.thm("ADD_CLAUSES"),
        thm("val_byte_zx"),
      ]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "!(\{lens} == NIL)",
        seq([
          @tactics.disch_tac,
          @tactics.undisch_tac(tm("LENGTH(\{lens}) == \{i}")),
          arw([@lists.thm("LENGTH")]),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.have(
        "!(\{i} < SUC(0)) && i-1 < LENGTH(\{lens}) && i-SUC(0) == i-1",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(
        ths([
          @lists.thm("LAST_EL"),
          @lists.thm("EL_APPEND"),
          @lists.thm("LENGTH"),
        ]),
      ),
      @tactics.first_assum(t => @tactics.mp_tac(@bool.spec(tm("\{i}-1"), t))),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_run_tables() -> Unit raise {
  let raw = "(raw : \{bs})"
  let lens = "(lens : \{sd_ns})"
  let n = "val(\{word("nl")})"
  let m = "val(\{word("nd")})"
  let ls = "take(\{n},\{raw})"
  let ds = "drop(\{n},\{raw})"
  let ll = "widths_take(\{n},\{lens})"
  let dd = "widths_drop(\{n},\{lens})"
  let pre = tm(
    "val(\{word("p")})+40960 <= 4294967296 && 257 <= \{n} && \{n} <= 286 && 1 <= \{m} && \{m} <= 32 && " +
    "LENGTH(\{sd_lrows}) == 768 && LENGTH(\{sd_drows}) == 256 && LENGTH(\{raw}) == \{n}+\{m} && LENGTH(\{lens}) == \{n}+\{m} && " +
    "sd_widths(raw,0,lens) && ALL((w : Num) => w <= 15,lens)",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let nums = sd_numbers(f)
  let solve = (g : @kernel.Term) => sd_arithmetic(nums, g)
  let w = sd_fields(sd_apply(at("sd_split_widths", [n, lens]), nums, solve~))
  let b = at("bulk_join", [raw, n])
  let eqs = [b, w[0]].map(t => {
    if @logic.eq_of(@kernel.concl(t), "APPEND") ||
      @logic.head_name(@equal.lhs(@kernel.concl(t))) == "APPEND" {
      @equal.sym(t)
    } else {
      t
    }
  })
  let len = sd_apply(at("length_take", [raw, n]), nums, solve~)
  let sz = [len, at("length_drop", [raw, n])] + w[1:].to_owned()
  let widths = sd_fields(
    sd_apply(
      at("sd_run_width_split", [ls, ds, ll, dd]),
      [@equal.subs(ths(eqs), f[9])],
      solve=g => sd_arithmetic(nums + sz, g),
    ),
  )
  let all = sd_fields(
    @simp.rewrite_rule(ths([@lists.thm("ALL_APPEND")]))(
      @equal.subs(ths(eqs), f[10]),
    ),
  )
  let ok = sd_apply(at("sd_tables_correct", [ls, ll, dd]), widths, solve=g => {
    sd_arithmetic(nums + sz, g)
  })
  let addrs = [
    @bool.mp(at("sd_parse_addresses", [word("p")]), f[0]),
    sd_apply(at("sd_run_address", [word("p"), word("nl")]), nums, solve~),
  ]
  let ex = tm(
    "∃ ls : \{bs}, ∃ ds : \{bs}, ∃ ll : \{sd_ns}, ∃ dd : \{sd_ns}, \{raw} == APPEND(ls,ds) && \{lens} == APPEND(ll,dd) && " +
    "(\{sd_table_guard}) && ((\{sd_table_good}) == (valid_litlen_tree(ll) && valid_distance_tree(dd)))",
  )
  let res = sd_under(
    ex,
    [],
    seq([
      sd_witness([ls, ds, ll, dd]),
      g => {
        let proof = sd_fill(g.1, eqs + widths + all + [ok], goal => {
          sd_under(goal, nums + sz, seq([rw(addrs), @int.asm_arith_tac]))
        })
        @tactics.accept_tac(proof)(g)
      },
    ]),
  )
  let answer = @bool.gen_all(@bool.disch(pre, res))
  sd_closed("sd_run_tables", @kernel.concl(answer), answer)
}
