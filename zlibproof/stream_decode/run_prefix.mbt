// A committed code-length run has consumed a complete symbol and,
// for repeats, the extra bits. It can be replayed on any extension.

///|
fn sd_run_last_width() -> Unit raise {
  let lens = "(lens : \{sd_ns})"
  let _ = lemma(
    "sd_run_last_width",
    "∀ lens : \{sd_ns}, ALL((w : Num) => w <= 15,lens) && !(LENGTH(lens) == 0) → LAST(lens) <= 15",
    seq([
      gen,
      rw([@equal.gsym(@lists.thm("ALL_EL"))]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "!(\{lens} == NIL)",
        seq([
          @tactics.disch_tac,
          @tactics.undisch_tac(tm("!(LENGTH(\{lens}) == 0)")),
          arw([@lists.thm("LENGTH")]),
        ]),
      ),
      @simp.asm_simp_tac(ths([@lists.thm("LAST_EL")])),
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_run_shape() -> Unit raise {
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let b = "(b : Num)"
  let lens = "(lens : \{sd_ns})"
  let sym = "(sym : Num)"
  let width = "(width : Num)"
  let pre = "read_run(\{c},\{lens},(\{sym},\{b})) == ((q : Num),(num : Num),\{width}) && 0 < num"
  let result = "0 < b && q == b+sd_repeat_bits(sym) && (b <= 8*LENGTH(c) → q <= 8*LENGTH(c)) && " +
    "(ALL((w : Num) => w <= 15,lens) → width <= 15) && read_run(APPEND(c,\{z}),lens,(sym,b)) == (q,num,width)"
  let rules = [
    @lists.thm("LENGTH_APPEND"),
    thm("read_run"),
    thm("length_run"),
    thm("in_bits"),
    @pair.thm("FST"),
    @pair.thm("SND"),
    @pair.thm("PAIR_EQ"),
  ]
  sd_all(
    "sd_run_shape",
    "\{pre} → \{result}",
    seq([
      gen,
      @simp.pure_once_rewrite_tac(ths([thm("read_run")])),
      rw([@pair.thm("FST"), @pair.thm("SND")]),
      @tactics.disch_then(t => {
        let (eq, positive) = @bool.conj_pair(t)
        seq([
          @tactics.assume_tac(positive),
          @tactics.mp_tac(@simp.rewrite_rule(ths(rules))(eq)),
          @tactics.repeat_tac(@class.cond_cases_tac),
          rw([@pair.thm("PAIR_EQ")]),
          @tactics.disch_tac,
          @logic.split_conjs(),
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          @tactics.mp_tac(at("sd_run_last_width", [lens])),
          arw(rules + [thm("sd_repeat_bits"), @lists.thm("LENGTH_APPEND")]),
          @tactics.repeat_tac(
            seq([
              @class.cond_cases_tac,
              @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
            ]),
          ),
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          @tactics.first(
            @list.List(
              ["7", "3", "2"].map(n => {
                @logic.solve(
                  seq([
                    sd_fact("dec_prefix_bits", [n, c, z, b], @int.asm_arith_tac),
                    arw([]),
                    @tactics.disch_tac,
                    arw([]),
                    @int.asm_arith_tac,
                  ]),
                )
              }),
            ),
          ),
        ])
      }),
    ]),
  )
}

///|
fn sd_run_extend() -> Unit raise {
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let a = "(a : Num)"
  let lens = "(lens : \{sd_ns})"
  let tree = "(tree : \{sd_ns})"
  let tok = "decode_symbol(\{c},\{a},\{tree},7)"
  let full = "decode_symbol(APPEND(\{c},\{z}),\{a},\{tree},7)"
  let pre = tm(
    "read_run(\{c},\{lens},\{tok}) == ((q : Num),(num : Num),(width : Num)) && 0 < num && ALL((w : Num) => w <= 15,lens)",
  )
  let inputs = sd_fields(@kernel.assume_rule(pre))
  let shape = @simp.pure_rewrite_rule(ths([@pair.thm("PAIR")]))(
    sd_instance("sd_run_shape", [
      ("(sym : Num)", "FST(\{tok})"),
      ("(b : Num)", "SND(\{tok})"),
    ]),
  )
  let f = sd_fields(sd_apply(shape, inputs))
  let ext = @simp.pure_rewrite_rule(ths([@pair.thm("PAIR")]))(
    at("sd_symbol_extension", [c, z, a, tree, "7", "FST(\{tok})", "SND(\{tok})"]),
  )
  let progress = sd_fields(sd_apply(ext, f, solve=g => sd_under(g, [], rw([]))))
  let result = sd_under(
    tm(
      "\{a} < (q : Num) && q <= 8*LENGTH(\{c}) && (width : Num) <= 15 && read_run(APPEND(c,\{z}),\{lens},\{full}) == (q,(num : Num),width)",
    ),
    [f[1], progress[0]],
    seq([
      rw([
        progress[2],
        f[4],
        @bool.mp(f[2], progress[1]),
        @bool.mp(f[3], inputs[2]),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  let checked = @bool.gen_all(@bool.disch(pre, result))
  sd_closed("sd_run_extend", @kernel.concl(checked), checked)
}

///|
fn sd_widths_repeat() -> Unit raise {
  let _ = lemma(
    "sd_widths_repeat",
    "∀ n : Num, ∀ w : Num, w <= 15 → ALL((v : Num) => v <= 15,REPLICATE(n,w))",
    seq([
      @nums.induct_tac,
      rw([@lists.thm("REPLICATE"), @lists.thm("ALL")]),
      strip,
      arw([]),
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      arw([]),
    ]),
  )
}

///|
fn sd_runs_replay() -> Unit raise {
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let p = "(p : Num)"
  let a = "(a : Num)"
  let prev = "(prev : \{sd_ns})"
  let tree = "(tree : \{sd_ns})"
  let target = "(target : Num)"
  let k = "(k : Num)"
  let _ = lemma(
    "sd_runs_replay",
    "∀ k : Num, ∀ c : \{bs}, ∀ z : \{bs}, ∀ p : Num, ∀ tree : \{sd_ns}, ∀ target : Num, ∀ q : Num, ∀ lens : \{sd_ns}, " +
    "sd_runs(k,c,p,tree,target,q,lens) → p <= q && ALL((w : Num) => w <= 15,lens) && sd_runs(k,APPEND(c,z),p,tree,target,q,lens)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          rw([thm("sd_runs")]),
          strip,
          arw([@lists.thm("ALL")]),
          @int.asm_arith_tac,
        ]),
        seq([
          gen,
          @tactics.disch_then(h => {
            let ex = @simp.pure_once_rewrite_rule(ths([thm("sd_runs")]))(h)
            @tactics.strip_assume_tac(ex)
          }),
          @tactics.first_assum(t => {
            guard @basics.is_forall(@kernel.concl(t)) else {
              return @tactics.no_tac
            }
            let ih = @bool.specl(
              @list.List([c, z, p, tree, target, a, prev].map(tm)),
              t,
            )
            @tactics.strip_assume_tac(
              @bool.mp(
                ih,
                @kernel.assume_rule(
                  tm("sd_runs(\{k},\{c},\{p},\{tree},\{target},\{a},\{prev})"),
                ),
              ),
            )
          }),
          g => {
            let rule = sd_instance("sd_run_extend", [
              ("(lens : \{sd_ns})", prev),
              ("(num : Num)", "(count_ : Num)"),
            ])
            @tactics.strip_assume_tac(
              sd_apply(rule, g.0.to_array().map(pair => pair.1)),
            )(g)
          },
          @logic.subst_only("lens"),
          @simp.asm_simp_tac(
            ths([
              @lists.thm("ALL_APPEND"),
              thm("sd_widths_repeat"),
              thm("sd_runs"),
            ]),
          ),
          @tactics.try_tac(
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([@int.asm_arith_tac, @tactics.all_tac]),
            ),
          ),
          sd_witness([a, prev, "(count_ : Num)", "(width : Num)"]),
          arw([]),
        ]),
      ]),
    ),
  )
}

///|
fn sd_expand_run() -> Unit raise {
  let _ = lemma(
    "sd_expand_run",
    "∀ n : Num, ∀ target : Num, ∀ tree : \{sd_ns}, ∀ c : \{bs}, ∀ a : Num, ∀ prev : \{sd_ns}, ∀ q : Num, ∀ num : Num, ∀ width : Num, " +
    "read_run(c,prev,decode_symbol(c,a,tree,7)) == (q,num,width) && LENGTH(prev) < target → " +
    "expand(SUC(n),target,tree,c,a,prev) == (if num == 0 || target < LENGTH(prev)+num { (0,NIL) } else { expand(n,target,tree,c,q,APPEND(prev,REPLICATE(num,width))) })",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "!(LENGTH((prev : \{sd_ns})) == (target : Num))",
        @int.asm_arith_tac,
      ),
      arw([thm("expand"), @pair.thm("FST"), @pair.thm("SND")]),
    ]),
  )
}

///|
fn sd_expand_runs() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let a = "(a : Num)"
  let prev = "(prev : \{sd_ns})"
  let tree = "(tree : \{sd_ns})"
  let target = "(target : Num)"
  let k = "(k : Num)"
  let _ = lemma(
    "sd_expand_runs",
    "∀ k : Num, ∀ c : \{bs}, ∀ p : Num, ∀ tree : \{sd_ns}, ∀ target : Num, ∀ q : Num, ∀ lens : \{sd_ns}, " +
    "sd_runs(k,c,p,tree,target,q,lens) → expand(target,target,tree,c,p,NIL) == expand(target-k,target,tree,c,q,lens)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([rw([thm("sd_runs")]), strip, arw([@arith.thm("SUB_0")])]),
        seq([
          gen,
          @tactics.disch_then(t => {
            @tactics.strip_assume_tac(
              @simp.pure_once_rewrite_rule(ths([thm("sd_runs")]))(t),
            )
          }),
          @tactics.first_assum(t => {
            guard @basics.is_forall(@kernel.concl(t)) else {
              return @tactics.no_tac
            }
            let ih = @bool.specl(
              @list.List([c, p, tree, target, a, prev].map(tm)),
              t,
            )
            @tactics.strip_assume_tac(
              @bool.mp(
                ih,
                @kernel.assume_rule(
                  tm("sd_runs(\{k},\{c},\{p},\{tree},\{target},\{a},\{prev})"),
                ),
              ),
            )
          }),
          sd_fact("sd_runs_bound", [k, c, p, tree, target, a, prev], arw([])),
          sd_fact(
            "sd_expand_run",
            [
              "\{target}-SUC(\{k})",
              target,
              tree,
              c,
              a,
              prev,
              "(q : Num)",
              "(count_ : Num)",
              "(width : Num)",
            ],
            seq([arw([]), @int.asm_arith_tac]),
          ),
          @logic.have(
            "\{target}-\{k} == SUC(target-SUC(k)) && !((count_ : Num) == 0) && !(target < LENGTH(\{prev})+count_)",
            @int.asm_arith_tac,
          ),
          @logic.split_conjs(),
          arw([]),
        ]),
      ]),
    ),
  )
}
