// The accumulator has already been doubled for the next depth. Full
// occupancy there is equivalent to full occupancy at the final depth.
// Earlier excesses also double and cannot disappear.

///|
fn Book::accept(self : Book) -> String {
  let (_, _, _, _, d, _) = self.info()
  let lens = self.widths()
  let full = "first(\{lens},\{d+1}) == \{1<<(d+1)}"
  let single = "zoff(\{lens},16) == 1 && count(\{lens},1) == 1"
  match self {
    CodeBook => full
    LitBook => "\{full} || (\{single})"
    DistBook => "\{full} || (\{single}) || zoff(\{lens},16) == 0"
  }
}

///|
fn validation_rules() -> Unit raise {
  let _ = lemma(
    "zand_wasm",
    "∀ p : Bool, ∀ q : Bool, word_and(wasm_bool(p),wasm_bool(q)) == wasm_bool(p && q)",
    seq([
      gen(),
      @class.bool_cases_tac(tm("(p : Bool)")),
      @class.bool_cases_tac(tm("(q : Bool)")),
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  for book in [Book::CodeBook, LitBook, DistBook] {
    let (name, _, _, _, d, xs) = book.info()
    let lens = book.widths()
    let req = match book {
      CodeBook => "LENGTH(tree) == 19 && "
      LitBook => "256 < LENGTH(ll) && !(EL(256,ll) == 0) && "
      DistBook => ""
    }
    let valid = match book {
      CodeBook => "valid_code_tree"
      LitBook => "valid_litlen_tree"
      DistBook => "valid_distance_tree"
    }
    let _ = lemma(
      name + "_accepts",
      "∀ \{xs} : \{ns}, \{req}ALL((x : Num) => x <= \{d},\{xs}) → (\{book.valid()} == (\{book.accept()}))",
      seq([
        gen(),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        @tactics.mp_tac(at("zfirst_next", [lens, "\{d}"])),
        @tactics.mp_tac(at("zoff_full", [lens, "\{d}"])),
        @tactics.mp_tac(at("zoff_single", [lens, "\{d}"])),
        calc(),
        arw([]),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        @tactics.disch_tac,
        @tactics.disch_tac,
        arw([valid, "tree_complete", "tree_singleton", "code_space"].map(thm)),
        calc(),
        @tactics.repeat_tac(
          @tactics.first_x_assum(t => {
            guard @basics.is_eq(@kernel.concl(t)) &&
              @logic.head_name(@equal.rhs(@kernel.concl(t))) == "ALL" else {
              return @tactics.no_tac
            }
            return rw([@equal.gsym(t)])
          }),
        ),
        @int.asm_arith_tac,
      ]),
    )
  }
}

///|
fn Book::validate(self : Book) -> Fragment raise {
  let (name, part, a, _, d, _) = self.info()
  let lens = self.widths()
  let known = seq([
    have("(e : Num) == \{d+1}", @int.asm_arith_tac),
    @logic.subst_only("e"),
    get_fact("zcode_bound", [lens, "\{d+1}"]),
    @tactics.strip_assume_tac(at("zfreq_bound", [lens, "\{d+1}"])),
    @tactics.strip_assume_tac(at("zfreq_bound", [lens, "1"])),
    if self is CodeBook {
      @tactics.all_tac
    } else {
      seq([
        ws_reduce(),
        get_fact(
          "ztally_read",
          [ws, "\{a}", lens, "\{d}", "1"],
          tac=seq([arw([]), calc(), rw([])]),
        ),
        get_fact("zfreq_pos", [lens, "1"]),
        @tactics.rule_assum_tac(t => {
          @equal.conv_rule(@calc_num.num_reduce_conv, t)
        }),
        ws_el(),
        @logic.use_eqs(t => @logic.eq_of(t, "zfreq")),
      ])
    },
    both([thm("zand_wasm"), thm("wasm_bool_zero")]),
    comparisons(),
  ])
  let invalid = seq([
    known,
    have("!((p : Num) == 0)", @int.asm_arith_tac),
    have("!(\{self.accept()})", @int.asm_arith_tac),
    get_fact(name + "_accepts", [lens], tac=seq([arw([]), @int.asm_arith_tac])),
    @tactics.pop_assum(t => {
      @tactics.pop_assum(f => {
        @tactics.assume_tac(
          @kernel.eq_mp(
            @equal.beta_rule(
              @equal.sym(@equal.ap_term(tm("(b : Bool) => !b"), t)),
            ),
            f,
          ),
        )
      })
    }),
    if self is CodeBook {
      resolve_by(
        "zcheck_cl",
        ["zcheck_cl", "ztrees", "expand_trees", "dynamic_command"].map(thm) +
        commit_rules(),
      )
    } else {
      resolve_by(
        "ztrees",
        ["ztrees", "dynamic_command"].map(thm) + commit_rules(),
      )
    },
    member_done(),
  ])
  let ok = seq([
    known,
    have(self.accept(), @int.asm_arith_tac),
    @tactics.repeat_tac(
      @tactics.first_x_assum(t => {
        let c = @kernel.concl(t)
        if @basics.is_eq(c) && @logic.head_name(@equal.lhs(c)) == "NUMERAL" {
          @tactics.all_tac
        } else {
          @tactics.no_tac
        }
      }),
    ),
    get_fact(name + "_accepts", [lens], tac=seq([arw([]), @int.asm_arith_tac])),
    witnesses({ "k": "0" }),
    arw([thm("zzero"), arith("∀ j : Num, !(j<0)")]),
    calc(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let vcs = [invalid, ok]
  cut(
    name + "_validate",
    self.range_end(),
    dyn_parts(part + 3).0,
    self.clean(true),
    dyn_labels(),
    vcs,
    rules=["zws_const_1"],
  )
}
