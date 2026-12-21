///|
fn scatter_rules() -> Unit raise {
  let a = "(a : Num)"
  let xs = "(xs : \{ns})"
  let e = "(e : Num)"
  let k = "(k : Num)"
  let d = "(d : Num)"
  let x = "EL(\{k},\{xs})"
  let f = "zfreq(widths_take(\{k},\{xs}),\{x})"
  let idx = "\{a}+48+(zoff(\{xs},\{x})+\{f})"
  let slot = "\{a}+48+(zoff(\{xs},\{e})+(j : Num))"
  let vars = "∀ ws : \{ws_ty}, ∀ a : Num, ∀ xs : \{ns}, ∀ d : Num, "
  let _ = lemma(
    "zfreq_prefix",
    "∀ k : Num, ∀ xs : \{ns}, ∀ e : Num, k <= LENGTH(xs) && 0 < e → zfreq(widths_take(k,xs),e) <= count(xs,e)",
    seq([
      strip(),
      get_fact("zsplit_widths", [k, xs]),
      get_fact("zfreq_pos", [xs, e]),
      @tactics.pop_assum(t => rw([@equal.gsym(t)])),
      @tactics.undisch_then(
        tm("APPEND(widths_take(\{k},\{xs}),widths_drop(k,xs)) == xs"),
        t => {
          @tactics.conv_tac(
            @equal.rand_conv(
              @equal.rator_conv(@equal.rand_conv(_ => @equal.sym(t))),
            ),
          )
        },
      ),
      rw([
        thm("zfreq"),
        @lists.thm("FILTER_APPEND"),
        @lists.thm("LENGTH_APPEND"),
      ]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "zsorted_init",
    vars + "zzero(ws,840,d+1) → zsorted(ws,a,xs,d,0)",
    seq([
      rw([
        thm("zzero"),
        thm("zsorted"),
        thm("zfreq"),
        thm("widths_take"),
        @lists.thm("FILTER"),
        @lists.thm("LENGTH"),
        arith("∀ x : Num, !(x < 0)"),
      ]),
      strip(),
      have("\{e} < \{d}+1", @int.asm_arith_tac),
      asimp([]),
    ]),
  )
  let req = "k < LENGTH(xs) && zsorted(ws,a,xs,d,k)"
  let _ = lemma(
    "zsorted_zero",
    vars + "∀ k : Num, \{req} && EL(k,xs) == 0 → zsorted(ws,a,xs,d,k+1)",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      get_fact("zsplit_next", [k, xs]),
      rw([thm("zsorted")]),
      strip(),
      have("!(0 == \{e})", @int.asm_arith_tac),
      @logic.use_eqs(t => @logic.eq_of(t, "widths_take")),
      both([thm("zfreq_snoc")]),
      @tactics.undisch_then(tm("\{x} == 0"), t => both([t])),
      @tactics.undisch_then(tm("!(0 == \{e})"), t => both([t])),
      both([thm("zsorted")]),
      specialize_index(e),
      asimp([]),
    ]),
  )
  let _ = lemma(
    "zsorted_step",
    vars +
    "∀ k : Num, \{req} && 0 < EL(k,xs) && EL(k,xs) <= d && d <= 15 && a+48+LENGTH(xs) <= 840 && LENGTH(ws) == 1022 → zsorted(list_update(list_update(ws,\{idx},word(k)),840+EL(k,xs),word(\{f}+1)),a,xs,d,k+1)",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      get_fact("zsplit_next", [k, xs]),
      get_fact("zscatter_rank", [k, xs]),
      get_fact("zfreq_pos", [xs, x]),
      @logic.use_eqs(t => @logic.eq_of(t, "zfreq")),
      @tactics.assume_tac(at("zslot_limit", [xs, x])),
      have(
        "\{idx} < 840 && \{idx} < LENGTH(\{ws}) && 840+\{x} < LENGTH(ws)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      both([thm("zsorted")]),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      specialize_index(e),
      get_fact("zfreq_prefix", [k, xs, e]),
      @tactics.assume_tac(at("zslot_limit", [xs, e])),
      have("!(840+\{e} == \{idx})", @int.asm_arith_tac),
      have("840+\{x} < 1022 && \{idx} < 1022", @int.asm_arith_tac),
      @logic.split_conjs(),
      asimp([
        thm("zscratch_write"),
        thm("length_list_update"),
        thm("zfreq_snoc"),
        arith("∀ x : Num, ∀ y : Num, (840+x == 840+y) == (y == x)"),
      ]),
      @class.asm_cases_tac(tm("\{x} == \{e}")),
      arw([]),
      strip(),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @logic.subst_only("e"),
              @class.asm_cases_tac(tm("(j : Num) == \{f}")),
              arw([]),
              have("(j : Num) < \{f}", @int.asm_arith_tac),
              asimp([]),
              @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
              @int.asm_arith_tac,
            ]),
          ),
          seq([
            have("!(\{slot} == 840+\{x})", @int.asm_arith_tac),
            get_fact("zslot_neq", [xs, e, x, "(j : Num)", f]),
            have("!(\{slot} == \{idx})", @int.asm_arith_tac),
            asimp([]),
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn table_frames() -> Unit raise {
  let e = "(e : Num)"
  let xs = "(xs : \{ns})"
  let a = "(a : Num)"
  let k = "(k : Num)"
  let d = "(d : Num)"
  let v = "∀ ws : \{ws_ty}, ∀ a : Num, ∀ xs : \{ns}, ∀ d : Num, ∀ k : Num, ∀ y : Word[32], "
  for
    (name, end) in [
      ("zlens", "LENGTH(xs)"),
      ("ztally", "d+1"),
      ("zstarts", "48"),
      ("ztable", "48+LENGTH(xs)"),
    ] {
    let pred = (w : String) => {
      "\{name}(\{w},a,xs" + (if name == "zlens" { ")" } else { ",d)" })
    }
    let bound = if name == "zlens" {
      ""
    } else if name == "zstarts" {
      "d <= 16 && "
    } else {
      "d <= 15 && "
    }
    let step = if name == "zlens" {
      specialize_index("(j : Num)", name="j")
    } else {
      specialize_index(e)
    }
    let _ = lemma(
      name + "_keep",
      v +
      "\{bound}(k < a || a+\{end} <= k) && \{pred("ws")} → \{pred("list_update(ws,k,y)")}",
      seq([
        rw([thm(name)]),
        strip(),
        arw([]),
        step,
        if name == "ztable" {
          seq([@tactics.assume_tac(at("zslot_limit", [xs, e])), asimp([])])
        } else {
          @tactics.all_tac
        },
        @tactics.match_mp_tac(
          @tactics.prove(
            tm(
              "∀ ws : \{ws_ty}, ∀ j : Num, ∀ k : Num, ∀ y : Word[32], ∀ x : Word[32], !(j == k) && EL(j,ws) == x → EL(j,list_update(ws,k,y)) == x",
            ),
            seq([strip(), asimp([thm("el_list_update_other")])]),
          ),
        ),
        @tactics.conj_tac,
        @tactics.first(@list.List([solve(@int.asm_arith_tac), asimp([])])),
      ]),
    )
  }
  ignore(a)
  ignore(k)
  ignore(d)
}
