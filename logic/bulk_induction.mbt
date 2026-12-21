// Work with natural end points. An address one past the 32-bit address
// space wraps to zero only on the final (zero-length) recursive call.

///|
fn bulk_forall(p : String, size : String) -> String {
  "(∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, \{p}(gs,ms,h) → \{size})"
}

///|
fn bulk_pts(copy : Bool, d : String, t : String, old : String, data : String, fp : String) -> String {
  let src = if copy { "star(pts(\{t},\{data}),\{fp})" } else { fp }
  "star(pts(\{d},\{old}),\{src})"
}

///|
fn bulk_room(copy : Bool, d : String, t : String, n : String, m : String) -> String {
  "\{d}+\{n} <= \{m}" + (if copy { " && \{t}+\{n} <= \{m}" } else { "" })
}

///|
fn bulk_size() -> @tactics.Tactic raise {
  seq([
    term_rw([thm("star")]),
    bulk_strip(),
    g => {
      for (_, t) in g.0 {
        if @basics.strip_comb(@kernel.concl(t)).0 is Var("fp", _) {
          return seq([
            @tactics.first_assum(r => @tactics.strip_assume_tac(@drule.match_mp(r)(t))),
            @tactics.try_tac(@int.asm_arith_tac),
          ])(g)
        }
      }
      @tactics.no_tac(g)
    },
  ])
}

///|
fn bulk_induction(copy : Bool) -> Unit raise {
  let name = bulk_op(copy).to_lower()
  let vars = "∀ n : Num, ∀ v : List[Value], ∀ l : List[Value], ∀ d : Num, " +
    (if copy { "∀ t : Num, ∀ data : \{bulk_bytes}, " } else { "∀ x : Word[32], " }) +
    "∀ old : \{bulk_bytes}, ∀ fp : \{rty}, "
  let x = if copy { "word(t)" } else { "x" }
  let code = bulk_code(copy,"word(d)",x,"word(n)")
  let reg = (ys : String) => bulk_region + bulk_pts(copy,"d","t",ys,"data","fp(gs,ms)")
  let result = if copy { "data" } else { "REPLICATE(n,word_zx(x))" }
  let lengths = "LENGTH(old) == n && " + (if copy { "LENGTH(data) == n && " } else { "" })
  let room = bulk_forall("fp",bulk_room(copy,"d","t","n","ms"))
  let limits = bulk_room(copy,"d","t","n","4294967296")
  let d = "(d : Num)"
  let t = "(t : Num)"
  let v = "(v : List[Value])"
  let l = "(l : List[Value])"
  let fp = "(fp : \{rty})(gs,ms)"
  let n = "(n : Num)"
  let a = "(a : Word[8])"
  let b = "(b : Word[8])"
  let xs = "(xs : \{bulk_bytes})"
  let ys = "(ys : \{bulk_bytes})"
  let fill = "(x : Word[32])"
  let zero = seq([
    bulk_strip(),
    @tactics.match_mp_tac(thm(name + "_zero")),
    term_rw([@words.thm("VAL_WORD_0"), @arith.thm("ADD_CLAUSES")]),
    @tactics.thenl(@tactics.conj_tac,@list.List([
      seq([
        bulk_size(),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.match_mp_tac(@words.thm("VAL_WORD_LE")),
        @int.asm_arith_tac,
      ]),
      seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@lists.thm("LENGTH_EQ_NIL")]))),
        term_asm([@lists.thm("REPLICATE")]),
        @tactics.match_mp_tac(thm("sl_triple_of_l")),
        @tactics.match_accept_tac(thm("sl_nil_l")),
      ]),
    ])),
  ])
  let direction = (down : Bool) => {
    let pos = (p : String) => if down { "\{p}+\{n}" } else { p }
    let rest = (p : String) => if down { p } else { "\{p}+1" }
    let take = (var_ : String, hd : String, tl : String) => {
      let rhs = if down { "APPEND(\{tl},[\{hd}])" } else { "CONS(\{hd},\{tl})" }
      seq([
        have(
          "∃ \{hd} : Word[8], ∃ \{tl} : \{bulk_bytes}, (\{var_} : \{bulk_bytes}) == \{rhs} && LENGTH(\{tl}) == \{n}",
          seq([
            @tactics.match_mp_tac(thm(if down { "bulk_snoc" } else { "bulk_cons" })),
            term_asm([]),
          ]),
        ),
        @tactics.pop_assum(r => @tactics.strip_assume_tac(r)),
        subst_only(var_),
      ])
    }
    let rule = thm(name + (if down { "_down" } else { "_up" }))
    let fr = bulk_region + bulk_pts(copy, rest(d), rest(t), xs, ys, fp)
    let written = if copy { b } else { "(word_zx(\{fill}) : Word[8])" }
    let extra = bulk_region + bulk_pts(copy, pos(d), pos(t), "[\{written}]", "[\{b}]", fp)
    let rw = bulk_stars() + [@class.thm("ETA_AX")]
    let byte = term_at(thm(name + "_byte"),
      [v,l,"(word(\{pos(d)}) : Word[32])",if copy { "(word(\{pos(t)}) : Word[32])" } else { fill },a] +
      (if copy { [b] } else { [] }) + [fr],
    )
    let ih = [v,l,rest(d)] + (if copy { [rest(t),ys] } else { [fill] }) + [xs,extra]
    let step = seq([
      @tactics.first_assum(r => @tactics.mp_tac(@equal.beta_rule(term_at(r,ih)))),
      @tactics.thenl(@tactics.ants_tac, @list.List([
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(@list.List([solve(@int.asm_arith_tac),bulk_size()])),
        ]),
        @tactics.disch_then(recursive => {
          seq([
            term_rw([@lists.thm("REPLICATE")]),
            if down {
              term_asm([thm("pts_split")])
            } else {
              @simp.once_rewrite_tac(ths([thm("pts_cons_byte")]))
            },
            @tactics.mp_tac(byte),
            @simp.asm_simp_tac(ths([thm("bulk_val")] + rw)),
            @tactics.disch_then(first => {
              let both = @bool.conj(first, @simp.rewrite_rule(ths(rw))(recursive))
              @tactics.mp_tac(@drule.match_mp(thm("sl_seq"))(both))
            }),
            term_rw(rw),
          ])
        }),
      ])),
    ])
    let facts = [d] + (if copy { [t] } else { [] })
    seq([
      take("old","a","xs"),
      if copy { take("data","b","ys") } else { @tactics.all_tac },
      @tactics.match_mp_tac(rule),
      @tactics.exists_tac(tm(n)),
      seq((facts + facts.map(pos) + ["SUC(\{n})"]).map(i => {
        have("\{i} < 4294967296", @int.asm_arith_tac)
      })),
      @simp.asm_simp_tac(ths([thm("bulk_val")])),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([solve(@int.asm_arith_tac),solve(bulk_size()),step])),
    ])
  }
  let _ = lemma(
    name + "_induct",
    vars + lengths + "n < 4294967296 && \{limits} && \{room} → sl_triple(st(v,l,\{reg("old")}),\{code},st(v,l,\{reg(result)}))",
    @tactics.thenl(@nums.induct_tac,@list.List([
      zero,
      seq([
        bulk_strip(),
        if copy {
          @tactics.thenl(@class.asm_cases_tac(tm("\{d} <= \{t}")),@list.List([direction(false),direction(true)]))
        } else {
          direction(false)
        },
      ]),
    ])),
  )
}

///|
fn prove_bulk_induction() -> Unit raise {
  let vars = "∀ xs : \{bulk_bytes}, ∀ n : Num, LENGTH(xs) == SUC(n) → (∃ b : Word[8], ∃ ys : \{bulk_bytes}, "
  let facts = [
    @lists.thm("LENGTH"), @lists.thm("LENGTH_APPEND"), @nums.thm("NOT_SUC"),
    @equal.gsym(@nums.thm("NOT_SUC")), @nums.thm("SUC_INJ"), @arith.thm("ADD_CLAUSES"),
  ]
  for down in [false,true] {
    let split = if down { thm("snoc_cases") } else { @lists.thm("list_CASES") }
    let rhs = if down { "APPEND(ys,[b])" } else { "CONS(b,ys)" }
    let _ = lemma(
      if down { "bulk_snoc" } else { "bulk_cons" },
      vars + "xs == \{rhs} && LENGTH(ys) == n)",
      seq([
        @tactics.gen_tac,
        @tactics.struct_cases_tac(@bool.ispec(tm("(xs : \{bulk_bytes})"),split)),
        term_rw(facts),
        @meson.meson_tac(ths([])),
      ]),
    )
  }
  bulk_induction(false)
  bulk_induction(true)
}

///|
/// Nonempty ownership already entails the Wasm bounds. Empty points-to
/// assertions own no bytes, so the general rule checks ms explicitly.
fn prove_bulk_regions() -> Unit raise {
  let inside = lemma(
    "bulk_inside",
    "∀ a : Num, ∀ xs : \{bulk_bytes}, ∀ r : \{hprop}, ∀ m : \{mem_ty}, star(pts(a,xs),r,heap_of(m)) → 0 < LENGTH(xs) → a + LENGTH(xs) <= mem_length(m)",
    seq([
      bulk_strip(),
      term_rw([@wasm.thm("mem_length")]),
      @tactics.mp_tac(term_at(thm("read_pts"),[
        "(a : Num)","(xs : \{bulk_bytes})","(r : \{hprop})","(m : \{mem_ty})",
      ])),
      term_asm([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),
      @int.asm_arith_tac,
    ]),
  )
  for copy in [false,true] {
    let name = bulk_op(copy).to_lower()
    let d = "val((d : Word[32]))"
    let x = "(x : Word[32])"
    let t = "val(\{x})"
    let k = "val((k : Word[32]))"
    let data = "(data : \{bulk_bytes})"
    let old = "(old : \{bulk_bytes})"
    let fp = "(fp : \{rty})(gs,ms)"
    let vars = bulk_vars + "∀ v : List[Value], ∀ l : List[Value], ∀ old : \{bulk_bytes}, " +
      (if copy { "∀ data : \{bulk_bytes}, " } else { "" }) + "∀ fp : \{rty}, "
    let req = "LENGTH(old) == val(k) && " + (if copy { "LENGTH(data) == val(k) && " } else { "" }) +
      bulk_room(copy,d,t,k,"4294967296")
    let room = bulk_room(copy,d,t,k,"ms")
    let marked = bulk_region + "(h : \{heap}) => (\{room}) && \{fp}(h)"
    let before = bulk_pts(copy,d,t,old,data,fp)
    let result = if copy { data } else { "REPLICATE(\{k},word_zx(\{x}))" }
    let after = bulk_region + bulk_pts(copy,d,t,result,data,fp)
    let stack = bulk_stack(["d","x","k"])
    let stmt = (r : String) => "sl_triple(st(\{stack},l,\{r}),[\{bulk_op(copy)}],st(v,l,\{after}))"
    let args = [k, "(v : List[Value])", "(l : List[Value])", d] +
      (if copy { [t,data] } else { [x] }) + [old,marked]
    let ind = @simp.rewrite_rule(ths([@words.thm("WORD_VAL"),thm("bulk_limit")]))(
      @equal.beta_rule(term_at(thm(name + "_induct"),args)),
    )
    let (p,_,q) = {
      let a = @basics.strip_comb(@basics.dest_imp(@kernel.concl(ind)).1).1.to_array()
      (a[0],a[1],a[2])
    }
    let need = bulk_region + "(h : \{heap}) => (\{room}) && \{before}(h)"
    let rule = lemma(
      "st_" + name,
      vars + req + " → \{stmt(need)}",
      seq([
        bulk_strip(),
        term_rw([thm("st_" + name + "_const")]),
        @tactics.match_mp_tac(thm("sl_conseq")),
        @tactics.exists_tac(p),
        @tactics.exists_tac(q),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(@list.List([
          solve(seq([@tactics.match_mp_tac(ind),term_asm([]),bulk_strip(),term_asm([])])),
          seq([
            term_rw([thm("st"),@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]),
            bulk_strip(),
            term_asm([]),
          ]),
        ])),
      ]),
    )
    let bound = (src : Bool) => {
      @tactics.first_assum(t => {
        let t = @simp.rewrite_rule(ths([thm("star_assoc")]))(t)
        let t = if src { @equal.conv_rule(@equal.rator_conv(focus_region(1)),t) } else { t }
        @tactics.mp_tac(@drule.match_mp(inside)(t))
      })
    }
    let _ = lemma(
      "st_" + name + "_nonempty",
      vars + "0 < val(k) && \{req} → \{stmt(bulk_region + before)}",
      seq([
        bulk_strip(),
        @tactics.mp_tac(@bool.spec_all(rule)),
        term_asm([thm("bulk_st"),thm("star_pure"),@class.thm("ETA_AX")]),
        bulk_strip(),
        term_use(),
        @tactics.exists_tac(tm("(j : Num)")),
        term_asm([]),
        bound(false),
        if copy { bound(true) } else { @tactics.all_tac },
        term_asm([]),
        @int.asm_arith_tac,
      ]),
    )
  }
}
