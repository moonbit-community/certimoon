// A table invariant describes only initialized entries. In particular a
// missing rank cannot justify a load from the unused end of the symbol array.

///|
pub let ws = "(ws : List[Word[32]])"

///|
fn specialize_index(x : String, name~ : String = "e") -> @tactics.Tactic {
  @tactics.repeat_tac(
    @tactics.first_x_assum(t => {
      guard @basics.dest_forall(@kernel.concl(t)).0 is Var(n, _) && n == name else {
        return @tactics.no_tac
      }
      let inst = specialize(t, [x])
      seq([
        @tactics.mp_tac(inst),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @int.asm_arith_tac,
            @tactics.disch_then(r => @tactics.strip_assume_tac(r)),
          ]),
        ),
      ])
    }),
  )
}

///|
fn table_predicates() -> Unit raise {
  let all = "∀ ws : \{ws_ty}, ∀ a : Num, ∀ xs : \{ns}, ∀ d : Num, "
  let index = "a+48+(zoff(xs,e)+j)"
  def(
    "zlens",
    "zlens((ws : \{ws_ty}),a,(xs : \{ns})) == (∀ j : Num, j < LENGTH(xs) → EL(a+j,ws) == word(EL(j,xs)))",
  )
  def(
    "zzero",
    "zzero((ws : \{ws_ty}),a,k) == (∀ j : Num, j < k → EL(a+j,ws) == word(0))",
  )
  def(
    "ztally",
    "ztally((ws : \{ws_ty}),a,xs,d) == (∀ e : Num, e <= d → EL(a+e,ws) == word(zfreq(xs,e)))",
  )
  def(
    "zstarts",
    "zstarts((ws : \{ws_ty}),a,xs,k) == (∀ e : Num, 0 < e && e < k → EL(a+16+e,ws) == word(first(xs,e)) && EL(a+32+e,ws) == word(zoff(xs,e)))",
  )
  def(
    "zsorted",
    "zsorted((ws : \{ws_ty}),a,xs,d,k) == (∀ e : Num, 0 < e && e <= d → EL(840+e,ws) == word(zfreq(widths_take(k,xs),e)) && (∀ j : Num, j < zfreq(widths_take(k,xs),e) → EL(\{index},ws) == word(symbol_at(xs,e,j,0))))",
  )
  def(
    "ztable",
    "ztable((ws : \{ws_ty}),a,xs,d) == (LENGTH(xs) <= 318 && (∀ e : Num, 0 < e && e <= d → EL(a+e,ws) == word(count(xs,e)) && EL(a+16+e,ws) == word(first(xs,e)) && EL(a+32+e,ws) == word(zoff(xs,e)) && (∀ j : Num, j < count(xs,e) → EL(\{index},ws) == word(symbol_at(xs,e,j,0)))))",
  )
  def(
    "zroot_entry",
    "zroot_entry((x : Word[32]),xs,w,k) == (x == word(0) || (∃ d : Num, ∃ s : Num, 0 < d && d <= w && s < LENGTH(xs) && x == word(16*s+d) && (∀ input : \{bs}, ∀ p : Num, p+w <= 8*LENGTH(input) && le_bits(input,p,w) == k → decode_symbol(input,p,xs,15) == (s,p+d))))",
  )
  def(
    "zroot",
    "zroot((ws : \{ws_ty}),a,xs,w,n) == (∀ k : Num, k < n → zroot_entry(EL(a+k,ws),xs,w,k))",
  )
  def(
    "zbooks", "zbooks(ws,mode,ll,dl) == (if mode == 0 { true } else { if mode == 1 { ll == fixed_litlen_lengths && dl == fixed_dist_lengths } else { LENGTH(ll) <= 286 && LENGTH(dl) <= 32 && ztable(ws,412,ll,15) && ztable(ws,752,dl,15) && zroot(ws,0,ll,8,256) && zroot(ws,256,dl,6,64) } })",
  )
  let _ = lemma(
    "ztable_finish",
    all +
    "LENGTH(xs) <= 318 && ztally(ws,a,xs,d) && zstarts(ws,a,xs,d+1) && zsorted(ws,a,xs,d,LENGTH(xs)) → ztable(ws,a,xs,d)",
    seq([
      rw(["ztally", "zstarts", "zsorted", "ztable", "zsplit_end"].map(thm)),
      strip(),
      arw([]),
      have("(e : Num) < (d : Num)+1", @int.asm_arith_tac),
      specialize_index("(e : Num)"),
      get_fact("zfreq_pos", ["(xs : \{ns})", "(e : Num)"]),
      both([]),
      @logic.use_eqs(t => @logic.eq_of(t, "zfreq")),
      asimp([]),
    ]),
  )
  let _ = lemma(
    "zslot_limit",
    "∀ xs : \{ns}, ∀ d : Num, zoff(xs,d)+count(xs,d) <= LENGTH(xs)",
    seq([
      gen(),
      @tactics.mp_tac(
        at("zoff_order", ["(xs : \{ns})", "(d : Num)", "(d : Num)+1"]),
      ),
      @tactics.mp_tac(at("zfreq_bound", ["(xs : \{ns})", "(d : Num)+1"])),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "zslot_neq",
    "∀ xs : \{ns}, ∀ d : Num, ∀ e : Num, ∀ j : Num, ∀ k : Num, j < count(xs,d) && k < count(xs,e) && !(d == e) → !(zoff(xs,d)+j == zoff(xs,e)+k)",
    seq([
      gen(),
      @tactics.mp_tac(
        at("zoff_order", ["(xs : \{ns})", "(d : Num)", "(e : Num)"]),
      ),
      @tactics.mp_tac(
        at("zoff_order", ["(xs : \{ns})", "(e : Num)", "(d : Num)"]),
      ),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "zscratch_write",
    "∀ ws : \{ws_ty}, ∀ i : Num, ∀ x : Word[32], ∀ j : Num, i < LENGTH(ws) → EL(j,list_update(ws,i,x)) == (if j == i { x } else { EL(j,ws) })",
    seq([
      strip(),
      @class.cond_cases_tac,
      asimp([thm("el_list_update"), thm("el_list_update_other")]),
    ]),
  )
  let _ = lemma(
    "zclear_step",
    "∀ ws : \{ws_ty}, ∀ a : Num, ∀ d : Num, " +
    "zzero(ws,a,d) && a+d < LENGTH(ws) → zzero(list_update(ws,a+d,word(0)),a,d+1)",
    seq([
      rw([thm("zzero")]),
      strip(),
      asimp([thm("zscratch_write")]),
      @class.cond_cases_tac,
      arw([]),
      have("(j : Num) < (d : Num)", @int.asm_arith_tac),
      asimp([]),
    ]),
  )
  let _ = lemma(
    "zblank",
    "∀ ws : \{ws_ty}, ∀ a : Num, ∀ d : Num, " +
    "zzero(ws,a,d+1) → ztally(ws,a,NIL,d)",
    seq([
      rw([
        thm("zzero"),
        thm("ztally"),
        thm("zfreq"),
        @lists.thm("FILTER"),
        @lists.thm("LENGTH"),
      ]),
      strip(),
      have("(e : Num) < (d : Num)+1", @int.asm_arith_tac),
      asimp([]),
    ]),
  )
  let _ = lemma(
    "ztally_step",
    all +
    "∀ x : Num, x <= d && a+d < LENGTH(ws) && ztally(ws,a,xs,d) → ztally(list_update(ws,a+x,word(zfreq(xs,x)+1)),a,APPEND(xs,[x]),d)",
    seq([
      rw([thm("ztally")]),
      strip(),
      have("(a : Num)+(x : Num) < LENGTH(\{ws})", @int.asm_arith_tac),
      asimp([
        thm("zscratch_write"),
        thm("zfreq_snoc"),
        arith("∀ a : Num, ∀ x : Num, ∀ y : Num, (a+x == a+y) == (x == y)"),
      ]),
      @class.cond_cases_tac,
      arw([]),
    ]),
  )
  let _ = lemma(
    "zstarts_step",
    all +
    "0 < d && d <= 15 && a+48 <= LENGTH(ws) && zstarts(ws,a,xs,d) → zstarts(list_update(list_update(ws,a+16+d,word(first(xs,d))),a+32+d,word(zoff(xs,d))),a,xs,d+1)",
    seq([
      rw([thm("zstarts")]),
      strip(),
      have(
        "(a : Num)+16+(d : Num) < LENGTH(\{ws}) && a+32+d < LENGTH(ws)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      asimp([thm("zscratch_write"), thm("length_list_update")]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @tactics.first(
        @list.List([
          solve(@int.asm_arith_tac),
          seq([have("(e : Num) == (d : Num)", @int.asm_arith_tac), arw([])]),
          seq([have("(e : Num) < (d : Num)", @int.asm_arith_tac), asimp([])]),
        ]),
      ),
    ]),
  )
}
