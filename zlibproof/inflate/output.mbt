// A committed prefix replaces exactly as many original destination
// bytes. This representation also specifies memory on a late error.

///|
fn output_rules() -> Unit raise {
  prim(
    "zrest",
    "zrest(0,(buf : \{bs})) == buf && zrest(SUC(n),buf) == TL(zrest(n,buf))",
  )
  def(
    "zbuffer",
    "zbuffer(buf,(hist : \{bs})) == APPEND(REVERSE(hist),zrest(LENGTH(hist),buf))",
  )
  let _ = lemma(
    "zrest_length",
    "∀ n : Num, ∀ buf : \{bs}, n <= LENGTH(buf) → LENGTH(zrest(n,buf)) == LENGTH(buf)-n",
    seq([
      @nums.induct_tac,
      rw([thm("zrest"), @arith.thm("SUB_0")]),
      strip(),
      have("(n : Num) <= LENGTH((buf : \{bs}))", @int.asm_arith_tac),
      have(
        "!(zrest((n : Num),(buf : \{bs})) == NIL)",
        seq([
          rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),
          asimp([]),
          @int.asm_arith_tac,
        ]),
      ),
      asimp([@lists.thm("LENGTH_TL")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "zbuffer_length",
    "∀ buf : \{bs}, ∀ hist : \{bs}, LENGTH(hist) <= LENGTH(buf) → LENGTH(zbuffer(buf,hist)) == LENGTH(buf)",
    seq([
      strip(),
      asimp([
        thm("zbuffer"),
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH_REVERSE"),
        thm("zrest_length"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "zbuffer_nil",
    "∀ buf : \{bs}, zbuffer(buf,NIL) == buf",
    rw([
      thm("zbuffer"),
      thm("zrest"),
      @lists.thm("LENGTH"),
      @lists.thm("REVERSE"),
      @lists.thm("APPEND"),
    ]),
  )
  let _ = lemma(
    "zbuffer_store",
    "∀ buf : \{bs}, ∀ hist : \{bs}, ∀ x : Word[8], LENGTH(hist) < LENGTH(buf) → list_update(zbuffer(buf,hist),LENGTH(hist),x) == zbuffer(buf,CONS(x,hist))",
    seq([
      strip(),
      rw([
        thm("zbuffer"),
        thm("zrest"),
        @lists.thm("REVERSE"),
        @lists.thm("LENGTH"),
      ]),
      have(
        "∃ u : Word[8], ∃ tail : \{bs}, zrest(LENGTH((hist : \{bs})),(buf : \{bs})) == CONS(u,tail)",
        seq([
          @tactics.match_mp_tac(thm("nonempty_cons")),
          have(
            "LENGTH((hist : \{bs})) <= LENGTH((buf : \{bs}))",
            @int.asm_arith_tac,
          ),
          asimp([thm("zrest_length")]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      arw([@lists.thm("TL")]),
      @tactics.mp_tac(
        at("prefix_append_byte", [
          "REVERSE((hist : \{bs}))",
          "(u : Word[8])",
          "(tail : \{bs})",
          "(x : Word[8])",
        ]),
      ),
      rw([@lists.thm("LENGTH_REVERSE")]),
    ]),
  )
  let fr = region("star(pts(val((src : Word[32])),(input : \{bs})),\{frame})")
  let store = @equal.beta_rule(
    at("st_store_byte_offset", [
      "(v : List[Value])",
      "(l : List[Value])",
      "(dst : Word[32])",
      "(xs : \{bs})",
      fr,
      "(j : Word[32])",
      "0",
      "0",
      "(x : Word[32])",
    ]),
  )
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let store = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
    ),
    store,
  )
  @logic.record(
    "zstore",
    @bool.gen_all(
      @simp.rewrite_rule(ths([@arith.thm("ADD_CLAUSES"), @class.thm("ETA_AX")]))(
        store,
      ),
    ),
  )
}
