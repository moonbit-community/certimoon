// Describe a pending flush by its eventual visible prefix and the
// bits left for the next field. One full byte leaves that description
// invariant and reduces the number of pending bytes by exactly one.

///|
fn fast_reservoir() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let n = "(n : Num)"
  let args = "∀ prefix : \{bs}, ∀ n : Num, ∀ x : Num, ∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, "
  let pending = "enc_pending(prefix,n,x,wire,carry,rembits)"
  let next = "APPEND(prefix,[(word(x) : Word[8])])"
  def(
    "enc_pending",
    "\{pending} == (wire == APPEND(\{prefix_bytes},flush_bytes(DIV(n,8),x)) && " +
    "carry == DIV(x,EXP(2,8*DIV(n,8))) && rembits == MOD(n,8))",
  )
  let reduce8 = lemma(
    "enc_add_byte",
    "∀ m : Num, DIV(8*1+m,8) == SUC(DIV(m,8)) && MOD(8*1+m,8) == MOD(m,8)",
    seq([
      asimp([a("DIV_MULT_ADD"), a("MOD_MULT_ADD"), arith("!(8 == 0)")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "enc_pending_next",
    args +
    "\{pending} && 8 <= n → " +
    "LENGTH(prefix) < LENGTH(wire) && DIV(n-8,8) < DIV(n,8) && " +
    "enc_pending(\{next},n-8,DIV(x,256),wire,carry,rembits)",
    seq([
      rw([thm("enc_pending")]),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      have(
        "DIV(\{n},8) == SUC(DIV(n-8,8)) && MOD(n,8) == MOD(n-8,8)",
        seq([
          have("8*1+(\{n}-8) == n", @int.asm_arith_tac),
          @tactics.mp_tac(@bool.ispec(tm("\{n}-8"), reduce8)),
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      arw([
        l("LENGTH_APPEND"),
        l("LENGTH"),
        thm("flush_bytes_length"),
        @equal.gsym(l("APPEND_ASSOC")),
        l("APPEND"),
        thm("flush_bytes"),
        a("DIV_DIV"),
        arith("∀ j : Num, 8*SUC(j) == 8+8*j"),
        a("EXP_ADD"),
      ]),
      calc(),
      rw([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "enc_pending_last",
    args +
    "\{pending} && n < 8 → prefix == wire && x == carry && n == rembits",
    seq([
      rw([thm("enc_pending")]),
      strip(),
      asimp([
        a("DIV_LT"),
        a("MOD_LT"),
        thm("flush_bytes"),
        l("APPEND_NIL"),
        a("MULT_CLAUSES"),
        a("EXP"),
        a("DIV_1"),
      ]),
    ]),
  )
}
