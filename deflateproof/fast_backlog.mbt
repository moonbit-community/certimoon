// Treat the not-yet-visited suffix as high bits of the reservoir.
// Emitting a field changes the cut within that integer. Draining a
// byte changes its low byte only, so both operations keep one target.

///|
let backlog_fs = "(fields : \{fast_fields_ty})"

///|
let backlog_vars : String = "∀ prefix : \{bs}, ∀ n : Num, ∀ x : Num, ∀ fields : \{fast_fields_ty}, "+
  "∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, "

///|
let backlog_args : Array[String] = [prefix_bytes,packet_n,packet_x,backlog_fs,wire_bytes,wire_carry,wire_bits]

///|
let backlog = "enc_backlog(\{backlog_args.join(",")})"

///|
fn backlog_rules() -> Unit raise {
  let a = @arith.thm
  let w = @words.thm
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let x = packet_x
  let n = packet_n
  let fs = backlog_fs
  let bits = "FST(pack_fields(\{fs}))"
  let width = "SND(pack_fields(\{fs}))"
  let target = [wire_bytes,wire_carry,wire_bits]
  let all_n = "(\{n}+\{width})"
  let all_x = "(\{x}+EXP(2,\{n})*\{bits})"
  def("enc_backlog","\{backlog} == enc_pending(prefix,\{all_n},\{all_x},wire,carry,rembits)")
  let _ = lemma("enc_backlog_push",backlog_vars+"∀ k : Num, ∀ y : Num, "+
    "enc_backlog(prefix,n,x,CONS((k,y),fields),wire,carry,rembits) == "+
    "enc_backlog(prefix,n+k,x+EXP(2,n)*y,fields,wire,carry,rembits)",
    seq([rw([thm("enc_backlog"),thm("pack_fields"),thm("append_bits"),a("EXP_ADD"),a("ADD_ASSOC")]+pair),
      rw([arith("∀ u : Num, ∀ v : Num, ∀ z : Num, ∀ b : Num, ∀ c : Num, u+v*(z+b*c) == (u+v*z)+v*b*c")])]))
  let div = lemma("enc_backlog_byte","∀ x : Num, ∀ y : Num, "+
    "(word(x+256*y) : Word[8]) == word(x) && DIV(x+256*y,256) == DIV(x,256)+y",
    seq([rw([@equal.gsym(w("VAL_EQ")),w("VAL_WORD"),w("DIMINDEX_8")]),calc(),
      asimp([a("MOD_MULT_ADD"),a("DIV_MULT_ADD"),arith("!(256 == 0)")]),@int.arith_tac]))
  let _ = lemma("enc_backlog_split","∀ x : Num, ∀ n : Num, ∀ y : Num, 8 <= n → "+
    "(word(x+EXP(2,n)*y) : Word[8]) == word(x) && DIV(x+EXP(2,n)*y,256) == DIV(x,256)+EXP(2,n-8)*y",
    seq([strip(),have("EXP(2,\{n}) == 256*EXP(2,n-8)",seq([
      @tactics.mp_tac(arith("∀ j : Num, 8 <= j → j == 8+(j-8)")),@tactics.disch_then(t=>
        @tactics.mp_tac(@bool.mp(@bool.spec(tm(n),t),@kernel.assume_rule(tm("8 <= \{n}"))))),
      @tactics.disch_then(t=>@tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([t]))))),
      rw([a("EXP_ADD")]),calc(),rw([])])),
      arw([arith("∀ j : Num, ∀ z : Num, 256*j*z == 256*(j*z)"),div])]))
  let next = "APPEND(prefix,[(word(x) : Word[8])])"
  let _ = lemma("enc_backlog_drain",backlog_vars+"\{backlog} && 8 <= n → LENGTH(prefix) < LENGTH(wire) && "+
    "enc_backlog(\{next},n-8,DIV(x,256),fields,wire,carry,rembits)",
    seq([rw([thm("enc_backlog")]),strip(),get_fact("enc_backlog_split",[x,n,bits],tac=arw([])),
      @tactics.mp_tac(at("enc_pending_next",[prefix_bytes,all_n,all_x]+target)),
      @tactics.thenl(@tactics.ants_tac,@list.List([seq([arw([]),@int.asm_arith_tac]),
        seq([have("\{all_n}-8 == \{n}-8+\{width}",@int.asm_arith_tac),arw([]),strip(),arw([])])]))]))
  let _ = lemma("enc_backlog_end",backlog_vars+"\{backlog} && fields == NIL && n < 8 → prefix == wire && x == carry && n == rembits",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),@logic.subst_only("fields"),
      both([thm("enc_backlog"),thm("pack_fields"),a("ADD_CLAUSES"),a("MULT_CLAUSES")]+pair),
      @tactics.mp_tac(at("enc_pending_last",[prefix_bytes,n,x]+target)),arw([])]))
}
