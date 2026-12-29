// Peel exactly one iteration, including the final zero-length payload.
///|
let part = "enc_part(\{xs})"

///|
let rest = "enc_rest(\{xs})"

///|
let plen = "LENGTH(\{part})"

///|
let last = "enc_last(\{xs})"

///|
let unit_bytes = "store_block(\{last},\{part})"

///|
let unit_len = "(\{plen}+5)"

///|
let pnext = "APPEND(\{prefix_bytes},\{unit_bytes})"

///|
let lead = "(lead : \{bs})"

///|
let start = "LENGTH(\{lead})"

///|
let lnext = "APPEND(\{lead},\{part})"

///|
fn partition_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let lt = thm("length_take")
  def("enc_part","enc_part(\{xs}) == (if \{chunk} > 32768 { take(32768,xs) } else { xs })")
  def("enc_rest","enc_rest(\{xs}) == (if \{chunk} > 32768 { drop(32768,xs) } else { NIL })")
  def("enc_last","enc_last(\{xs}) == (if \{chunk} > 32768 { 0 } else { 1 })")
  let _ = lemma("enc_short",
    "∀ n : Num, !(n > 32768) → store_extra(n) == 0",
    seq([strip(),@tactics.mp_tac(at("store_extra_range",["(n : Num)"])),@int.asm_arith_tac]))
  let _ = lemma("enc_long",
    "∀ n : Num, n > 32768 → store_extra(n) == SUC(store_extra(n-32768))",
    seq([strip(),@tactics.mp_tac(at("store_extra_range",["(n : Num)"])),
      @tactics.mp_tac(at("store_extra_range",["(n : Num)-32768"])),@int.asm_arith_tac]))
  let split = ["enc_part","enc_rest","enc_last"].map(thm)
  let _ = lemma("enc_partition",
    "∀ xs : \{bs}, APPEND(\{part},\{rest}) == xs && \{plen} <= 32768 && \{last} <= 1 && "+
    "\{plen} == (if \{chunk} > 32768 { 32768 } else { \{chunk} }) && "+
    "\{last} == (if \{plen} == \{chunk} { 1 } else { 0 }) && "+
    "(\{plen} == \{chunk} || LENGTH(\{rest}) < \{chunk})",
    seq([gen(),@class.asm_cases_tac(tm("\{chunk} > 32768")),arw(split+[thm("bulk_join"),l("APPEND_NIL"),thm("length_drop")]),
      @tactics.try_tac(solve(@int.asm_arith_tac)),
      have("32768 <= \{chunk}",@int.asm_arith_tac),
      have("!(32768 == \{chunk})",@int.asm_arith_tac),asimp([lt]),@int.asm_arith_tac]))
  let _ = lemma("enc_peel",
    "∀ xs : \{bs}, ∀ k : Num, "+
    "spec_store_blocks(xs) == (if \{plen} == \{chunk} { \{unit_bytes} } else { APPEND(\{unit_bytes},spec_store_blocks(\{rest})) }) && "+
    "store_prefix(xs,k) == (if \{unit_len} <= k { if \{plen} == \{chunk} { (\{plen},\{unit_bytes}) } else { store_add(\{plen},\{unit_bytes},store_prefix(\{rest},k-\{unit_len})) } } else { (0,NIL) })",
    seq([gen(),@class.asm_cases_tac(tm("\{chunk} > 32768")),
      arw(split+[thm("spec_store_blocks"),thm("store_prefix")]),
      @tactics.try_tac(solve(seq([asimp([thm("enc_short"),thm("store_stream"),thm("store_fit")])]))),
      have("32768 <= \{chunk}",@int.asm_arith_tac),
      have("!(32768 == \{chunk})",@int.asm_arith_tac),
      get_fact("enc_long",[chunk]),
      asimp([lt,thm("store_stream"),thm("store_fit"),thm("length_drop"),arith("32768+5 == 32773")])]))
  let _ = lemma("enc_add_pair",
    "∀ n : Num, ∀ xs : \{bs}, ∀ k : Num, ∀ ys : \{bs}, store_add(n,xs,(k,ys)) == (n+k,APPEND(xs,ys))",
    rw([thm("store_add"),@pair.thm("FST"),@pair.thm("SND")]))
  let _ = lemma("enc_add_assoc",
    "∀ n : Num, ∀ xs : \{bs}, ∀ k : Num, ∀ ys : \{bs}, ∀ z : (Num,\{bs}), "+
    "store_add(n,xs,store_add(k,ys,z)) == store_add(n+k,APPEND(xs,ys),z)",
    rw([thm("store_add"),@pair.thm("FST"),@pair.thm("SND"),a("ADD_ASSOC"),l("APPEND_ASSOC")]))
}
