// At the boundary between the two passes, the count, fixed price and
// serialized commands all come from one and the same scan witness.

///|
let std_tail_mem = "arr(val(\{std_tree_ptr})+4,TL(\{std_scratch0}))"
///|
fn std_scratch_head() -> Unit raise {
  let l = @lists.thm
  let _ = lemma("enc_std_scratch_head","∀ work : Word[32], ∀ scratch0 : \{word_list}, "+
    "val(work)+360512 <= 4294967296 && LENGTH(scratch0) == 8192 → LENGTH(TL(scratch0)) == 8191 && "+
    "arr(val(\{std_tree_ptr}),scratch0) == star(\{cell("work",327744,"HD(scratch0)")},\{std_tail_mem})",
    seq([strip(),get_fact("enc_dest",[wp,"327744"]),get_fact("nonempty_cons",[std_scratch0],tac=@int.asm_arith_tac),
      subst_vars(),both([l("HD"),l("TL"),l("LENGTH"),thm("arr_cons")]),arw([]),@int.asm_arith_tac]))
}
