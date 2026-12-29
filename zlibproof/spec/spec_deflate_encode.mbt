// A fuel of k describes k non-final blocks and exactly one final block.
// The final payload can be empty only when the entire input is empty.

///|
fn define_store() -> Unit raise {
  def("deflate_bound",
    "deflate_bound(n,f) == n + 5 * (if n == 0 { 1 } else { DIV(n+32767,32768) }) + f")
  def("store_extra","store_extra(n) == DIV(n-1,32768)")
  def("store_le16",
    "store_le16(n) == ([word(n),word(DIV(n,256))] : \{bs})")
  def("store_header",
    "store_header(last,n) == CONS((word(last) : Word[8]),APPEND(store_le16(n),store_le16(65535-n)))")
  def("store_block",
    "store_block(last,(xs : \{bs})) == APPEND(store_header(last,LENGTH(xs)),xs)")
  prim("store_stream",
    (
      #|store_stream(0,xs) == store_block(1,xs) &&
      #|store_stream(SUC(k),xs) ==
      #|  APPEND(store_block(0,take(32768,xs)),store_stream(k,drop(32768,xs)))
    ))
  def("spec_store_blocks",
    "spec_store_blocks((xs : \{bs})) == store_stream(store_extra(LENGTH(xs)),xs)")
  def("spec_deflate_raw_store","spec_deflate_raw_store(xs) == spec_store_blocks(xs)")
  def("store_be32",
    "store_be32(n) == ([word(DIV(n,16777216)),word(DIV(n,65536)),word(DIV(n,256)),word(n)] : \{bs})")
  prim("store_zhead",
    (
      $|store_zhead(NONE) == ([word(120),word(1)] : \{bs}) &&
      #|store_zhead(SOME(d)) == CONS(word(120),CONS(word(32),store_be32(adler32(d))))
    ),on="option")
  def("store_ghead",
    "store_ghead == ([word(31),word(139),word(8),word(0),word(0),word(0),word(0),word(0),word(0),word(255)] : \{bs})")
  def("store_gtail",
    "store_gtail(xs) == APPEND(serialise_i32(crc32(xs)),serialise_i32(word(LENGTH(xs))))")
  def("spec_zlib_deflate_store",
    "spec_zlib_deflate_store(d,xs) == APPEND(store_zhead(d),APPEND(spec_store_blocks(xs),store_be32(adler32(xs))))")
  def("spec_gzip_deflate_store",
    "spec_gzip_deflate_store(xs) == APPEND(store_ghead,APPEND(spec_store_blocks(xs),store_gtail(xs)))")
  // FST counts committed input. SND is exactly the visible prefix. The
  // wrapper commits the header and trailer as separate transactions.
  def("store_add",
    "store_add(n,(ys : \{bs}),(r : (Num,\{bs}))) == (n+FST(r),APPEND(ys,SND(r)))")
  prim("store_fit",
    (
      $|(store_fit : (Num,\{bs},Num) -> (Num,\{bs}))(0,xs,cap) ==
      #|  (if LENGTH(xs)+5 <= cap { (LENGTH(xs),store_block(1,xs)) } else { (0,NIL) }) &&
      #|store_fit(SUC(k),xs,cap) ==
      #|  (if 32773 <= cap {
      #|     store_add(32768,store_block(0,take(32768,xs)),store_fit(k,drop(32768,xs),cap-32773))
      #|   } else { (0,NIL) })
    ))
  def("store_prefix",
    "store_prefix((xs : \{bs}),cap) == store_fit(store_extra(LENGTH(xs)),xs,cap)")
  def("store_commit",
    (
      $|store_commit((head : \{bs}),xs,(tail : \{bs}),cap) ==
      #|  (if LENGTH(head) > cap { (0,NIL) }
      #|   else if LENGTH(head)+LENGTH(spec_store_blocks(xs))+LENGTH(tail) <= cap {
      #|     (LENGTH(xs),APPEND(head,APPEND(spec_store_blocks(xs),tail)))
      #|   } else { store_add(0,head,store_prefix(xs,cap-LENGTH(head))) })
    ),doc="OutputFull leaves the largest prefix of complete header, block and trailer transactions. Even with no room for the final trailer, all fitting blocks are committed.")
}

///|
fn store_lengths() -> Unit raise {
  let len = @lists.thm("LENGTH")
  let app = @lists.thm("LENGTH_APPEND")
  let add = @arith.thm("ADD_CLAUSES")
  let _ = lemma("store_header_length",
    "∀ b : Num, ∀ n : Num, LENGTH(store_header(b,n)) == 5",
    seq([rw([thm("store_header"),thm("store_le16"),len,app]),@int.arith_tac]))
  let _ = lemma("store_block_length",
    "∀ b : Num, ∀ xs : \{bs}, LENGTH(store_block(b,xs)) == LENGTH(xs)+5",
    seq([rw([thm("store_block"),app,thm("store_header_length")]),@int.arith_tac]))
  let _ = lemma("store_bound_extra",
    "∀ n : Num, ∀ f : Num, deflate_bound(n,f) == n+5*(store_extra(n)+1)+f",
    seq([gz_gen,rw([thm("deflate_bound"),thm("store_extra")]),@class.cond_cases_tac,
      @tactics.try_tac(@logic.solve(seq([arw([]),@tactics.conv_tac(@calc_num.num_reduce_conv),rw([])]))),
      have("(n : Num)+32767 == 32768*1+(n-1)",@int.asm_arith_tac),
      @simp.asm_simp_tac(ths([@arith.thm("DIV_MULT_ADD"),arith("!(32768 == 0)")])),
      @int.arith_tac]))
  let _ = lemma("store_extra_range",
    "∀ n : Num, 32768*store_extra(n) <= n && n <= 32768*(store_extra(n)+1) && (store_extra(n) == 0 || 32768*store_extra(n) < n)",
    seq([gz_gen,rw([thm("store_extra")]),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(n : Num)-1"),tm("32768")]),@arith.thm("DIVISION"))),
      @int.arith_tac]))
  let _ = lemma("store_stream_length",
    "∀ k : Num, ∀ xs : \{bs}, 32768*k <= LENGTH(xs) → LENGTH(store_stream(k,xs)) == LENGTH(xs)+5*(k+1)",
    seq([@nums.induct_tac,rw([thm("store_stream"),thm("store_block_length"),app]),
      @tactics.try_tac(@logic.solve(@int.arith_tac)),gz_strip,
      have("32768 <= LENGTH((xs : \{bs})) && 32768*(k : Num) <= LENGTH(drop(32768,xs))",
        seq([rw([thm("length_drop")]),@int.asm_arith_tac])),
      @logic.split_conjs(),@simp.asm_simp_tac(ths([thm("length_take")])),
      rw([thm("length_drop")]),@int.asm_arith_tac]))
  let _ = lemma("store_blocks_length",
    "∀ xs : \{bs}, LENGTH(spec_store_blocks(xs)) == LENGTH(xs)+5*(store_extra(LENGTH(xs))+1)",
    seq([gz_gen,rw([thm("spec_store_blocks")]),@tactics.match_mp_tac(thm("store_stream_length")),
      rw([thm("store_extra_range")])]))
  for (tag,expr,f) in [
    ("raw","spec_deflate_raw_store(xs)",0),
    ("zlib","spec_zlib_deflate_store(NONE,xs)",6),
    ("dict","spec_zlib_deflate_store(SOME(d),xs)",10),
    ("gzip","spec_gzip_deflate_store(xs)",18),
  ] {
    let bind = if f == 10 { "∀ d : \{bs}, " } else { "" }
    let _ = lemma("deflate_store_"+tag+"_length",
      bind+"∀ xs : \{bs}, LENGTH(\{expr}) == deflate_bound(LENGTH(xs),\{f})",
      seq([rw(["spec_deflate_raw_store","spec_zlib_deflate_store","spec_gzip_deflate_store",
        "store_zhead","store_ghead","store_gtail","store_be32","serialise_i32_length",
        "store_blocks_length","store_bound_extra"].map(thm)+[app,len,add]),@int.arith_tac]),kind="theorem")
  }
}
