// At the ABI, an arbitrary heap accounts for every byte outside the
// arguments. Only init reads a MoonBit header. Update does not depend
// on either header and permits empty input at any address.

///|
let mem_type = "(Limit_t,List[Word[8]])"

///|
let outside_frame = "crc_outside((outside : \{heap}))"

///|
let table_pre = "8192 <= LENGTH((buf : \{bs})) && crc_table_ok(take(8192,buf))"

///|
fn abi_frame(init : Bool) -> String {
  if init {
    outside_frame
  } else {
    "star(pts(val((t : Word[32]))+8192,drop(8192,(buf : \{bs}))),\{outside_frame})"
  }
}

///|
fn image(init : Bool, data : String, m : String) -> String {
  let second = if init {
    "(val(word_sub(t,word(4))),serialise_i32(\{init_len}))"
  } else {
    "(val((src : Word[32])),(input : \{bs}))"
  }
  "region_image([(val((t : Word[32])),\{data}),\{second}],(outside : \{heap}),\{m})"
}

///|
fn layout_rules() -> Unit raise {
  def("crc_outside","\{outside_frame} == ((h : \{heap}) => h == outside)")
  let frame = "(h1 : \{heap}) => (c : Bool) && (fr : \{hprop})(h1)"
  let _ = lemma("crc_frame",
    "∀ a : \{hprop}, ∀ b : \{hprop}, ∀ c : Bool, ∀ fr : \{hprop}, ∀ h : \{heap}, star(a,star(b,\{frame}),h) == (c && star(a,star(b,fr),h))",
    seq([gen(),rw([@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")])]))
  let _ = lemma("crc_same_bytes",
    "∀ rs : List[(Num,\{bs})], ∀ outside : \{heap}, ∀ m : \{mem_type}, ∀ m2 : \{mem_type}, region_image(rs,outside,m) && region_image(rs,outside,m2) → SND(m2) == SND(m)",
    seq([rw([thm("region_image")]),strip(),
      rw([@equal.gsym(thm("pts_heap_eq")),@equal.gsym(thm("heap_of_pts_heap"))]),arw([])]))
  let _ = lemma("crc_take_left",
    "∀ xs : \{bs}, ∀ ys : \{bs}, take(LENGTH(xs),APPEND(xs,ys)) == xs",
    seq([@lists.list_induct_tac,arw([@lists.thm("LENGTH"),@lists.thm("APPEND"),@wasm.thm("take")])]))
  let _ = lemma("crc_written_ok",
    "∀ buf : \{bs}, !(LENGTH(buf) < 8192) → crc_table_ok(take(8192,\{written}))",
    seq([strip(),@tactics.mp_tac(at("crc_take_left",["words_bytes(crc_slices)","drop(8192,(buf : \{bs}))"])),
      arw([thm("crc_table_size"),thm("crc_table_ok")])]))
  let rules = [thm("crc_outside"),@equal.gsym(thm("region_whole")),thm("region_cons"),
    @pair.thm("FST"),@pair.thm("SND")]
  let decl = "∀ t : Word[32], ∀ buf : \{bs}, ∀ outside : \{heap}, ∀ m : \{mem_type}, "
  let _ = lemma("crc_init_layout",
    decl+"∀ data : \{bs}, \{init_mem("data",abi_frame(true))}(heap_of(m)) == \{image(true,"data","m")}",
    rw(rules))
  let focus = lemma("crc_update_focus",
    "∀ t : Word[32], ∀ buf : \{bs}, \{table_pre} → pts(val(t),buf) == star(arr(val(t),crc_slices),pts(val(t)+8192,drop(8192,buf)))",
    seq([rw([thm("crc_table_ok")]),strip(),
      @tactics.mp_tac(@equal.ap_term(tm("pts(val((t : Word[32])))"),at("bulk_join",["(buf : \{bs})","8192"]))),
      arw([thm("pts_split"),thm("arr"),thm("crc_table_size")]),@tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t)))]))
  let _ = lemma("crc_update_layout",
    decl+"∀ src : Word[32], ∀ input : \{bs}, \{table_pre} → (\{update_mem(abi_frame(false))}(heap_of(m)) == \{image(false,"buf","m")})",
    seq([strip(),asimp(rules+[focus]+star_rules())]))
}
