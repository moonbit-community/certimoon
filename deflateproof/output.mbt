// The prefix is the stream in wire order. Its uncommitted suffix always
// comes from the original dirty destination, even across a failed call.

///|
let buf = "(buf : \{bs})"

///|
let prefix_bytes = "(prefix : \{bs})"

///|
let cap = "LENGTH(\{buf})"

///|
let pos = "LENGTH(\{prefix_bytes})"

///|
let dst = "(dst : Word[32])"

///|
let src = "(src : Word[32])"

///|
let xs = "(xs : \{bs})"

///|
let source = "(input : \{bs})"

///|
let source_len = "LENGTH(\{source})"

///|
fn output(p : String) -> String {
  "enc_out(\{dst},\{buf},\{p})"
}

///|
fn output_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let drop = @wasm.thm("drop")
  def("enc_out","\{output(prefix_bytes)} == pts(val(dst),APPEND(prefix,drop(LENGTH(prefix),buf)))")
  let _ = lemma("enc_drop",
    "∀ n : Num, ∀ xs : \{bs}, ∀ i : Num, drop(n,drop(i,xs)) == drop(i+n,xs)",
    seq([@nums.induct_tac,rw([drop,a("ADD_CLAUSES")]),drop_successor()]))
  let _ = lemma("enc_advance",
    "∀ xs : \{bs}, ∀ i : Num, i < LENGTH(xs) → drop(i,xs) == CONS(EL(i,xs),drop(i+1,xs))",
    seq([@lists.list_induct_tac,@nums.induct_tac,
      arw([l("LENGTH"),a("LT"),a("LT_SUC"),l("EL"),l("HD"),l("TL"),
        a("ADD_CLAUSES"),drop,arith("1 == SUC(0)")]),rw([a("ADD1")]),@tactics.first_assum(t=>@tactics.match_accept_tac(t))]))
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ dst : Word[32], ∀ buf : \{bs}, ∀ prefix : \{bs}, ∀ fp : \{rty}, "
  let pre = output(prefix_bytes)
  let rm = (out : String)=>region("star(\{out},\{frame})")
  let addr = "(k : Word[32])"
  let x = "(x : Word[32])"
  let next = output("APPEND(\{prefix_bytes},[(word_zx(\{x}) : Word[8])])")
  let _ = lemma("enc_put",
    vars+"∀ k : Word[32], ∀ al : Num, ∀ off : Num, ∀ x : Word[32], "+
    "LENGTH(prefix) < LENGTH(buf) && val(k)+off == val(dst)+LENGTH(prefix) → "+
    "sl_triple(st(APPEND(v,\{values(["k","x"])}),l,\{rm(pre)}),[Store(T_i32,SOME(Tp_i8),al,off)],st(v,l,\{rm(next)}))",
    seq([strip(),get_fact("enc_advance",[buf,pos],tac=arw([])),
      @tactics.mp_tac(at("st_store_byte_split",["(v : List[Value])","(l : List[Value])",
        "val(\{dst})",prefix_bytes,"EL(\{pos},\{buf})","drop(\{pos}+1,\{buf})","(fp : \{rty})",addr,"(al : Num)","(off : Num)",x])),
      arw([thm("enc_out"),app,l("LENGTH_APPEND"),l("LENGTH"),l("APPEND"),@class.thm("ETA_AX"),arith("SUC(0) == 1")])]))
  let data = "pts(val(\{src}),\{xs})"
  let mem = (p : String)=>region(stars([output(p),data],frame))
  let off = "val(\{dst})+\{pos}"
  let endpos = "\{off}+LENGTH(\{xs})"
  let suffix = "drop(\{pos}+LENGTH(\{xs}),\{buf})"
  let old = "take(LENGTH(\{xs}),drop(\{pos},\{buf}))"
  let fr = region(stars(["pts(val(\{dst}),\{prefix_bytes})","pts(\{endpos},\{suffix})"],frame))
  let _ = lemma("enc_copy",
    vars+"∀ d : Word[32], ∀ src : Word[32], ∀ xs : \{bs}, ∀ k : Word[32], "+
    "0 < LENGTH(xs) && val(k) == LENGTH(xs) && val(d) == val(dst)+LENGTH(prefix) && "+
    "LENGTH(prefix)+LENGTH(xs) <= LENGTH(buf) && val(dst)+LENGTH(buf) <= 4294967296 && val(src)+LENGTH(xs) <= 4294967296 → "+
    "sl_triple(st(APPEND(v,\{values(["d","src","k"])}),l,\{mem(prefix_bytes)}),[Memory_copy],st(v,l,\{mem("APPEND(\{prefix_bytes},\{xs})")}))",
    seq([strip(),
      have("LENGTH(\{old}) == LENGTH(\{xs})",seq([@tactics.match_mp_tac(thm("bulk_slice_length")),arw([])])),
      @tactics.mp_tac(at("st_memory_copy_nonempty",["(d : Word[32])",src,addr,"(v : List[Value])","(l : List[Value])",old,xs,fr])),
      @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,@tactics.all_tac])),
      @logic.beta_goal(),
      have("pts(\{off},drop(\{pos},\{buf})) == star(pts(\{off},\{old}),pts(\{endpos},\{suffix}))",
        seq([@tactics.mp_tac(@equal.ap_term(tm("pts(\{off})"),at("bulk_join",["drop(\{pos},\{buf})","LENGTH(\{xs})"]))),
          arw([thm("pts_split"),thm("enc_drop")]),@tactics.disch_then(t=>@tactics.accept_tac(@equal.sym(t)))])),
      arw([thm("enc_out"),thm("pts_split"),l("LENGTH_APPEND"),@class.thm("ETA_AX"),a("ADD_ASSOC")]+star_rules())]))
}

///|
fn drop_successor() -> @tactics.Tactic raise {
  seq([@lists.list_induct_tac,@nums.induct_tac,
    arw([@wasm.thm("drop"),@arith.thm("ADD_CLAUSES")])])
}
