// Packed half-word steps in encode_block. The matcher only needs an
// opaque unsigned value. The two stored lengths must be exact LE16s.

///|
fn half_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let k = "(k : Word[32])"
  let al = "(al : Num)"
  let off = "(off : Num)"
  let x = "(x : Word[32])"
  let old = "(old : \{bs})"
  let bytes = "(ys : \{bs})"
  let base = "(a : Num)"
  let zs = "(zs : \{bs})"
  let addr = "val(\{k})+\{off} == \{base}+LENGTH(\{bytes})"
  let state = "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "vs0 == \{v} && ls == \{lc} && star(star(pts(\{base},\{bytes}),pts(a+LENGTH(ys)+2,\{zs})),\{frame},h)"
  let mem = (s : String)=>region(stars(["pts(a,APPEND(ys,APPEND(\{s},zs)))"],frame))
  let before = mem(old)
  let load = "deserialise_i32(sign_extend(U,4,old))"
  let len = lemma("enc_le16_length","∀ n : Num, LENGTH(store_le16(n)) == 2",
    seq([rw([thm("store_le16"),l("LENGTH")]),calc(),rw([])]))
  let pack = lemma("enc_store16_low","∀ x : Word[32], "+
    "bytes_takefill(zero_byte,tp_num_length(Tp_i16),serialise_i32(x)) == store_le16(val(x))",
    rw([thm("enc_serial"),thm("store_le16"),@wasm.thm("tp_num_length"),arith("2 == SUC(SUC(0))"),
      @wasm.thm("bytes_takefill"),@wasm.thm("takefill")]))
  let focus = lemma("enc_half_focus","∀ a : Num, ∀ ys : \{bs}, ∀ old : \{bs}, ∀ zs : \{bs}, LENGTH(old) == 2 → "+
    "pts(a,APPEND(ys,APPEND(old,zs))) == star(pts(a+LENGTH(ys),old),star(pts(a,ys),pts(a+LENGTH(ys)+2,zs)))",
    seq([strip(),arw([thm("pts_split"),thm("star_left_comm")])]))
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ a : Num, ∀ ys : \{bs}, ∀ old : \{bs}, ∀ zs : \{bs}, "+
    "∀ fp : \{rty}, ∀ k : Word[32], ∀ al : Num, ∀ off : Num, "
  for write in [false,true] {
    let op = if write {"store"} else {"load"}
    let args = [state,k,al,off,"Tp_i16",if write {x} else {"U"},old]
    let rule = at("sl_"+op+"_packed_i32",args)
    let part = @basics.strip_comb(@basics.dest_imp(@kernel.concl(rule)).1).1.to_array()
    let entry = "st(APPEND(v,\{values(if write {["k","x"]} else {["k"]})}),l,\{before})"
    let after = if write {"[Store(T_i32,SOME(Tp_i16),al,off)],st(v,l,\{mem("store_le16(val(x))")})"} else {
      "[Load(T_i32,SOME((Tp_i16,U)),al,off)],st(APPEND(v,\{values([load])}),l,\{before})"
    }
    let entail = seq([gen(),rw([thm("st"),thm("star_pure_r"),@class.thm("ETA_AX")]),
      strip(),subst_vars(),@tactics.try_tac(exs([v])),
      @tactics.mp_tac(at("enc_half_focus",[base,bytes,old,zs])),
      @tactics.mp_tac(at("enc_half_focus",[base,bytes,"store_le16(val(\{x}))",zs])),
      arw([len]),@tactics.disch_tac,@tactics.disch_tac,
      take_star(),arw([pack,thm("star_assoc"),thm("star_pure_r"),@class.thm("ETA_AX")])])
    let _ = lemma("enc_"+op+"16_split",vars+(if write {"∀ x : Word[32], "} else {""})+
      "LENGTH(old) == 2 && \{addr} → sl_triple(\{entry},\{after})",
      seq([strip(),@tactics.match_mp_tac(thm("sl_conseq")),
        @tactics.exists_tac(part[0]),@tactics.exists_tac(part[2]),@tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(@list.List([solve(seq([@tactics.match_mp_tac(rule),arw([@wasm.thm("tp_num_length")])])),
          entail]))]))
  }
  let j = "(j : Word[32])"
  let i = "val(\{j})"
  let piece = "take(2,drop(\{i},\{xs}))"
  let view = region(stars(["pts(val(\{src}),\{xs})"],frame))
  let _ = lemma("enc_load16","∀ v : List[Value], ∀ l : List[Value], ∀ src : Word[32], ∀ xs : \{bs}, "+
    "∀ fp : \{rty}, ∀ j : Word[32], ∀ al : Num, val(src)+LENGTH(xs) <= 4294967296 && val(j)+2 <= LENGTH(xs) → "+
    "sl_triple(st(APPEND(v,\{values(["word_add(src,j)"])}),l,\{view}),[Load(T_i32,SOME((Tp_i16,U)),al,0)],"+
    "st(APPEND(v,\{values(["deserialise_i32(sign_extend(U,4,\{piece}))"])}),l,\{view}))",
    seq([strip(),@tactics.mp_tac(at("enc_load16_split",[v,lc,"val(\{src})","take(\{i},\{xs})",piece,
      "drop(2,drop(\{i},\{xs}))","(fp : \{rty})","word_add(\{src},\{j})",al,"0"])),
      have("\{i} <= \{chunk} && val(\{src})+\{i} < 4294967296",@int.asm_arith_tac),@logic.split_conjs(),
      asimp([thm("val_add_nowrap"),thm("bulk_join"),thm("length_take"),thm("bulk_slice_length"),a("ADD_CLAUSES")])]))
  let next = "APPEND(\{prefix_bytes},store_le16(val(\{x})))"
  let out = (p : String)=>region(stars([output(p)],frame))
  let _ = lemma("enc_put16","∀ v : List[Value], ∀ l : List[Value], ∀ dst : Word[32], ∀ buf : \{bs}, ∀ prefix : \{bs}, "+
    "∀ fp : \{rty}, ∀ k : Word[32], ∀ al : Num, ∀ off : Num, ∀ x : Word[32], "+
    "\{pos}+2 <= \{cap} && val(k)+off == val(dst)+LENGTH(prefix) → "+
    "sl_triple(st(APPEND(v,\{values(["k","x"])}),l,\{out(prefix_bytes)}),[Store(T_i32,SOME(Tp_i16),al,off)],st(v,l,\{out(next)}))",
    seq([strip(),@tactics.mp_tac(at("enc_store16_split",[v,lc,"val(\{dst})",prefix_bytes,"take(2,drop(\{pos},\{buf}))",
      "drop(2,drop(\{pos},\{buf}))","(fp : \{rty})",k,al,off,x])),
      asimp([thm("enc_out"),thm("bulk_join"),thm("bulk_slice_length"),len,l("LENGTH_APPEND"),@equal.gsym(l("APPEND_ASSOC"))]),
      rw([thm("enc_drop")])]))
  ignore(focus)
}
