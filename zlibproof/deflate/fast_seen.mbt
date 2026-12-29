// The byte writer can discharge a field as soon as its low bits are
// visible. This works for a partly drained accumulator and for the last
// byte, where the unconsumed bits must not extend the member's cursor.

///|
fn seen_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let ip = fast_ip
  let w = wire_bytes
  let n = "(n : Num)"
  let x = "(x : Num)"
  let r = "(r : Num)"
  let y = "(y : Num)"
  let pos = "8*LENGTH(\{w})"
  let seen = "enc_seen(\{ip},\{w},x,r)"
  let joined = "FST(append_bits(x,r,y,n))"
  let vars = "∀ ip : \{bs}, ∀ wire : \{bs}, ∀ x : Num, ∀ r : Num, "
  let _ = lemma("enc_seen_field",vars+"∀ y : Num, ∀ n : Num, x < EXP(2,r) && "+
    "enc_seen(ip,wire,\{joined},r+n) → \{seen} && fixed_field(ip,\{pos}+r,n,y)",
    seq([gen(),rw([thm("enc_seen"),thm("fixed_field"),thm("in_bits")]),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      subst_vars(),@tactics.mp_tac(at("append_bits_inverse",["APPEND(\{w},(z : \{bs}))",pos,r,n,x,y])),arw([]),
      strip(),arw([]),@tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([@int.asm_arith_tac,solve(seq([exs(["(z : \{bs})"]),rw([])]))]))]))
  let fs = "(fs : \{fast_fields_ty})"
  let width = "SND(pack_fields(\{fs}))"
  let bits = "FST(pack_fields(\{fs}))"
  let _ = lemma("enc_seen_fields",vars+"∀ fs : \{fast_fields_ty}, x < EXP(2,r) && packet_legal(fs) && "+
    "enc_seen(ip,wire,x+EXP(2,r)*\{bits},r+\{width}) → \{seen} && write_fields(fs,ip,\{pos}+r)",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      get_fact("enc_seen_field",[ip,w,x,r,bits,width],tac=arw([thm("append_bits"),@pair.thm("FST")])),
      @tactics.mp_tac(at("pack_fields_inverse",[fs,ip,"\{pos}+\{r}","0"])),
      both([thm("fixed_field")]),@logic.split_conjs(),arw([a("ADD_CLAUSES")])]))
  let byte = "[(word(\{x}) : Word[8])]"
  let next = "APPEND(\{w},\{byte})"
  let z = "(z : \{bs})"
  let input = "APPEND(\{w},APPEND(\{byte},\{z}))"
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let _ = lemma("enc_seen_drain",vars+"enc_seen(ip,\{next},DIV(x,256),r) → enc_seen(ip,wire,x,8+r)",
    seq([rw([thm("enc_seen"),thm("in_bits"),app,l("LENGTH_APPEND"),l("LENGTH")]),gen(),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.undisch_then(tm("\{ip} == \{input}"),t=>@tactics.subst_all_tac(t)),
      @tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([
        solve(seq([exs(["APPEND(\{byte},\{z})"]),rw([])])),@int.asm_arith_tac,
        seq([both([arith("∀ i : Num, 8*(i+SUC(0)) == 8*i+8"),thm("store_read_split"),thm("store_read8"),
          thm("zbyte"),l("EL_APPEND"),arith("∀ i : Num, !(i < i) && i-i == 0"),l("APPEND"),l("EL"),l("HD"),l("LENGTH"),
          @words.thm("VAL_WORD"),@words.thm("DIMINDEX_8")]),arw([]),calc(),rw([@words.thm("VAL_WORD"),@words.thm("DIMINDEX_8")]),calc(),
          @tactics.mp_tac(@bool.ispecl(@list.List([tm(x),tm("256")]),a("DIVISION"))),@int.arith_tac]),
      ]))]))
}

///|
fn pending_rules() -> Unit raise {
  let ip = fast_ip
  let w = wire_bytes
  let n = "(n : Num)"
  let x = "(x : Num)"
  let r = "(r : Num)"
  let vars = "∀ ip : \{bs}, ∀ prefix : \{bs}, ∀ n : Num, ∀ x : Num, ∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, "
  let params = [prefix_bytes,n,x,w,wire_carry,wire_bits]
  let pending = "enc_pending(\{params.join(",")})"
  let end_ = "enc_seen(\{ip},\{w},\{wire_carry},\{wire_bits})"
  let start = "enc_seen(\{ip},\{prefix_bytes},\{x},\{n})"
  let byte = "APPEND(\{prefix_bytes},[(word(\{x}) : Word[8])])"
  let base = seq([get_fact("enc_pending_last",params,tac=seq([arw([]),@int.asm_arith_tac])),subst_vars(),arw([])])
  let next = [ip,byte,"\{n}-8","DIV(\{x},256)",w,wire_carry,wire_bits]
  let step = seq([@class.asm_cases_tac(tm("\{n} < 8")),@tactics.try_tac(solve(base)),
    get_fact("enc_pending_next",params,tac=seq([arw([]),@int.asm_arith_tac])),
    @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List(next.map(tm)),t))),
    @tactics.thenl(@tactics.ants_tac,@list.List([seq([arw([]),@int.asm_arith_tac]),
      seq([@tactics.disch_tac,@tactics.mp_tac(at("enc_seen_drain",[ip,prefix_bytes,x,"\{n}-8"])),
        have("8+(\{n}-8) == n",@int.asm_arith_tac),arw([])])]))])
  let _ = lemma("enc_seen_pending_rank","∀ j : Num, "+vars+"DIV(n,8) <= j && \{pending} && \{end_} → \{start}",
    @tactics.thenl(seq([@nums.induct_tac,strip()]),@list.List([
      seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm(n),tm("8")]),@arith.thm("DIVISION"))),
        @tactics.disch_tac,base]),step])))
  let _ = lemma("enc_seen_pending",vars+"\{pending} && \{end_} → \{start}",
    seq([strip(),@tactics.mp_tac(at("enc_seen_pending_rank",["DIV(\{n},8)",ip]+params)),arw([@arith.thm("LE_REFL")])]),kind="theorem")
  let _ = lemma("enc_seen_zeroes","∀ ip : \{bs}, ∀ prefix : \{bs}, ∀ x : Num, ∀ r : Num, ∀ n : Num, "+
    "x < EXP(2,r) && r <= n && \{start} → enc_seen(ip,prefix,x,r)",
    seq([strip(),get_fact("enc_seen_field",[ip,prefix_bytes,x,r,"0","\{n}-\{r}"],tac=seq([
      have("\{r}+(\{n}-\{r}) == n",@int.asm_arith_tac),arw([thm("append_bits"),@pair.thm("FST"),@arith.thm("MULT_CLAUSES"),@arith.thm("ADD_CLAUSES")])])),
      arw([])]))
  let _ = lemma("enc_seen_flush","∀ ip : \{bs}, ∀ prefix : \{bs}, ∀ x : Num, ∀ r : Num, "+
    "x < EXP(2,r) && r < 8 && enc_seen(ip,\{byte},0,0) → enc_seen(ip,prefix,x,r)",
    seq([strip(),have("\{x} < 256",seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm("2"),tm(r),tm("8")]),@arith.thm("LE_EXP"))),
        calc(),@int.asm_arith_tac])),
      get_fact("enc_seen_drain",[ip,prefix_bytes,x,"0"],tac=asimp([@arith.thm("DIV_LT")])),
      @tactics.mp_tac(at("enc_seen_zeroes",[ip,prefix_bytes,x,r,"8"])),both([@arith.thm("ADD_CLAUSES")]),have("\{r} <= 8",@int.asm_arith_tac),arw([])]))
}
