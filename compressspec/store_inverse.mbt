///|
let store_calc : @tactics.Tactic = @tactics.conv_tac(@calc_num.num_reduce_conv)

///|
fn store_simp(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_simp_tac(ths(ts))
}

///|
let store_lists = "∀ p : \{bs}, ∀ xs : \{bs}, ∀ z : \{bs}, "

///|
fn store_bytes_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let _ = lemma("store_slice",
    "∀ xs : \{bs}, ∀ ys : \{bs}, take(LENGTH(xs),APPEND(xs,ys)) == xs && drop(LENGTH(xs),APPEND(xs,ys)) == ys",
    seq([@lists.list_induct_tac,arw([l("LENGTH"),l("APPEND"),@wasm.thm("take"),@wasm.thm("drop")])]))
  let _ = lemma("store_slice_head",
    "∀ xs : \{bs}, ∀ i : Num, ∀ n : Num, i < LENGTH(xs) → take(SUC(n),drop(i,xs)) == CONS(EL(i,xs),take(n,drop(SUC(i),xs)))",
    seq([@lists.list_induct_tac,@nums.induct_tac,
      arw([l("LENGTH"),a("LT"),a("LT_SUC"),l("EL"),l("HD"),l("TL"),
        a("ADD_CLAUSES"),@wasm.thm("take"),@wasm.thm("drop"),arith("1 == SUC(0)")])]))
  let _ = lemma("store_bytes_slice",
    "∀ n : Num, ∀ input : \{bs}, ∀ i : Num, ∀ hist : \{bs}, i+n <= LENGTH(input) → REVERSE(stored_bytes(n,input,i,hist)) == APPEND(REVERSE(hist),take(n,drop(i,input))) && LENGTH(stored_bytes(n,input,i,hist)) == LENGTH(hist)+n",
    seq([@nums.induct_tac,
      rw([thm("stored_bytes"),@wasm.thm("take"),l("APPEND_NIL"),a("ADD_CLAUSES")]),
      gz_strip,
      have("(i : Num) < LENGTH((input : \{bs})) && i+1+(n : Num) <= LENGTH(input)",@int.asm_arith_tac),
      @logic.split_conjs(),
      store_simp([thm("store_slice_head"),a("ADD1"),l("REVERSE"),l("LENGTH"),app,l("APPEND")]),
      @int.asm_arith_tac]))
  let _ = lemma("store_payload",
    store_lists+"∀ h : \{bs}, stored_bytes(LENGTH(xs),APPEND(p,APPEND(xs,z)),LENGTH(p),h) == APPEND(REVERSE(xs),h)",
    seq([gz_gen,@tactics.mp_tac(at("store_bytes_slice",["LENGTH((xs : \{bs}))",
      "APPEND((p : \{bs}),APPEND(xs,(z : \{bs})))","LENGTH((p : \{bs}))","(h : \{bs})"])),
      rw([l("LENGTH_APPEND"),thm("store_slice")]),
      @tactics.thenl(@tactics.ants_tac,@list.List([@int.arith_tac,
        @tactics.disch_then(t=>@tactics.mp_tac(@equal.ap_term(tm("(REVERSE : (\{bs}) -> \{bs})"),@bool.conjunct1(t))))])),
      rw([l("REVERSE_APPEND"),l("REVERSE_REVERSE")])]))
  let _ = lemma("store_le16_read",
    "∀ n : Num, n < 65536 → MOD(n,256)+256*MOD(DIV(n,256),256) == n",
    seq([gz_strip,@tactics.mp_tac(@bool.ispecl(@list.List([tm("(n : Num)"),tm("256")]),a("DIVISION"))),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("DIV((n : Num),256)"),tm("256")]),a("DIVISION"))),
      rw([a("DIV_DIV")]),store_calc,have("DIV((n : Num),65536) == 0",
        seq([@tactics.match_mp_tac(a("DIV_LT")),arw([])])),arw([]),@int.arith_tac]))
  let _ = lemma("store_fields",
    "∀ p : \{bs}, ∀ z : \{bs}, ∀ b : Num, ∀ n : Num, b <= 1 && n <= 32768 → "+
    "stream_bit(APPEND(p,APPEND(store_header(b,n),z)),8*LENGTH(p)) == b && "+
    "le_bits(APPEND(p,APPEND(store_header(b,n),z)),8*LENGTH(p)+1,2) == 0 && "+
    "le_bits(APPEND(p,APPEND(store_header(b,n),z)),8*(LENGTH(p)+1),16) == n && "+
    "le_bits(APPEND(p,APPEND(store_header(b,n),z)),8*(LENGTH(p)+1)+16,16) == 65535-n",
    seq([gz_strip,
      rw([arith("∀ i : Num, 8*(i+1)+16 == 8*(i+3)"),thm("store_last"),thm("store_tag_bits"),
        thm("store_read16"),thm("store_header"),thm("store_le16"),thm("zbyte"),l("APPEND"),
        l("EL_APPEND"),arith("∀ x : Num, !(x < x) && !(x+1 < x) && !(x+1+1 < x) && !(x+3 < x) && !(x+3+1 < x)"),
        arith("∀ x : Num, x-x == 0 && x+1-x == 1 && x+1+1-x == 2 && x+3-x == 3 && x+3+1-x == 4"),
        l("EL_CONS"),@words.thm("VAL_WORD"),@words.thm("DIMINDEX_8")]),
      rw([l("LENGTH")]),store_calc,rw([@words.thm("VAL_WORD"),@words.thm("DIMINDEX_8")]),store_calc,rw([]),
      have("(b : Num) < 2 && b < 256 && (n : Num) < 65536 && 65535-n < 65536",@int.asm_arith_tac),
      @logic.split_conjs(),store_simp([a("MOD_LT"),a("DIV_LT"),thm("store_le16_read")]),store_calc,rw([])]))
}

///|
let store_env = "∀ seed : \{bs}, ∀ lim : Option[Num], ∀ win : Num, ∀ h : \{bs}, "

///|
fn store_step_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let p = "(p : \{bs})"
  let xs = "(xs : \{bs})"
  let z = "(z : \{bs})"
  let b = "(b : Num)"
  let hdr = "store_header(\{b},LENGTH(\{xs}))"
  let data = "APPEND(\{p},APPEND(\{hdr},APPEND(\{xs},\{z})))"
  let _ = lemma("store_bytes_exact",store_lists+"∀ b : Num, ∀ h : \{bs}, "+
    "stored_bytes(LENGTH(xs),\{data},LENGTH(p)+1+4,h) == APPEND(REVERSE(xs),h)",
    seq([gz_gen,@tactics.mp_tac(at("store_payload",["APPEND(\{p},\{hdr})",xs,z,"(h : \{bs})"])),
      rw([@equal.gsym(l("APPEND_ASSOC")),l("LENGTH_APPEND"),thm("store_header_length"),
        arith("∀ i : Num, i+1+4 == i+5")])]))
  let _ = lemma("store_step",store_lists+store_env+"∀ b : Num, "+
    "b <= 1 && LENGTH(xs) <= 32768 && within_limit(lim,LENGTH(h)+LENGTH(xs)) → "+
    "seed_step(seed,lim,win,APPEND(p,APPEND(store_block(b,xs),z)),ZState(8*LENGTH(p),h,Header)) == "+
    "(if b == 1 { Halt(Ok(APPEND(REVERSE(h),xs),8*(LENGTH(p)+LENGTH(store_block(b,xs))))) } "+
    "else { Next(ZState(8*(LENGTH(p)+LENGTH(store_block(b,xs))),APPEND(REVERSE(xs),h),Header)) })",
    seq([gz_strip,
      @tactics.mp_tac(at("store_fields",[p,"APPEND(\{xs},\{z})",b,"LENGTH(\{xs})"])),
      arw([]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      have("LENGTH(\{data}) == LENGTH(p)+5+LENGTH(xs)+LENGTH(z)",
        seq([rw([l("LENGTH_APPEND"),thm("store_header_length")]),@int.arith_tac])),
      have("in_bits(\{data},8*LENGTH(p),3) && in_bits(\{data},8*(LENGTH(p)+1),32) && "+
        "in_bits(\{data},8*(LENGTH(p)+1),32+8*LENGTH(xs)) && LENGTH(xs)+(65535-LENGTH(xs)) == 65535",
        seq([rw([thm("in_bits")]),@int.asm_arith_tac])),
      @logic.split_conjs(),
      arw(["store_block","seed_step","seed_command","zphase","history","cursor","phase_command",
        "block_command","stored_command","store_div8","store_bytes_exact",
        "commit_command","advances","produced","store_header_length"].map(thm)+
        [@equal.gsym(l("APPEND_ASSOC")),@pair.thm("FST"),@pair.thm("SND"),l("LENGTH_APPEND"),
          l("LENGTH_REVERSE"),l("REVERSE_APPEND"),l("REVERSE_REVERSE"),
          arith("∀ i : Num, ∀ n : Num, 8*(i+1)+32+8*n == 8*(i+(5+n))")]),
      have("within_limit((lim : Option[Num]),LENGTH(\{xs})+LENGTH((h : \{bs})))",
        seq([@simp.once_rewrite_tac(ths([a("ADD_SYM")])),arw([])])),
      arw([]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac,arw([])])),@int.asm_arith_tac]))
}

///|
fn store_walk_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let p = "(p : \{bs})"
  let xs = "(xs : \{bs})"
  let z = "(z : \{bs})"
  let seed = "(seed : \{bs})"
  let lim = "(lim : Option[Num])"
  let win = "(win : Num)"
  let h = "(h : \{bs})"
  let k = "(k : Num)"
  let r = "(r : Num)"
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let _ = lemma("store_limit",
    "∀ lim : Option[Num], ∀ n : Num, ∀ m : Num, within_limit(lim,n) && m <= n → within_limit(lim,m)",
    seq([gz_gen,@tactics.struct_cases_tac(@bool.ispec(tm(lim),@ind_types.cases("option"))),
      rw([thm("within_limit")]),@int.arith_tac]))
  let part = "take(32768,\{xs})"
  let rest = "drop(32768,\{xs})"
  let block = "store_block(0,\{part})"
  let tail = "APPEND(store_stream(\{k},\{rest}),\{z})"
  let more = "APPEND(\{p},\{block})"
  let hist = "APPEND(REVERSE(\{part}),\{h})"
  let _ = lemma("store_walk",
    "∀ k : Num, "+store_lists+store_env+"∀ r : Num, "+
    "32768*k <= LENGTH(xs) && LENGTH(xs) <= 32768*(k+1) && within_limit(lim,LENGTH(h)+LENGTH(xs)) → "+
    "seed_walk(SUC(k+r),seed,lim,win,APPEND(p,APPEND(store_stream(k,xs),z)),ZState(8*LENGTH(p),h,Header)) == "+
    "Ok(APPEND(REVERSE(h),xs),8*(LENGTH(p)+LENGTH(store_stream(k,xs))))",
    @tactics.thenl(@nums.induct_tac,@list.List([
      seq([gz_strip,have("LENGTH(\{xs}) <= 32768",@int.asm_arith_tac),
        rw([thm("store_stream"),thm("seed_walk")]),
        store_simp([thm("store_step"),arith("1 <= 1"),thm("resume_walk")])]),
      seq([gz_strip,
        have("32768 <= LENGTH(\{xs})",@int.asm_arith_tac),
        have("LENGTH(\{part}) == 32768",store_simp([thm("length_take")])),
        have("within_limit(\{lim},LENGTH(\{h})+LENGTH(\{part}))",
          seq([@tactics.match_mp_tac(thm("store_limit")),@tactics.exists_tac(tm("LENGTH(\{h})+LENGTH(\{xs})")),arw([]),@int.asm_arith_tac])),
        @tactics.mp_tac(at("store_step",[p,part,tail,seed,lim,win,h,"0"])),
        arw([arith("0 <= 1"),arith("32768 <= 32768"),arith("!(0 == 1)")]),
        @tactics.disch_then(t=>rw([thm("seed_walk"),thm("store_stream"),app,t,thm("resume_walk")])),
        @tactics.first_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([more,rest,z,seed,lim,win,hist,r].map(tm)),t))),
        @tactics.thenl(@tactics.ants_tac,@list.List([
          seq([arw([l("LENGTH_APPEND"),l("LENGTH_REVERSE"),thm("length_drop")]),
            have("32768+LENGTH(\{h})+(LENGTH(\{xs})-32768) == LENGTH(h)+LENGTH(xs)",@int.asm_arith_tac),
            arw([]),@int.asm_arith_tac]),
          rw([app,l("LENGTH_APPEND"),l("REVERSE_APPEND"),l("REVERSE_REVERSE"),thm("bulk_join"),a("ADD_CLAUSES"),a("ADD_ASSOC")]),
        ]))]),
    ])))
  let raw = "spec_store_blocks(\{xs})"
  let stream = "APPEND(\{p},APPEND(\{raw},\{z}))"
  let spare = "8*LENGTH(\{stream})-8*LENGTH(\{p})-store_extra(LENGTH(\{xs}))"
  let _ = lemma("store_inflate",store_lists+
    "∀ seed : \{bs}, ∀ lim : Option[Num], ∀ win : Num, within_limit(lim,LENGTH(xs)) → "+
    "inflate_raw_seeded(seed,lim,win,\{stream},8*LENGTH(p)) == Ok(xs,8*(LENGTH(p)+LENGTH(spec_store_blocks(xs))))",
    seq([gz_strip,@tactics.mp_tac(at("store_extra_range",["LENGTH(\{xs})"])),
      @tactics.disch_then(t=>@tactics.assume_tac(@bool.conjunct1(t))),
      @tactics.mp_tac(at("store_walk",["store_extra(LENGTH(\{xs}))",p,xs,z,seed,lim,win,"(NIL : \{bs})",spare])),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        arw([thm("store_extra_range"),l("LENGTH"),a("ADD_CLAUSES")]),
        seq([have("store_extra(LENGTH(\{xs}))+(\{spare}) == 8*LENGTH(\{stream})-8*LENGTH(p)",
          seq([rw([l("LENGTH_APPEND"),thm("store_blocks_length")]),@int.arith_tac])),
          arw([@equal.gsym(thm("spec_store_blocks")),l("REVERSE"),l("APPEND"),thm("inflate_raw_seeded"),
            thm("initial_state"),arith("∀ n : Num, 1+n == SUC(n)")])]),
      ]))]))
  let rawvars = "∀ xs : \{bs}, ∀ z : \{bs}, ∀ cap : Num, LENGTH(xs) <= cap → "
  let args = "APPEND(spec_deflate_raw_store(xs),z),cap) == Ok(xs,LENGTH(spec_deflate_raw_store(xs)))"
  let _ = lemma("deflate_store_raw_inverse","∀ seed : \{bs}, "+rawvars+"spec_flate_dict_into(seed,"+args,
    seq([gz_strip,@tactics.mp_tac(at("store_inflate",["(NIL : \{bs})",xs,z,seed,"SOME((cap : Num))","32768"])),
      arw([thm("within_limit"),l("LENGTH"),l("APPEND"),a("ADD_CLAUSES"),a("MULT_CLAUSES")]),
      @tactics.disch_then(t=>rw([thm("spec_deflate_raw_store"),thm("spec_flate_dict_into"),t,thm("finish_flate"),thm("store_div8")]))]),
    kind="theorem")
  let _ = lemma("deflate_store_flate_inverse",rawvars+"spec_flate_into("+args,
    seq([gz_strip,rw([@equal.gsym(thm("spec_flate_dict_empty"))]),@tactics.match_mp_tac(thm("deflate_store_raw_inverse")),arw([])]),
    kind="theorem")
}
