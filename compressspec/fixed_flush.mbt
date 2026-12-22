///|
fn fixed_flush_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let x = "(x : Num)"
  let z = "(z : \{bs})"
  let p = "(p : \{bs})"
  let fs = "(fs : \{fields})"
  let width = "SND(pack_fields(\{fs}))"
  let bits = "FST(pack_fields(\{fs}))"
  let size = "DIV(\{width}+7,8)"
  let app = @equal.gsym(l("APPEND_ASSOC"))
  prim("flush_bytes","flush_bytes(0,(x : Num)) == (NIL : \{bs}) && "+
    "flush_bytes(SUC(n),x) == CONS(word(x),flush_bytes(n,DIV(x,256)))")
  def("write_packet","write_packet(fs) == flush_bytes(\{size},\{bits})")
  let _ = lemma("flush_bytes_length","∀ n : Num, ∀ x : Num, LENGTH(flush_bytes(n,x)) == n",
    seq([@nums.induct_tac,arw([thm("flush_bytes"),l("LENGTH")])]))
  let _ = lemma("flush_bytes_read","∀ n : Num, ∀ x : Num, ∀ p : \{bs}, ∀ z : \{bs}, "+
    "x < EXP(2,8*n) → le_bits(APPEND(p,APPEND(flush_bytes(n,x),z)),8*LENGTH(p),8*n) == x",
    @tactics.thenl(@nums.induct_tac,@list.List([
      seq([rw([thm("le_bits"),a("MULT_CLAUSES"),a("EXP")]),@int.arith_tac]),
      seq([rw([arith("∀ j : Num, 8*SUC(j) == 8+8*j"),a("EXP_ADD"),thm("flush_bytes")]),store_calc,gz_strip,
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([
          "DIV(\{x},256)","APPEND(\{p},[(word(\{x}) : Word[8])])",z,
        ].map(tm)),t))),
        @tactics.thenl(@tactics.ants_tac,@list.List([
          seq([store_simp([a("RDIV_LT_EQ"),arith("!(256 == 0)")]),@int.asm_arith_tac]),
          seq([rw([app,l("LENGTH_APPEND"),l("LENGTH"),l("APPEND")]),store_calc,
            @tactics.disch_then(t=>rw([thm("store_read_split"),thm("store_read8"),thm("zbyte"),l("EL_APPEND"),
              arith("∀ i : Num, !(i < i) && i-i == 0 && 8*i+8 == 8*(i+1)"),l("EL"),l("HD"),t,
              @words.thm("VAL_WORD"),@words.thm("DIMINDEX_8")])),
            store_calc,@tactics.mp_tac(@bool.ispecl(@list.List([tm(x),tm("256")]),a("DIVISION"))),@int.arith_tac]),
        ]))]),
    ])),kind="theorem")
  let ip = "APPEND(\{p},APPEND(write_packet(\{fs}),\{z}))"
  let _ = lemma("write_packet_inverse","∀ fs : \{fields}, ∀ p : \{bs}, ∀ z : \{bs}, packet_legal(fs) → "+
    "write_fields(fs,\{ip},8*LENGTH(p)) && LENGTH(write_packet(fs)) == \{size} && \{width} <= 8*LENGTH(write_packet(fs))",
    seq([gz_gen,@tactics.disch_tac,
      have("\{width} <= 8*\{size}",seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm("\{width}+7"),tm("8")]),a("DIVISION"))),@int.arith_tac])),
      have("\{bits} < EXP(2,8*\{size})",seq([
        fixed_fact("pack_fields_bound",[fs],arw([])),
        have("EXP(2,\{width}) <= EXP(2,8*\{size})",seq([rw([a("LE_EXP")]),@int.asm_arith_tac])),@int.asm_arith_tac])),
      fixed_fact("flush_bytes_read",[size,bits,p,z],arw([])),
      @tactics.mp_tac(at("pack_fields_inverse",[fs,ip,"8*LENGTH(\{p})","8*\{size}-\{width}"])),
      have("\{width}+(8*\{size}-\{width}) == 8*\{size}",@int.asm_arith_tac),
      have("in_bits(\{ip},8*LENGTH(\{p}),\{width})",seq([rw([thm("write_packet"),thm("flush_bytes_length"),
        thm("in_bits"),l("LENGTH_APPEND")]),@int.asm_arith_tac])),
      arw([]),arw([thm("write_packet"),thm("flush_bytes_length")])]),kind="theorem")
}

///|
fn fixed_wire_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let ts = "(ts : List[FixedToken])"
  let seed = "(seed : \{bs})"
  let p = "(p : \{bs})"
  let z = "(z : \{bs})"
  let empty = "(NIL : \{bs})"
  let packet = "fixed_block_fields(true,\{ts})"
  let w = "write_packet(\{packet})"
  let out = "REVERSE(token_replay(\{ts},\{empty}))"
  let start = "8*LENGTH(\{p})"
  let end_ = "\{start}+3+SND(pack_fields(token_stream(\{ts})))+7"
  let width = "SND(encode_fixed_block(true,\{ts}))"
  let ip = "APPEND(\{p},APPEND(\{w},\{z}))"
  def("spec_fixed_block","spec_fixed_block(ts) == write_packet(fixed_block_fields(true,ts))")
  let _ = lemma("fixed_block_wire","∀ seed : \{bs}, ∀ ts : List[FixedToken], tokens_ok(ts,seed,NIL) → "+
    "fast_wire(seed,\{out},spec_fixed_block(ts))",
    seq([rw([thm("fast_wire"),thm("spec_fixed_block")]),gz_strip,
      fixed_fact("fixed_block_legal",[ts,seed,empty,"true"],arw([])),
      fixed_fact("write_packet_inverse",[packet,p,z],arw([])),
      @tactics.exists_tac(tm("SUC(LENGTH(\{ts}))")),@tactics.exists_tac(tm(end_)),
      @tactics.thenl(@tactics.conj_tac,@list.List([
        seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("encode_fixed_block")]))),@int.asm_arith_tac]),
        @tactics.thenl(@tactics.conj_tac,@list.List([
          seq([have("(\{end_})+7 == 8*LENGTH(\{p})+(\{width}+7)",seq([rw([thm("fixed_block_width")]),@int.arith_tac])),
            arw([thm("encode_fixed_block")]),store_simp([a("DIV_MULT_ADD"),arith("!(8 == 0)")])]),
          seq([@tactics.mp_tac(at("fixed_block_inverse",[ip,start,seed,empty,"true",out,"0",end_,ts])),
            @tactics.thenl(@tactics.ants_tac,@list.List([
              arw([thm("fast_continue"),l("REVERSE_REVERSE"),l("LENGTH_REVERSE"),a("LE_REFL"),thm("field_end_width")]),
              rw([a("ADD_CLAUSES"),thm("initial_state")]),
            ]))]),
        ])),
      ]))]),kind="theorem",
    doc="A concrete byte stream computed solely from tokens satisfies the field relation under any byte prefix and suffix.")
  let _ = lemma("spec_fixed_block_inverse","∀ seed : \{bs}, ∀ ts : List[FixedToken], ∀ z : \{bs}, ∀ cap : Num, "+
    "tokens_ok(ts,seed,NIL) && LENGTH(\{out}) <= cap → "+
    "spec_flate_dict_into(seed,APPEND(spec_fixed_block(ts),z),cap) == Ok(\{out},LENGTH(spec_fixed_block(ts)))",
    seq([gz_strip,@tactics.match_mp_tac(thm("deflate_fast_raw_inverse")),store_simp([thm("fixed_block_wire")])]),kind="theorem")
}
