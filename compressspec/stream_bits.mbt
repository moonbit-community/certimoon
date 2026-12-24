// Prefix facts used at input starvation. The bytes already accepted can
// end in the middle of either sort of code. Appending bytes never changes
// any decision made before the old cursor.

///|
fn decode_prefixes() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let p = "(p : Num)"
  let n = "(n : Num)"
  let lens = "(lens : \{ns})"
  let k = "(k : Num)"
  let vars = "∀ c : \{bs}, ∀ z : \{bs}, ∀ p : Num, "
  let room = "p+n <= 8*LENGTH(c)"
  let _ = lemma(
    "dec_prefix_bit",
    vars + "p < 8*LENGTH(c) → stream_bit(APPEND(c,z),p) == stream_bit(c,p)",
    seq([
      gz_strip,
      have(
        "DIV(\{p},8) < LENGTH(\{c})",
        seq([
          @tactics.mp_tac(
            @bool.ispecl(@list.List([tm(p), tm("8")]), a("DIVISION")),
          ),
          @int.asm_arith_tac,
        ]),
      ),
      arw([thm("stream_bit"), l("EL_APPEND")]),
    ]),
  )
  let _ = lemma(
    "dec_prefix_bits",
    "∀ n : Num, " +
    vars +
    room +
    " → " +
    "le_bits(APPEND(c,z),p,n) == le_bits(c,p,n) && fixed_prefix(n,APPEND(c,z),p) == fixed_prefix(n,c,p)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("le_bits"), thm("fixed_prefix")]),
        seq([
          gz_strip,
          have(
            "\{p}+\{n} <= 8*LENGTH(\{c}) && p+n < 8*LENGTH(c)",
            @int.asm_arith_tac,
          ),
          @logic.split_conjs(),
          store_simp([
            thm("fixed_read_suc"),
            thm("fixed_prefix"),
            thm("dec_prefix_bit"),
          ]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "dec_field_resume",
    vars +
    "∀ n : Num, ∀ k : Num, " +
    room +
    " → " +
    "le_bits(APPEND(c,z),p,n+k) == le_bits(c,p,n)+EXP(2,n)*le_bits(APPEND(c,z),p+n,k)",
    seq([
      gz_strip,
      store_simp([thm("store_read_split"), thm("dec_prefix_bits")]),
    ]),
    kind="theorem",
  )
  let hit = "first(lens,n+1) <= fixed_prefix(SUC(n),c,p) && fixed_prefix(SUC(n),c,p) < first(lens,n+1)+count(lens,n+1)"
  prim(
    "dec_misses",
    "dec_misses(0,\{c},\{p},\{lens}) == true && " +
    "dec_misses(SUC(n),c,p,lens) == (dec_misses(n,c,p,lens) && !(\{hit}))",
  )
  let hvars = "∀ n : Num, " + vars + "∀ lens : \{ns}, ∀ k : Num, "
  let _ = lemma(
    "dec_huffman_resume",
    hvars +
    room +
    " && dec_misses(n,c,p,lens) → " +
    "decode_symbol(APPEND(c,z),p,lens,n+k) == huff_search(k,APPEND(c,z),p+n,lens,n+1,fixed_prefix(n,c,p))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([a("ADD_CLAUSES"), thm("fixed_prefix"), thm("decode_symbol")]),
        seq([
          gz_gen,
          @tactics.disch_tac,
          @tactics.first_assum(u => {
            @tactics.mp_tac(
              @bool.ispecl(@list.List([c, z, p, lens, "SUC(\{k})"].map(tm)), u),
            )
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([
                @tactics.pop_assum(u => @tactics.mp_tac(u)),
                rw([thm("dec_misses")]),
                gz_strip,
                arw([]),
                @int.asm_arith_tac,
              ]),
              seq([
                @tactics.disch_tac,
                have(
                  "in_bits(APPEND(\{c},\{z}),\{p}+\{n},1) && p+n < 8*LENGTH(c)",
                  seq([
                    rw([thm("in_bits"), l("LENGTH_APPEND")]),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.split_conjs(),
                fixed_fact("dec_prefix_bit", [c, z, "\{p}+\{n}"], arw([])),
                @tactics.undisch_tac(
                  tm("dec_misses(SUC(\{n}),\{c},\{p},\{lens})"),
                ),
                rw([thm("dec_misses"), thm("fixed_prefix")]),
                gz_strip,
                arw([
                  arith("∀ n : Num, ∀ k : Num, SUC(n)+k == n+SUC(k)"),
                  thm("huff_search"),
                  thm("fixed_prefix"),
                ]),
                arw([
                  arith("∀ n : Num, SUC(n)+1 == n+1+1"),
                  arith("∀ p : Num, ∀ n : Num, p+SUC(n) == p+n+1"),
                ]),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
    doc="The saved code and depth suffice for every suffix, including when fewer than eight bits remain in the search.",
  )
}
