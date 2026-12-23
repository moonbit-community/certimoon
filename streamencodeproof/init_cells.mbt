// The clear routine owns precisely the 256-byte object header and the
// 24 control bytes at the start of the block workspace.

///|
fn zero_bytes(n : Int32) -> String {
  "REPLICATE(\{n},(word(0) : Word[8]))"
}

///|
fn header_cells(ws : Array[String]) -> Array[String] {
  ws.mapi((k, x) => put_cell(4 * k, x)) +
  ["pts(val((p : Word[32]))+72,\{zero_bytes(184)})"]
}

///|
fn init_cell_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let _ = lemma(
    "se_zero_append",
    "∀ n : Num, ∀ k : Num, " +
    "REPLICATE(n+k,(word(0) : Word[8])) == APPEND(REPLICATE(n,word(0)),REPLICATE(k,word(0)))",
    seq([
      @nums.induct_tac,
      rw([l("REPLICATE"), l("APPEND"), a("ADD_CLAUSES")]),
      gen,
      arw([]),
    ]),
  )
  let zero = lemma(
    "se_zero_i32",
    zero_bytes(4) + " == serialise_i32(word(0))",
    seq([
      rw([
        thm("enc_serial"),
        arith("4 == SUC(SUC(SUC(SUC(0))))"),
        l("REPLICATE"),
      ]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let cells = header_cells(Array::make(18, "word(0)"))
  let view = cells[:18]
    .to_owned()
    .rev_fold(init=cells[18], (q, p) => "star(\{p},\{q})")
  let expand = []
  let addr = []
  for i in 0..<18 {
    expand.push(
      @equal.conv_rule(
        @calc_num.num_reduce_conv,
        at("se_zero_append", ["4", (252 - 4 * i).to_string()]),
      ),
    )
    addr.push(
      seq([
        @tactics.mp_tac(at("enc_dest", [word("p"), (4 * i).to_string()])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
        ),
      ]),
    )
  }
  let _ = lemma(
    "se_zero_header",
    "∀ p : Word[32], val(p)+256 <= 4294967296 → pts(val(p),\{zero_bytes(256)}) == " +
    view,
    seq(
      [strip] +
      addr +
      [
        arw(
          expand +
          [
            zero,
            thm("pts_split"),
            thm("serialise_i32_length"),
            @equal.gsym(a("ADD_ASSOC")),
            a("ADD_CLAUSES"),
          ],
        ),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw([]),
      ],
    ),
  )
  let raw = at("st_store_byte_offset", [
    "(v : List[Value])",
    "(lc : List[Value])",
    word("base"),
    "(bytes : " + bs + ")",
    "(fp : " + rty + ")",
    word("word(0)"),
  ])
  @logic.record(
    "se_store_at_base",
    @bool.gen_all(
      @simp.rewrite_rule(
        ths([
          @words.thm("WORD_ADD_0"),
          @words.thm("VAL_WORD_0"),
          a("ADD_CLAUSES"),
        ]),
      )(raw),
    ),
  )
}

///|
fn be_cell_contract() -> Contract {
  let params = ["p", "j", "x"]
  let mem = (xs : String) => {
    region(["pts(val(word_add(\{word("p")},\{word("j")})),\{xs})"])
  }
  let mut out = "(old : \{bs})"
  for i, n in [24, 16, 8, 0] {
    let b = if n == 0 { "x" } else { "word_jushr(x,word(\{n}))" }
    out = "list_update(\{out},\{i},word_zx(\{b}))"
  }
  exact_contract(
    4,
    params,
    ["old : " + bs],
    params,
    [],
    mem("old"),
    mem(out),
    req="val(word_add(p,j))+4 <= 4294967296 && LENGTH(old) == 4",
    name="be_cell",
  )
}
