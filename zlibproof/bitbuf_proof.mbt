// All field boundaries satisfy p+b=8*i and local 9 contains exactly
// le_bits(input,p,b). A refill at b<k<=13 cannot exceed 20 bits.

///|
fn bitbuf_rules() -> Unit raise {
  let w = @words.thm
  let vars = "∀ input : \{bs}, ∀ p : Num, ∀ b : Num, "
  let _ = lemma(
    "zbits_fit",
    vars +
    "b <= 20 → le_bits(input,p,b) < 4294967296 && val((word(le_bits(input,p,b)) : Word[32])) == le_bits(input,p,b)",
    seq([
      strip(),
      have(
        "EXP(2,(b : Num)) <= EXP(2,20)",
        seq([arw([@arith.thm("LE_EXP")]), calc(), rw([])]),
      ),
      @tactics.mp_tac(
        at("le_bits_bound", ["(b : Num)", "(input : \{bs})", "(p : Num)"]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      calc(),
      strip(),
      @tactics.try_tac(@tactics.match_mp_tac(thm("zval"))),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "zword_sub",
    "∀ a : Num, ∀ k : Num, k <= a → word_sub((word(a) : Word[32]),word(k)) == word(a-k)",
    seq([strip(), arw([w("WORD_SUB")])]),
  )
  let shl = lemma(
    "zshl",
    "∀ k : Num, ∀ x : Num, k < 32 → word_jshl((word(x) : Word[32]),word(k)) == word(EXP(2,k)*x)",
    seq([
      strip(),
      have("(k : Num) < 4294967296", @int.asm_arith_tac),
      asimp([
        w("word_jshl"),
        w("DIMINDEX_32"),
        thm("zval"),
        @arith.thm("MOD_LT"),
        w("WORD_SHL_WORD"),
      ]),
    ]),
  )
  let _ = lemma(
    "zrefill",
    vars +
    "∀ i : Num, p+b == 8*i && b < 13 → word_add((word(le_bits(input,p,b)) : Word[32]),word_jshl(word_zx(EL(i,input)),word(b))) == word(le_bits(input,p,b+8))",
    seq([
      strip(),
      have("(b : Num) < 32", @int.asm_arith_tac),
      asimp([
        w("word_zx"),
        shl,
        @equal.gsym(w("WORD_ADD")),
        thm("zread_split"),
        thm("zread8"),
        thm("zbyte"),
      ]),
    ]),
  )
  let cut = "∀ k : Num, k <= b && b <= 20 → "
  let field = "le_bits(input,p,k)"
  let tail = "le_bits(input,p+k,b-k)"
  let split = lemma(
    "zbits_divmod",
    vars +
    cut +
    "DIV(le_bits(input,p,b),EXP(2,k)) == \{tail} && MOD(le_bits(input,p,b),EXP(2,k)) == \{field}",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.mp_tac(
        at("zread_split", [
          "(k : Num)",
          "(input : \{bs})",
          "(p : Num)",
          "(b : Num)-(k : Num)",
        ]),
      ),
      have("(k : Num)+((b : Num)-k) == b", @int.asm_arith_tac),
      arw([]),
      @tactics.disch_tac,
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.match_mp_tac(@arith.thm("DIV_UNIQ")),
            exs(["le_bits((input : \{bs}),(p : Num),(k : Num))"]),
          ]),
          seq([
            @tactics.match_mp_tac(@arith.thm("MOD_UNIQ")),
            exs(["le_bits((input : \{bs}),(p : Num)+(k : Num),(b : Num)-k)"]),
          ]),
        ]),
      ),
      arw([thm("le_bits_bound"), @arith.thm("MULT_SYM"), @arith.thm("ADD_SYM")]),
    ]),
  )
  let low = @bool.conjunct1(w("WORD_AND_MASK_WORD"))
  let buf = "(word(le_bits(input,p,b)) : Word[32])"
  let extra = "word_and(\{buf},word_sub(word_jshl(word(1),word(k)),word(1)))"
  let _ = lemma(
    "zconsume",
    vars +
    cut +
    "word_jushr(\{buf},word(k)) == word(\{tail}) && \{extra} == word(\{field}) && word_sub((word(b) : Word[32]),word(k)) == word(b-k)",
    seq([
      strip(),
      have(
        "(k : Num) < 32 && k < 4294967296 && 1 <= EXP(2,k)",
        seq([
          @tactics.mp_tac(
            at("le_bits_bound", ["(k : Num)", "(input : \{bs})", "(p : Num)"]),
          ),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.split_conjs(),
      @logic.by_lemma(split, [
        "(input : \{bs})",
        "(p : Num)",
        "(b : Num)",
        "(k : Num)",
      ]),
      asimp([
        w("word_jushr"),
        w("word_ushr"),
        w("DIMINDEX_32"),
        thm("zval"),
        thm("zbits_fit"),
        @arith.thm("MOD_LT"),
        shl,
        @arith.thm("MULT_CLAUSES"),
        thm("zword_sub"),
        low,
      ]),
    ]),
  )
  let _ = lemma(
    "zconsume_bit",
    vars +
    "1 <= b && b <= 20 → word_and(\{buf},word(1)) == word(stream_bit(input,p))",
    seq([
      strip(),
      @tactics.mp_tac(
        at("zconsume", ["(input : \{bs})", "(p : Num)", "(b : Num)", "1"]),
      ),
      arw([]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([
        arith("1 == SUC(0)"),
        thm("le_bits"),
        @arith.thm("MULT_CLAUSES"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      calc(),
      strip(),
      arw([]),
    ]),
  )
  let _ = lemma(
    "zconsume_tag",
    vars +
    "3 <= b && b <= 20 → word_and(word_jushr(\{buf},word(1)),word(3)) == word(le_bits(input,p+1,2))",
    seq([
      strip(),
      have("1 <= (b : Num) && 2 <= b-1 && b-1 <= 20", @int.asm_arith_tac),
      @logic.split_conjs(),
      @tactics.mp_tac(
        at("zconsume", ["(input : \{bs})", "(p : Num)+1", "(b : Num)-1", "2"]),
      ),
      arw([]),
      @tactics.conv_tac(@words.word_reduce_conv),
      strip(),
      asimp([thm("zconsume")]),
    ]),
  )
  let _ = lemma(
    "zalign",
    "∀ p : Num, ∀ b : Num, ∀ i : Num, p+b == 8*i && b < 8 → DIV(p+7,8) == i && word_sub((word(i) : Word[32]),word_jushr(word(b),word(3))) == word(i)",
    seq([
      strip(),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(@arith.thm("DIV_UNIQ")),
              exs(["7-(b : Num)"]),
              @int.asm_arith_tac,
            ]),
          ),
          seq([
            have("(b : Num) < 4294967296", @int.asm_arith_tac),
            rw([
              w("word_jushr"),
              w("word_ushr"),
              w("VAL_WORD"),
              w("DIMINDEX_32"),
            ]),
            calc(),
            asimp([
              @arith.thm("MOD_LT"),
              thm("zval"),
              @arith.thm("DIV_LT"),
              w("WORD_SUB_0"),
            ]),
          ]),
        ]),
      ),
    ]),
  )
}

///|
priv enum Field {
  BlockHeader
  LengthExtra
  DistanceExtra
}

///|
fn Field::width(self : Field) -> String {
  match self {
    BlockHeader => "3"
    LengthExtra => "EL(j,len_extra)"
    DistanceExtra => "EL(j,dist_extra)"
  }
}

///|
let prior = "8*LENGTH(input)-start <= fuel && 8*LENGTH(input)-start <= outer"

///|
let task_args = "input,LENGTH(buf),fuel,start,hist,last"

///|
fn Field::state(self : Field, rank : String) -> String {
  let k = self.width()
  let bound = "b < \{k}+8 && \{k} <= 13 && \{rank}"
  match self {
    BlockHeader =>
      registers(
        [],
        "\{remaining} <= fuel && \{remaining} == outer && \{head_scan} == \{res} && \{bound}",
        [(16, "0")],
      )
    LengthExtra =>
      registers(
        ["start", "j"],
        "\{prior} && start < p && j < 29 && zlength(\{task_args},p,j) == \{res} && \{bound}",
        [(16, "1"), (12, k), (14, "EL(j,len_base)")],
      )
    DistanceExtra =>
      registers(
        ["start", "j", "n"],
        "\{prior} && start < p && j < 30 && n <= 258 && zdistance(\{task_args},n,(j,p)) == \{res} && \{bound}",
        [(16, "1"), (12, k), (14, "EL(j,dist_base)"), (11, "n")],
      )
  }
}

///|
fn Field::entry(self : Field) -> String {
  match self {
    BlockHeader => header_start()
    _ => self.state("b < 8")
  }
}

///|
fn Field::ready(self : Field) -> String {
  self.state(self.width() + " <= b")
}

///|
fn Field::eof(self : Field) -> @tactics.Tactic raise {
  let k = self.width().replace_all(old="(j,", new="((j : Num),")
  let rules = match self {
    BlockHeader => header_rules()
    LengthExtra => [thm("zlength"), thm("length_command"), thm("in_bits")]
    DistanceExtra => [thm("zdistance"), thm("distance_command"), thm("in_bits")]
  }
  let head = match self {
    BlockHeader => "zscan"
    LengthExtra => "zlength"
    DistanceExtra => "zdistance"
  }
  seq([
    comparisons(),
    have("!((p : Num)+\{k} <= \{bit_end})", @int.asm_arith_tac),
    if self is DistanceExtra {
      have("!((p : Num) == 0) && !(30 <= (j : Num))", @int.asm_arith_tac)
    } else {
      @tactics.all_tac
    },
    @logic.split_conjs(),
    resolve_by(head, rules + commit_rules()),
    member_done(),
  ])
}

///|
fn Field::refill(self : Field, code : @kernel.Term) -> Fragment raise {
  let name = match self {
    BlockHeader => "header"
    LengthExtra => "length"
    DistanceExtra => "distance"
  }
  let k = self.width()
  let rank = k + "-b"
  let labels = (if self is BlockHeader { [tokens()] } else { [] }) +
    [end_block()] +
    outer_labels()
  let step = seq([
    comparisons(),
    have("(b : Num) < 13", @int.asm_arith_tac),
    witnesses({ "b": "(b : Num)+8", "i": "(i : Num)+1" }),
    asimp([thm("zrefill"), @equal.gsym(@words.thm("WORD_ADD"))]),
    @int.asm_arith_tac,
  ])
  let stop = seq([comparisons(), witnesses({}), arw([]), @int.asm_arith_tac])
  let body = cut(
    "z\{name}_refill_step",
    self.state("\{rank} == r"),
    @basics.dest_list(code).to_array(),
    self.ready(),
    [self.state("\{rank} < r")] + labels,
    [self.eof(), seq([comparisons(), @int.asm_arith_tac]), step, stop],
    inner=true,
  )
  let proof = ranked_by(
    k.replace_all(old="(j,", new="((j : Num),") + "-(b : Num)",
  )
  body.ranked("z\{name}_refill", "r", "13", self.entry(), proof, proof)
}
