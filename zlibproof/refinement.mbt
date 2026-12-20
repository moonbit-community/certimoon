// The observation at the ABI is a signed status. On success the two
// observable lengths identify the output bytes and the first unused input.

///|
fn checksum_range() -> Unit raise {
  let bounded = lemma(
    "zadler_range",
    "∀ xs : \{bs}, ∀ a : Num, ∀ b : Num, a < 65521 && b < 65521 → FST(adler_chunk(xs,a,b)) < 65521 && SND(adler_chunk(xs,a,b)) < 65521",
    seq([
      @lists.list_induct_tac,
      rw([thm("adler_chunk"), @pair.thm("FST"), @pair.thm("SND")]),
      strip(),
      asimp([@arith.thm("MOD_LT_EQ"), arith("!(65521 == 0)")]),
    ]),
  )
  let _ = lemma(
    "ztag_equal",
    input_vars +
    "∀ out : \{bs}, ((word(adler_trailer(input,i)) : Word[32]) == word(adler32(out))) == (adler_trailer(input,i) == adler32(out))",
    seq(
      [
        gen(),
        @tactics.mp_tac(specialize(bounded, ["(out : \{bs})", "1", "0"])),
        calc(),
        rw([
          thm("adler32"),
          thm("adler_trailer"),
          @equal.gsym(@words.thm("VAL_EQ")),
        ]),
      ] +
      [0, 1, 2, 3].map(k => {
        @tactics.mp_tac(
          at("zbyte_bound", [
            "(input : \{bs})",
            if k == 0 {
              "(i : Num)"
            } else {
              "(i : Num)+\{k}"
            },
          ]),
        )
      }) +
      [strip(), val_words_tac(), arw([])],
    ),
  )
}

///|
let observation : String = "if val((nw : Word[32])) < 16 { \{result} == word(4294967292) } else if zkind(\{res}) == 5 { \{result} == word(4294967295) } else { zreported(spec_decode_into(input,LENGTH(buf)),\{result},\{produced},\{written[1]}) }"

///|
fn prove_refinement() -> Unit raise {
  checksum_range()
  prim(
    "zreported",
    (
      $|zreported(Ok(out,k),(status : Word[32]),(bytes : \{bs}),(consumed : Word[32])) == (status == word(LENGTH(out)) && bytes == out && consumed == word(k)) &&
      #|zreported(Invalid,status,bytes,consumed) == (status == word(4294967295)) &&
      #|zreported(OutputFull,status,bytes,consumed) == (status == word(4294967294)) &&
      #|zreported(UnsupportedDictionary,status,bytes,consumed) == (status == word(4294967293)) &&
      #|zreported(Exhausted,status,bytes,consumed) == false
    ),
    on="decodeResult",
  )
  let reported = lemma(
    "zreported_member",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ nw : Word[32], ∀ m0 : Word[32], ∀ res : StoredResult, zfits(input,buf,nw,res) && !(val(nw) < 16) → zreported(stored_observe(input,res),zreturn(input,res),zout(res),zcount(res,m0))",
    seq([
      rw([thm("zfits")]),
      strip(),
      rw(
        [
          "stored_observe", "zreturn", "zcheck", "zcount", "check_trailer", "ztag_equal",
          "zmember_ret",
        ].map(thm),
      ),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([thm("zreported")])])),
      arw([thm("zreported")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "zoutput_size",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ nw : Word[32], ∀ res : StoredResult, zfits(input,buf,nw,res) → LENGTH(zdata(buf,zout(res))) == LENGTH(buf)",
    seq([
      rw([thm("zfits")]),
      strip(),
      asimp([thm("zdata"), @lists.thm("LENGTH_APPEND"), thm("zrest_length")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "zlib_refinement",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ nw : Word[32], ∀ m0 : Word[32], zfits(input,buf,nw,\{res}) → (\{observation})",
    seq([
      strip(),
      @class.cond_cases_tac,
      @tactics.first(
        @list.List([
          solve(
            seq([
              arw(["stored_member", "zreturn", "zmember_ret", "zkind"].map(thm)),
              calc(),
              rw([]),
            ]),
          ),
          seq([
            @class.cond_cases_tac,
            @tactics.first(
              @list.List([
                solve(
                  seq([
                    arw([thm("zreturn"), thm("zmember_ret")]),
                    calc(),
                    rw([]),
                  ]),
                ),
                seq([
                  have("16 <= val((nw : Word[32]))", @int.asm_arith_tac),
                  @tactics.mp_tac(
                    at("stored_refines_spec", [
                      "(input : \{bs})",
                      "LENGTH((buf : \{bs}))",
                      "val((nw : Word[32]))",
                    ]),
                  ),
                  arw([]),
                  @tactics.disch_then(t => rw([@equal.gsym(t)])),
                  @tactics.match_mp_tac(
                    specialize(reported, [
                      "(input : \{bs})",
                      "(buf : \{bs})",
                      "(nw : Word[32])",
                      "(m0 : Word[32])",
                      res,
                    ]),
                  ),
                  arw([]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}
