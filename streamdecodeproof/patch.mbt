// Replacing a byte range preserves every disjoint load. The end address
// may be exactly the upper boundary of linear memory.

///|
fn sd_patch_rules() -> Unit raise {
  let l = @lists.thm
  let xs = "(xs : \{bs})"
  let ys = "(ys : \{bs})"
  let i = "(i : Num)"
  let j = "(j : Num)"
  let k = "(k : Num)"
  let n = "(n : Num)"
  let x = word("x")
  let all = "∀ xs : \{bs}, ∀ i : Num, "
  let vars = all + "∀ n : Num, ∀ ys : \{bs}, "
  let patch = "APPEND(take(\{i},\{xs}),APPEND(\{ys},drop(\{n},drop(\{i},\{xs}))))"
  let rel = "i+n <= LENGTH(xs) && LENGTH(ys) == n"
  let _ = lemma(
    "sd_patch_length",
    vars + "\{rel} → LENGTH(\{patch}) == LENGTH(xs)",
    seq([
      strip,
      @logic.have("\{i} <= LENGTH(\{xs})", @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths([l("LENGTH_APPEND"), thm("length_drop"), thm("length_take")]),
      ),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_patch_other",
    vars +
    "∀ j : Num, \{rel} && j < LENGTH(xs) && (j < i || i+n <= j) → EL(j,\{patch}) == EL(j,xs)",
    seq([
      strip,
      @logic.have("\{i} <= LENGTH(\{xs})", @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths([l("EL_APPEND"), thm("length_take"), thm("el_take")]),
      ),
      @logic.have(
        "!(\{j} < \{i}) && !(j-i < \{n}) && n+(j-i-n) < LENGTH(drop(i,\{xs})) && i+(n+(j-i-n)) == j",
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("el_drop")])),
    ]),
  )
  let _ = lemma(
    "sd_slice_byte",
    all +
    "∀ n : Num, ∀ j : Num, i+n <= LENGTH(xs) && j < n → EL(j,take(n,drop(i,xs))) == EL(i+j,xs)",
    seq([
      strip,
      @logic.have(
        "\{n} <= LENGTH(drop(\{i},\{xs})) && i+\{j} < LENGTH(xs)",
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("el_drop"), thm("el_take")])),
    ]),
  )
  let _ = lemma(
    "sd_patch_slice",
    vars +
    "∀ j : Num, ∀ k : Num, \{rel} && j+k <= LENGTH(xs) && (j+k <= i || i+n <= j) → " +
    "take(k,drop(j,\{patch})) == take(k,drop(j,xs))",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      sd_fact("sd_patch_length", [xs, i, n, ys], arw([])),
      @logic.have("\{j}+\{k} <= LENGTH(\{patch})", arw([])),
      @simp.pure_once_rewrite_tac(ths([l("LIST_EQ")])),
      @simp.asm_simp_tac(ths([thm("bulk_slice_length")])),
      strip,
      @simp.asm_simp_tac(ths([thm("sd_slice_byte")])),
      @tactics.match_mp_tac(thm("sd_patch_other")),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let half = "APPEND(take(\{i},\{xs}),APPEND(le_bytes(2,val(\{x})),drop(2,drop(\{i},\{xs}))))"
  def("sd_write16", "sd_write16(\{xs},\{i},\{x}) == \{half}")
  let _ = lemma(
    "sd_write16_view",
    all +
    "∀ x : Word[32], i+2 <= LENGTH(xs) && val(x) < 65536 → LENGTH(sd_write16(xs,i,x)) == LENGTH(xs) && le_bits(sd_write16(xs,i,x),8*i,16) == val(x)",
    seq([
      strip,
      @logic.have("\{i} <= LENGTH(\{xs})", @int.asm_arith_tac),
      @tactics.mp_tac(
        at("flush_bytes_read", [
          "2",
          "val(\{x})",
          "take(\{i},\{xs})",
          "drop(2,drop(\{i},\{xs}))",
        ]),
      ),
      @simp.asm_simp_tac(ths([thm("length_take")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_simp_tac(
        ths([thm("sd_write16"), thm("sd_patch_length"), thm("sd_half_length")]),
      ),
      rw([thm("sd_flush_bytes")]),
      @int.asm_arith_tac,
    ]),
  )
  for b in [2, 4] {
    let write = if b == 2 { "sd_write16" } else { "sd_write" }
    let data = if b == 2 {
      "le_bytes(2,val(\{x}))"
    } else {
      "serialise_i32(\{x})"
    }
    for size in [2, 4] {
      let read = (v : String) => {
        if size == 2 {
          "le_bits(\{v},8*j,16)"
        } else {
          "sd_at(\{v},j)"
        }
      }
      let view = if size == 2 {
        @equal.gsym(thm("sd_half_bits"))
      } else {
        thm("sd_at_slice")
      }
      let after = "\{write}(\{xs},\{i},\{x})"
      let _ = lemma(
        "\{write}_other\{8*size}",
        all +
        "∀ x : Word[32], ∀ j : Num, i+\{b} <= LENGTH(xs) && j+\{size} <= LENGTH(xs) && (j+\{size} <= i || i+\{b} <= j) → " +
        "\{read(after)} == \{read("xs")}",
        seq([
          gen,
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          sd_fact(
            "sd_patch_length",
            [xs, i, b.to_string(), data],
            arw([thm("sd_half_length"), thm("serialise_i32_length")]),
          ),
          sd_fact(
            "sd_patch_slice",
            [xs, i, b.to_string(), data, j, size.to_string()],
            arw([thm("sd_half_length"), thm("serialise_i32_length")]),
          ),
          @simp.asm_simp_tac(ths([thm(write), view])),
        ]),
      )
    }
  }
}
