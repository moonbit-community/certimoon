// The frame includes all the other live regions and the outside heap.
// Read and put work on a single little-endian cell. Width borrows a
// whole byte array. Copy and fill work on the already split ranges.

///|
fn memory_rules() -> Unit raise {
  let word_vars = (vs : Array[String]) => {
    vs.map(x => "∀ \{x} : Word[32], ").join("")
  }
  let ptr = "val(word_add((p : Word[32]),(j : Word[32])))"
  let cell = (v : String) => {
    region(["pts(\{ptr},serialise_i32((\{v} : Word[32])))"])
  }
  let fp = "∀ fp : \{rty}, "
  for
    (name, params, ret, before, after) in [
      (
        "length",
        ["p"],
        ["old"],
        region([sd_len.replace_all(old="len", new="old")]),
        region([sd_len.replace_all(old="len", new="old")]),
      ),
      ("read", ["p", "j"], ["old"], cell("old"), cell("old")),
      ("put", ["p", "j", "x"], [], cell("old"), cell("x")),
    ] {
    let lc = values(params)
    let goal = word_vars(params + ["old"]) +
      fp +
      "sl_triple(st(NIL,\{lc},\{before}),\{code(name)},st(\{values(ret)},\{lc},\{after}))"
    ignore(
      @logic.sym_prove("sd_" + name + "_body", goal, [], [], kind="theorem"),
    )
  }
  let src = "val(word_add((s : Word[32]),(i : Word[32])))"
  let copy = (data : String) => {
    region(["pts(\{ptr},\{data})", "pts(\{src},(xs : \{bs}))"])
  }
  let params = ["p", "j", "s", "i", "k"]
  let lc = values(params)
  let goal = word_vars(params) +
    fp +
    "∀ old : \{bs}, ∀ xs : \{bs}, " +
    "0 < val(k) && LENGTH(old) == val(k) && LENGTH(xs) == val(k) && " +
    "\{ptr}+val(k) <= 4294967296 && \{src}+val(k) <= 4294967296 → " +
    "sl_triple(st(NIL,\{lc},\{copy("old")}),sd_copy_code,st(NIL,\{lc},\{copy("xs")}))"
  ignore(@logic.sym_prove("sd_copy_body", goal, [], [], kind="theorem"))
  let fill = (data : String) => region(["pts(\{ptr},\{data})"])
  let params = ["p", "j", "x", "k"]
  let lc = values(params)
  let result = fill("REPLICATE(val(k),(word_zx(x) : Word[8]))")
  let goal = word_vars(params) +
    fp +
    "∀ old : \{bs}, " +
    "0 < val(k) && LENGTH(old) == val(k) && \{ptr}+val(k) <= 4294967296 → " +
    "sl_triple(st(NIL,\{lc},\{fill("old")}),sd_fill_code,st(NIL,\{lc},\{result}))"
  ignore(@logic.sym_prove("sd_fill_body", goal, [], [], kind="theorem"))
  let params = ["p", "j"]
  let lc = values(params)
  let mem = region(["pts(val((p : Word[32])),(xs : \{bs}))"])
  let result = values(["word_zx(EL(val(j),xs))"])
  let goal = word_vars(params) +
    fp +
    "∀ xs : \{bs}, val(p)+LENGTH(xs) <= 4294967296 && val(j) < LENGTH(xs) → " +
    "sl_triple(st(NIL,\{lc},\{mem}),sd_width_code,st(\{result},\{lc},\{mem}))"
  ignore(@logic.sym_prove("sd_width_body", goal, [], [], kind="theorem"))
}
