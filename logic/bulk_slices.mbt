// Expose a destination slice and keep the bytes on both sides framed.
// For a copy within one allocation, split the source out of the prefix.
// This is precisely the case in which a committed history supplies data.

///|
fn bulk_slice(xs : String, i : String, n : String) -> String {
  "take(\{n},drop(\{i},\{xs}))"
}

///|
fn bulk_splice(xs : String, i : String, n : String, ys : String) -> String {
  "APPEND(take(\{i},\{xs}),APPEND(\{ys},drop(\{n},drop(\{i},\{xs}))))"
}

///|
fn bulk_sides(a : String, xs : String, i : String, n : String) -> String {
  "star(pts(\{a},take(\{i},\{xs})),pts(\{a}+\{i}+\{n},drop(\{n},drop(\{i},\{xs}))))"
}

///|
fn prove_bulk_slices() -> Unit raise {
  let l = @lists.thm
  let w = bulk_bytes
  let join = lemma(
    "bulk_join",
    "∀ xs : \{w}, ∀ i : Num, APPEND(take(i,xs),drop(i,xs)) == xs",
    seq([
      @lists.list_induct_tac,
      @nums.induct_tac,
      term_asm([@wasm.thm("take"),@wasm.thm("drop"),l("APPEND")]),
    ]),
  )
  let a = "(a : Num)"
  let i = "(i : Num)"
  let n = "(n : Num)"
  let xs = "(xs : \{w})"
  let ys = "(ys : \{w})"
  let sides = bulk_sides(a,xs,i,n)
  let mid = bulk_slice(xs,i,n)
  let vars = "∀ a : Num, ∀ xs : \{w}, ∀ i : Num, ∀ n : Num, "
  let splice = lemma(
    "bulk_splice",
    vars + "∀ ys : \{w}, i <= LENGTH(xs) && LENGTH(ys) == n → pts(a,\{bulk_splice(xs,i,n,ys)}) == star(pts(a+i,ys),\{sides})",
    seq([
      bulk_strip(),
      @simp.asm_simp_tac(ths([thm("pts_split"),thm("length_take")])),
      @tactics.match_accept_tac(thm("star_left_comm")),
    ]),
  )
  let _ = lemma(
    "bulk_slice_length",
    "∀ xs : \{w}, ∀ i : Num, ∀ n : Num, i+n <= LENGTH(xs) → LENGTH(\{mid}) == n",
    seq([
      bulk_strip(),
      @tactics.match_mp_tac(thm("length_take")),
      term_rw([thm("length_drop")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "bulk_focus",
    vars + "i+n <= LENGTH(xs) → pts(a,xs) == star(pts(a+i,\{mid}),\{sides})",
    seq([
      bulk_strip(),
      @tactics.mp_tac(term_at(splice,[a,xs,i,n,mid])),
      have("\{i} <= LENGTH(\{xs})",@int.asm_arith_tac),
      @simp.asm_simp_tac(ths([thm("bulk_slice_length"),join])),
    ]),
  )
  for kind in ["fill","copy","within"] {
    bulk_access(kind)
  }
}

///|
fn bulk_access(kind : String) -> Unit raise {
  let copy = kind != "fill"
  let separate = kind == "copy"
  let op = bulk_op(copy)
  let w = bulk_bytes
  let p = "(P : Word[32])"
  let s = if separate { "(Src : Word[32])" } else { p }
  let j = "(J : Word[32])"
  let i = "(Ix : Word[32])"
  let k = "(K : Word[32])"
  let n = "val(\{k})"
  let xs = "(xs : \{w})"
  let ys = if separate { "(ys : \{w})" } else { "take(val(\{j}),\{xs})" }
  let d = "word_add(\{p},\{j})"
  let x = if copy { "word_add(\{s},\{i})" } else { "(x : Word[32])" }
  let old = bulk_slice(xs,"val(\{j})",n)
  let data = if copy { bulk_slice(ys,"val(\{i})",n) } else { "REPLICATE(\{n},(word_zx(\{x}) : Word[8]))" }
  let after = bulk_splice(xs,"val(\{j})",n,data)
  let sides = bulk_sides("val(\{p})",xs,"val(\{j})",n)
  let suffix = "pts(val(\{p})+val(\{j})+\{n},drop(\{n},drop(val(\{j}),\{xs})))"
  let dst_frame = if kind == "within" { suffix } else { sides }
  let frame = "star(\{dst_frame},(fp : \{rty})(gs,ms))"
  let rest = if copy {
    "star(\{bulk_sides("val(\{s})",ys,"val(\{i})",n)},\{frame})"
  } else {
    frame
  }
  let region = (z : String) => {
    let out = "star(pts(val(\{p}),\{z}),(fp : \{rty})(gs,ms))"
    bulk_region + (if separate { "star(pts(val(\{s}),\{ys}),\{out})" } else { out })
  }
  let args = [d,x,k,"(v : List[Value])","(l : List[Value])",old] +
    (if copy { [data] } else { [] }) + [bulk_region + rest]
  let rule = @equal.beta_rule(term_at(thm("st_" + op.to_lower() + "_nonempty"),args))
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ P : Word[32], ∀ xs : \{w}, ∀ fp : \{rty}, ∀ J : Word[32], " +
    (if separate { "∀ Src : Word[32], ∀ ys : \{w}, " } else { "" }) +
    (if copy { "∀ Ix : Word[32], " } else { "∀ x : Word[32], " }) + "∀ K : Word[32], "
  let req = "0 < val(K) && val(P)+LENGTH(xs) <= 4294967296 && val(J)+val(K) <= LENGTH(xs)" +
    (if separate { " && val(Src)+LENGTH(ys) <= 4294967296 && val(Ix)+val(K) <= LENGTH(ys)" } else if copy {
      " && val(Ix)+val(K) <= val(J)"
    } else { "" })
  let stack = bulk_stack([d,x,k])
  let focus = (base : String, bytes : String, off : String) => {
    seq([
      @tactics.mp_tac(term_at(thm("bulk_focus"),["val(\{base})",bytes,"val(\{off})",n])),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        term_asm([]),
        @tactics.disch_then(t => term_rw([t])),
      ])),
    ])
  }
  let side = seq([
    @simp.asm_simp_tac(ths([
      thm("val_add_nowrap"), thm("bulk_slice_length"), @lists.thm("LENGTH_REPLICATE"),
    ])),
    @int.asm_arith_tac,
  ])
  let _ = lemma(
    "st_" + op.to_lower() + (if kind == "within" { "_within" } else { "_slice" }),
    vars + req + " → sl_triple(st(\{stack},l,\{region(xs)}),[\{op}],st(v,l,\{region(after)}))",
    seq([
      bulk_strip(),
      have("val(\{j}) <= LENGTH(\{xs})",@int.asm_arith_tac),
      have("val(\{p})+val(\{j}) < 4294967296",@int.asm_arith_tac),
      if copy {
        seq([
          have("val(\{s})+val(\{i}) < 4294967296",@int.asm_arith_tac),
          have("val(\{i})+\{n} <= LENGTH(\{ys})",@simp.asm_simp_tac(ths([thm("length_take")]))),
        ])
      } else { @tactics.all_tac },
      @tactics.mp_tac(term_at(thm("bulk_splice"),["val(\{p})",xs,"val(\{j})",n,data])),
      @tactics.thenl(@tactics.ants_tac,@list.List([side,@tactics.disch_then(t => term_rw([t]))])),
      focus(p,xs,j),
      if copy { focus(s,ys,i) } else { @tactics.all_tac },
      @tactics.mp_tac(rule),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        side,
        @simp.asm_simp_tac(ths([thm("val_add_nowrap")] + bulk_stars())),
      ])),
    ]),
  )
}
