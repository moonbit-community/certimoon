// Unaligned i32 operations on a byte region. The word is reconstructed
// from the four addressed bytes in little-endian order, even for dirty
// destination memory. No assumption about native alignment is needed.

///|
fn wide_memory() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let w = @words.thm
  let all = "∀ a : Word[8], ∀ b : Word[8], ∀ c : Word[8], ∀ d : Word[8], "
  let four = arith("4 == SUC(SUC(SUC(SUC(0))))")
  let lane = lemma(
    "zlane",
    "∀ b : Word[8], ∀ n : Num, (word(val(b)+256*n) : Word[8]) == b && DIV(val(b)+256*n,256) == n",
    seq([
      gen(),
      @tactics.assume_tac(at("val_byte_bound", ["(b : Word[8])"])),
      rw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD"), w("DIMINDEX_8")]),
      calc(),
      rw([arith("∀ x : Num, ∀ n : Num, x+256*n == 256*n+x")]),
      asimp([
        a("MOD_MULT_ADD"),
        a("DIV_MULT_ADD"),
        arith("!(256 == 0)"),
        a("MOD_LT"),
        a("DIV_LT"),
        a("ADD_CLAUSES"),
      ]),
    ]),
  )
  let _ = lemma(
    "zfour_roundtrip",
    all + "serialise_i32(deserialise_i32([a,b,c,d])) == [a,b,c,d]",
    rw([
      @wasm.thm("serialise_i32"),
      thm("val_pack_le4"),
      four,
      @wasm.thm("le_bytes"),
      lane,
      w("WORD_VAL"),
    ]),
  )
  let _ = lemma(
    "zbroadcast",
    "∀ b : Word[8], word_mul((word_zx(b) : Word[32]),word(16843009)) == deserialise_i32([b,b,b,b])",
    seq([
      gen(),
      rw([
        w("word_zx"),
        @equal.gsym(w("WORD_MUL")),
        @wasm.thm("deserialise_i32"),
        @wasm.thm("num_of_bytes"),
      ]),
      @tactics.ap_term_tac,
      @int.arith_tac,
    ]),
  )
  def(
    "zquad",
    "zquad((xs : \{bs}),j) == [EL(j,xs),EL(j+1,xs),EL(j+2,xs),EL(j+3,xs)]",
  )
  def(
    "zput4",
    "zput4((xs : \{bs}),j,(x : Word[32])) == APPEND(take(j,xs),APPEND(serialise_i32(x),drop(j+4,xs)))",
  )
  let _ = lemma(
    "zslice",
    "∀ ys : \{bs}, ∀ zs : \{bs}, ∀ n : Num, take(LENGTH(ys),APPEND(ys,zs)) == ys && drop(LENGTH(ys)+n,APPEND(ys,zs)) == drop(n,zs)",
    seq([
      @lists.list_induct_tac,
      arw([
        l("LENGTH"),
        l("APPEND"),
        @wasm.thm("take"),
        @wasm.thm("drop"),
        a("ADD_CLAUSES"),
      ]),
    ]),
  )
  let xs = "(xs : \{bs})"
  let j = "(j : Num)"
  let cons = (x : String, tail : String) => {
    "CONS((\{x} : Word[8]),(\{tail} : \{bs}))"
  }
  let expand = (x : String, tail : String, rest : String) => {
    seq([
      have(
        "∃ \{x} : Word[8], ∃ \{rest} : \{bs}, (\{tail} : \{bs}) == \{cons(x,rest)}",
        seq([
          @tactics.match_mp_tac(thm("nonempty_cons")),
          rw([@equal.gsym(l("LENGTH_EQ_NIL"))]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      @logic.subst_only(tail),
      both([l("LENGTH")]),
    ])
  }
  let _ = lemma(
    "zquad_split",
    "∀ xs : \{bs}, ∀ j : Num, j+4 <= LENGTH(xs) → (∃ ys : \{bs}, ∃ zs : \{bs}, LENGTH(ys) == j && xs == APPEND(ys,APPEND(zquad(xs,j),zs)))",
    seq([
      strip(),
      have(
        "∃ ys : \{bs}, ∃ ts : \{bs}, LENGTH(ys) == \{j} && \{xs} == APPEND(ys,CONS(EL(j,xs),ts))",
        seq([@tactics.match_mp_tac(thm("split_at")), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      have(
        "3 <= LENGTH((ts : \{bs}))",
        seq([
          @tactics.undisch_then(
            tm("\{xs} == APPEND((ys : \{bs}),CONS(EL(\{j},xs),(ts : \{bs})))"),
            t => {
              @tactics.mp_tac(
                @equal.ap_term(tm("(LENGTH : (\{bs}) -> Num)"), t),
              )
            },
          ),
          rw([l("LENGTH_APPEND"), l("LENGTH")]),
          @int.asm_arith_tac,
        ]),
      ),
      expand("b", "ts", "us"),
      expand("c", "us", "vs"),
      expand("d", "vs", "zs"),
      exs(["(ys : \{bs})", "(zs : \{bs})"]),
      rw([thm("zquad")]),
      @tactics.first_x_assum(t => {
        guard @basics.is_eq(@kernel.concl(t)) &&
          @equal.lhs(@kernel.concl(t)) == tm(xs) else {
          return @tactics.no_tac
        }
        @simp.once_rewrite_tac(ths([t]))
      }),
      arw([
        l("EL_APPEND"),
        l("EL_CONS"),
        l("APPEND"),
        a("LT_REFL"),
        a("SUB_REFL"),
        arith("∀ j : Num, ∀ n : Num, !(j+n<j)"),
        arith("∀ j : Num, ∀ n : Num, j+n-j == n"),
      ]),
      calc(),
      rw([]),
    ]),
  )
}

///|
fn wide_access() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let w = "(x : Word[32])"
  let fp = "(fp : \{rty})"
  let ix = "val((J : Word[32]))"
  let base = "val((P : Word[32]))"
  let xs = "(xs : \{bs})"
  let ys = "(ys : \{bs})"
  let zs = "(zs : \{bs})"
  let old = "deserialise_i32(zquad(\{xs},\{ix}))"
  let addr = "word_add((P : Word[32]),(J : Word[32]))"
  let pos = "\{base}+\{ix}"
  let split = "LENGTH(\{ys}) == \{ix} && \{xs} == APPEND(\{ys},APPEND(zquad(\{xs},\{ix}),\{zs}))"
  let view = "star(pts(\{base},\{ys}),pts(\{pos}+4,\{zs}))"
  let after = "zput4(\{xs},\{ix},\{w})"
  let four = arith("4 == SUC(SUC(SUC(SUC(0))))")
  let _ = lemma(
    "zfocus4",
    "∀ a : Num, ∀ ys : \{bs}, ∀ mid : \{bs}, ∀ zs : \{bs}, LENGTH(mid) == 4 → pts(a,APPEND(ys,APPEND(mid,zs))) == star(pts(a+LENGTH(ys),mid),star(pts(a,ys),pts(a+LENGTH(ys)+4,zs)))",
    seq([
      strip(),
      arw([thm("pts_split")]),
      @tactics.match_accept_tac(thm("star_left_comm")),
    ]),
  )
  let fact = lemma(
    "zregion4",
    "∀ P : Word[32], ∀ J : Word[32], ∀ xs : \{bs}, ∀ ys : \{bs}, ∀ zs : \{bs}, ∀ x : Word[32], \{split} → pts(\{base},xs) == star(pts(\{pos},serialise_i32(\{old})),\{view}) && pts(\{base},\{after}) == star(pts(\{pos},serialise_i32(x)),\{view})",
    seq([
      gen(),
      @tactics.disch_then(t => {
        seq([
          @tactics.assume_tac(@bool.conjunct1(t)),
          rw([thm("zput4")]),
          @tactics.conj_tac,
          @tactics.conv_tac(
            @equal.rator_conv(
              @equal.rand_conv(
                @simp.once_rewrite_conv(ths([@bool.conjunct2(t)])),
              ),
            ),
          ),
        ])
      }),
      @tactics.first_x_assum(t => rw([@equal.gsym(t)])),
      rw([thm("zslice"), thm("zquad"), l("APPEND")]),
      rw([four, @wasm.thm("drop"), thm("zfour_roundtrip")]),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.mp_tac(
                at("zfocus4", [base, ys, "serialise_i32(\{w})", zs]),
              ),
              rw([thm("serialise_i32_length")]),
              calc(),
              rw([]),
            ]),
          ),
          seq([
            @tactics.mp_tac(
              at("zfocus4", [base, ys, "zquad(\{xs},LENGTH(\{ys}))", zs]),
            ),
            rw([thm("zquad"), l("LENGTH"), l("APPEND")]),
            calc(),
            rw([]),
          ]),
        ]),
      ),
    ]),
  )
  let mem = (data : String) => {
    region("(h : \{heap}) => star(pts(\{base},\{data}),\{fp}(gs,ms),h)")
  }
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ P : Word[32], ∀ xs : \{bs}, ∀ fp : \{rty}, ∀ J : Word[32], "
  let req = "\{base}+LENGTH(xs) <= 4294967296 && \{ix}+4 <= LENGTH(xs) → "
  for store in [false, true] {
    let op = if store { "store" } else { "load" }
    let stmt = if store {
      "∀ x : Word[32], \{req}sl_triple(st(APPEND(v,[\{i32(addr)},\{i32("x")}]),l,\{mem("xs")}),[Store(T_i32,NONE,0,0)],st(v,l,\{mem(after)}))"
    } else {
      "\{req}sl_triple(st(APPEND(v,[\{i32(addr)}]),l,\{mem("xs")}),[Load(T_i32,NONE,0,0)],st(APPEND(v,[\{i32(old)}]),l,\{mem("xs")}))"
    }
    let rule = lemma(
      "zwide_" + op,
      vars + stmt,
      seq([
        strip(),
        have(
          "∃ ys : \{bs}, ∃ zs : \{bs}, \{split}",
          seq([@tactics.match_mp_tac(thm("zquad_split")), arw([])]),
        ),
        @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
        @tactics.mp_tac(
          specialize(fact, ["(P : Word[32])", "(J : Word[32])", xs, ys, zs, w]),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @tactics.conj_tac,
            @tactics.disch_then(t => rw([t, thm("star_assoc")])),
          ]),
        ),
        @tactics.first(
          @list.List([
            solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            seq([
              @tactics.match_mp_tac(thm("st_cell_" + op)),
              have("\{pos}<4294967296", @int.asm_arith_tac),
              asimp([thm("val_add_nowrap"), a("ADD_CLAUSES")]),
            ]),
          ]),
        ),
      ]),
    )
    let fr = region("star(pts(val((src : Word[32])),\{source}),\{frame})")
    let args = [
        "(v : List[Value])", "(l : List[Value])", "(dst : Word[32])", xs, fr, "(j : Word[32])",
      ] +
      (if store { [w] } else { [] })
    let focus = @equal.once_depth_conv(@logic.focus_region(1))
    let step = @equal.conv_rule(
      @equal.rand_conv(
        @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
      ),
      @equal.beta_rule(specialize(rule, args)),
    )
    @logic.record(
      "zwide_dst_" + op,
      @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(step)),
    )
  }
}
