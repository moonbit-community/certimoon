// A persistent read view of a heap. Unlike owning a cell, this view can
// accompany an arbitrary assertion about the entire heap, including its
// equality to a saved heap. Loads preserve that assertion exactly.

///|
fn prove_readonly_load(byte~ : Bool = false) -> Unit raise {
  let w = w32
  let width = if byte { w8 } else { w32 }
  let mode = if byte { "SOME((Tp_i8, U))" } else { "NONE" }
  let view = if byte { "has_byte" } else { "has_i32" }
  let rule = if byte { "load_byte_read" } else { "load_read" }
  let value = if byte { "word_zx(x)" } else { "x" }
  let bytes = if byte { "[x]" } else { "serialise_i32(x)" }
  let bs = if byte {
    "[(x : \{width})]"
  } else {
    "serialise_i32((x : \{width}))"
  }
  let result = if byte { "sign_extend(U, 4, \{bs})" } else { bs }
  let size = if byte { "1" } else { "4" }
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let rw = (ts : Array[@kernel.Thm]) => @simp.rewrite_tac(ths(ts))
  let arw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(ths(ts))
  let strip = @tactics.disch_then(th => @tactics.strip_assume_tac(th))
  def(
    view,
    "\{view}((h : \{heap}), (a : Num), (x : \{width})) == (∃ q : \{hprop}, star(pts(a, \{bytes}), q, h))",
  )
  let has = thm(view)
  let _ = lemma(
    "\{view}_star",
    "∀ p : \{hprop}, ∀ r : \{hprop}, ∀ h : \{heap}, ∀ a : Num, ∀ x : \{width}, star((h0 : \{heap}) => p(h0) && \{view}(h0, a, x), r, h) → \{view}(h, a, x)",
    seq([
      gen,
      rw([thm("star")]),
      strip,
      @tactics.undisch_tac(
        tm("\{view}((h1 : \{heap}), (a : Num), (x : \{width}))"),
      ),
      rw([has]),
      strip,
      @tactics.exists_tac(tm("star((q : \{hprop}), (r : \{hprop}))")),
      rw([@equal.gsym(thm("star_assoc"))]),
      @simp.once_rewrite_tac(ths([thm("star")])),
      beta_goal(),
      @tactics.exists_tac(tm("(h1 : \{heap})")),
      @tactics.exists_tac(tm("(h2 : \{heap})")),
      arw([]),
    ]),
  )
  let _ = lemma(
    "\{view}_load",
    "∀ m : \{mem_ty}, ∀ n : Num, ∀ off : Num, ∀ x : \{width}, \{view}(heap_of(m), n + off, x) → load(m, n, off, \{size}) == SOME(\{bytes})",
    seq([
      gen,
      rw([has]),
      strip,
      @tactics.mp_tac(
        readonly_inst(thm("load_pts"), [
          "(m : \{mem_ty})",
          "(n : Num)",
          "(off : Num)",
          bs,
          "(q : \{hprop})",
        ]),
      ),
      arw([
        thm("serialise_i32_length"),
        @lists.thm("LENGTH"),
        @equal.gsym(@lists.thm("LENGTH_EQ_NIL")),
        arith("!(4 == 0)"),
        arith("!(SUC(0) == 0)"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let s = tm("(s : Wstore)")
  let f = tm("(f : Wframe)")
  let k = "Basic(EConstNum(ConstInt32((k : \{w}))))"
  let load = "Basic(Load(T_i32, \{mode}, (a : Num), (off : Num)))"
  let prefix = @bool.gen_all(
    thm(if byte { "prefix_load_packed_i32" } else { "prefix_load" }),
  )
  let cases = lazily(() => {
    @wasm.step_cases(s, f, tm("[\{k}, \{load}]"), compute=!byte)
  })
  let rb = @bool.conjuncts_rule(@wasm.thm("reduce_base_rules")).to_array()
  let mem = "EL((j : Num), s_mems((s : Wstore)))"
  let ph = "(h0 : \{heap}) => (p : \{sassn})((vs0 : List[Value]), f_locs((f : Wframe)), gvals((s : Wstore), f), mem_length(\{mem}), h0)"
  let _ = prove_value_rule(
    "sl_\{rule}",
    "∀ p : \{sassn}, ∀ k : \{w}, ∀ x : \{width}, ∀ a : Num, ∀ off : Num, sl_triple((vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ vs0 : List[Value], vs == APPEND(vs0, [V_num(ConstInt32(k))]) && p(vs0, lc, gs, ms, h) && \{view}(h, val(k) + off, x), [Load(T_i32, \{mode}, a, off)], (vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ vs0 : List[Value], vs == APPEND(vs0, [V_num(ConstInt32(\{value}))]) && p(vs0, lc, gs, ms, h) && \{view}(h, val(k) + off, x))",
    [k],
    load,
    "wasm_deserialise_num(\{result}, T_i32)",
    prefix,
    cases,
    seq([
      @tactics.match_mp_tac(rb[if byte { 14 } else { 12 }]),
      @tactics.exists_tac(tm("(j : Num)")),
      @tactics.exists_tac(tm(mem)),
      arw([@wasm.thm("t_num_length"), @wasm.thm("tp_num_length")]),
    ]),
    facts=have(
      if byte {
        "load_packed(U, \{mem}, val((k : \{w})), (off : Num), 1, 4) == SOME(\{result})"
      } else {
        "load(\{mem}, val((k : \{w})), (off : Num), 4) == SOME(\{result})"
      },
      seq([
        if byte {
          seq([
            rw([@wasm.thm("load_packed")]),
            @tactics.subgoal_then(
              tm("load(\{mem}, val((k : \{w})), (off : Num), 1) == SOME(\{bs})"),
              th => rw([th, @wasm.thm("map_option")]),
            ),
          ])
        } else {
          @tactics.all_tac
        },
        @tactics.match_mp_tac(
          readonly_inst(thm("\{view}_load"), [
            mem,
            "val((k : \{w}))",
            "(off : Num)",
            "(x : \{width})",
          ]),
        ),
        @tactics.match_mp_tac(
          readonly_inst(thm("\{view}_star"), [
            ph,
            "(r : \{hprop})",
            "heap_of(\{mem})",
            "val((k : \{w})) + (off : Num)",
            "(x : \{width})",
          ]),
        ),
        arw([]),
      ]),
    ),
    again=byte,
    unfold=if byte {
      ["t_num_length", "tp_num_length", "wasm_deserialise_num"].map(@wasm.thm) +
      [@pair.thm("PAIR_EQ"), thm("load8_zx")]
    } else {
      [
        "smem_ind", "load", "read_bytes", "mem_length", "deserialise_i32", "t_num_length",
        "wasm_deserialise_num",
      ].map(@wasm.thm) +
      [
        thm("deserialise_serialise_i32"),
        @simp.rewrite_rule(ths([@wasm.thm("deserialise_i32")]))(
          thm("deserialise_serialise_i32"),
        ),
      ]
    },
  )
  let v = "(v : List[Value])"
  let l = "(l : List[Value])"
  let rr = "(R : \{rty})"
  let source = readonly_inst(thm("sl_\{rule}"), [
    "st(\{v}, \{l}, \{rr})",
    "(k : \{w})",
    "(x : \{width})",
    "(a : Num)",
    "(off : Num)",
  ])
  let triple = args_of(@kernel.concl(source), "sl_triple", 3).unwrap()
  let ent = seq([
    gen,
    rw([thm("st")]),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(),
    @tactics.try_tac(@tactics.exists_tac(tm(v))),
    arw([]),
    @tactics.try_tac(@meson.asm_meson_tac(ths([]))),
  ])
  let _ = lemma(
    "st_\{rule}",
    "∀ v : List[Value], ∀ l : List[Value], ∀ R : \{rty}, ∀ k : \{w}, ∀ x : \{width}, ∀ a : Num, ∀ off : Num, (∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, R(gs, ms, h) → \{view}(h, val(k) + off, x)) → sl_triple(st(APPEND(v, [V_num(ConstInt32(k))]), l, R), [Load(T_i32, \{mode}, a, off)], st(APPEND(v, [V_num(ConstInt32(\{value}))]), l, R))",
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("sl_conseq")),
      @tactics.exists_tac(triple[0]),
      @tactics.exists_tac(triple[2]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          ent,
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([@tactics.accept_tac(source), ent]),
          ),
        ]),
      ),
    ]),
  )
}

///|
fn readonly_inst(th : @kernel.Thm, xs : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(xs.map(tm)), th)
}
