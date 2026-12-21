// One bulk reduction leaves the store and frame unchanged. The ensuing
// byte load/store and recursive instruction are ordinary basic code.

///|
let bulk_vars = "∀ d : Word[32], ∀ x : Word[32], ∀ k : Word[32], "

///|
let bulk_state : String = "∀ v : List[Value], ∀ l : List[Value], ∀ R : \{rty}, "

///|
let bulk_region : String = "(gs : List[Value]) => (ms : Num) => "

///|
let bulk_bytes = "List[Word[8]]"

///|
fn bulk_op(copy : Bool) -> String {
  if copy { "Memory_copy" } else { "Memory_fill" }
}

///|
fn bulk_const(x : String) -> String {
  "EConstNum(ConstInt32(\{x}))"
}

///|
fn bulk_stack(xs : Array[String]) -> String {
  "APPEND(v,[" + xs.map(x => "V_num(ConstInt32(\{x}))").join(",") + "])"
}

///|
fn bulk_code(copy : Bool, d : String, x : String, k : String) -> String {
  "[" + ([d, x, k].map(bulk_const) + [bulk_op(copy)]).join(",") + "]"
}

///|
fn bulk_byte(copy : Bool, d : String, x : String) -> String {
  let load = if copy { "Load(T_i32,SOME((Tp_i8,U)),0,0)," } else { "" }
  "[\{bulk_const(d)},\{bulk_const(x)},\{load}Store(T_i32,SOME(Tp_i8),0,0)]"
}

///|
fn bulk_next(copy : Bool, down : Bool, n : String) -> String {
  let d = if down { "word(val(d)+\{n})" } else { "d" }
  let x = if down { "word(val(x)+\{n})" } else { "x" }
  let dst = if down { "d" } else { "word(val(d)+1)" }
  let src = if down || !copy { "x" } else { "word(val(x)+1)" }
  "APPEND(\{bulk_byte(copy,d,x)},\{bulk_code(copy,dst,src,"word(\{n})")})"
}

///|
fn bulk_norm() -> Array[@kernel.Thm] raise {
  [
    @lists.thm("MAP_APPEND"), @lists.thm("MAP"), @wasm.thm("v_to_e"),
    @equal.gsym(@lists.thm("APPEND_ASSOC")), @lists.thm("APPEND"),
  ]
}

///|
fn bulk_strip() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.strip_tac)
}

///|
fn prove_bulk_steps() -> Unit raise {
  let _ = lemma(
    "bulk_val",
    "∀ n : Num, n < 4294967296 → val((word(n) : Word[32])) == n",
    seq([
      bulk_strip(),
      @tactics.match_mp_tac(@words.thm("VAL_WORD_EQ")),
      term_rw([@words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      term_asm([]),
    ]),
  )
  let _ = lemma(
    "bulk_limit",
    "∀ x : Word[32], val(x) < 4294967296",
    seq([
      @tactics.gen_tac,
      @tactics.mp_tac(@bool.ispec(tm("(x : Word[32])"), @words.thm("VAL_BOUND"))),
      term_rw([@words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      term_rw([]),
    ]),
  )
  let vs = "(v : List[Value])"
  let s = "(s : Wstore)"
  let f = "(f : Wframe)"
  let j = "(j : Num)"
  let m = "EL(\{j},s_mems(\{s}))"
  let mem = "mem_length(\{m})"
  let opt = [@ind_types.thm("option_INJ")]
  let unwind = @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv))
  let _ = lemma(
    "bulk_st",
    bulk_state + "∀ bs : List[B_e], ∀ q : \{sassn}, sl_triple(st(v,l,R),bs,q) == (∀ r : \{hprop}, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, ∀ b : Num, smem_ind(f_inst(f)) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f) && f_locs(f) == l && star(R(gvals(s,f),\{mem}),r,heap_of(\{m})) → safe(b,s,f,APPEND(MAP(v_to_e,v),MAP(Basic,bs)),lift(q,r)))",
    seq([
      term_rw([thm("sl_triple"), thm("triple"), thm("lift"), thm("st"), thm("star")]),
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.eq_tac,
      bulk_strip(),
      subst_vars(),
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      @tactics.exists_tac(tm(j)),
      term_asm([]),
      @tactics.exists_tac(tm("(h1 : \{heap})")),
      @tactics.exists_tac(tm("(h2 : \{heap})")),
      term_asm([]),
    ]),
  )
  let safe_step = lemma(
    "bulk_safe_step",
    "∀ b : Num, \{term_state}∀ out : List[Einstr], ∀ q : \{assn}, (reduce(s,f,es,s,f,out) && (\{term_next}reduce(s,f,es,s2,f2,es2) → s2 == s && f2 == f && es2 == out)) && (∀ a : Num, safe(a,s,f,out,q)) → safe(b,s,f,es,q)",
    seq([
      @tactics.gen_tac,
      @tactics.struct_cases_tac(@bool.spec(tm("(b : Num)"), @nums.thm("num_CASES"))),
      term_rw([thm("safe")]),
      bulk_strip(),
      @tactics.disj2_tac,
      @meson.asm_meson_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "bulk_frame",
    "∀ R : \{rty}, ∀ gs : List[Value], ∀ ms : Num, ∀ fr : \{hprop}, ∀ h : \{heap}, star(R(gs,ms),fr,h) → (∃ part : \{heap}, R(gs,ms,part))",
    seq([term_rw([thm("star")]), @meson.meson_tac(ths([]))]),
  )
  for copy in [false, true] {
    let op = bulk_op(copy)
    let name = op.to_lower()
    let args = ["d", "x", "k"].map(x => "Basic(\{bulk_const("(\{x} : Word[32])")})")
    let ins = "Basic(\{op})"
    let es = "[" + (args + [ins]).join(",") + "]"
    let code = bulk_code(copy, "d", "x", "k")
    let prefix = @bool.gen_all(
      prove_prefix(name, args, ins, prove_arities(name, ins, 3)),
    )
    let cases = step_cases_of(tm(s), tm(f), es)
    let _ = lemma(
      "st_" + name + "_const",
      bulk_vars + bulk_state + "∀ q : \{sassn}, sl_triple(st(\{bulk_stack(["d","x","k"])},l,R),[\{op}],q) == sl_triple(st(v,l,R),\{code},q)",
      term_rw([thm("bulk_st")] + bulk_norm()),
    )
    for kind in (if copy { ["zero", "up", "down"] } else { ["zero", "up"] }) {
      let zero = kind == "zero"
      let down = kind == "down"
      let next = if zero { "NIL" } else { bulk_next(copy, down, "n") }
      let step = if zero { "(NIL : List[Einstr])" } else { "MAP(Basic,\{next})" }
      let which = if zero { "nn == 0" } else if !copy { "nn_pred" } else if down {
        "ndest > nsrc"
      } else {
        "ndest <= nsrc"
      }
      let rule = rule_with(@wasm.thm("reduce_base_rules"), ["Basic(\{op})", which])
      let cond = if zero {
        "val(k) == 0"
      } else {
        "val(k) == n+1" + (if !copy { "" } else if down { " && val(d) > val(x)" } else { " && val(d) <= val(x)" })
      }
      let bound = (ms : String) => {
        "val(d)+val(k) <= \{ms}" + (if copy { " && val(x)+val(k) <= \{ms}" } else { "" })
      }
      let vars = bulk_vars + (if zero { "" } else { "∀ n : Num, " })
      let out = "APPEND(MAP(v_to_e,\{vs}),\{step})"
      let start = "APPEND(MAP(v_to_e,\{vs}),\{es})"
      let req = "smem_ind(f_inst(f)) == SOME(j) && \{bound(mem)} && \{cond}"
      let det = lemma(
        name + "_" + kind + "_step",
        vars + "∀ v : List[Value], ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, \{req} → reduce(s,f,\{start},s,f,\{out}) && (\{term_next}reduce(s,f,\{start},s2,f2,es2) → s2 == s && f2 == f && es2 == \{out})",
        seq([
          term_intro(),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([
              @tactics.mp_tac(term_at(@wasm.thm("decomp_reduce"), [
                s, f, "LBase(\{vs},NIL)", es, s, f, step,
              ])),
              term_rw([@wasm.thm("lfill"), @lists.thm("APPEND_NIL")] + bulk_norm()),
              @tactics.disch_then(t => @tactics.match_mp_tac(t)),
              @tactics.match_mp_tac(rule),
              unwind,
              @tactics.try_tac(@tactics.exists_tac(tm(j))),
              term_asm([]),
              unwind,
              term_asm([]),
            ]),
            seq([
              bulk_strip(),
              term_take(prefix),
              subst_vars(),
              @tactics.first_x_assum(t => @tactics.mp_tac(@drule.match_mp(cases)(t))),
              term_asm(opt),
              unwind,
              term_asm(opt),
              bulk_strip(),
              subst_vars(),
              term_asm(bulk_norm()),
              @tactics.try_tac(@int.asm_arith_tac),
              have("(nn_pred : Num) == (n : Num)", @int.asm_arith_tac),
              term_asm([]),
            ]),
          ])),
        ]),
      )
      let _ = lemma(
        name + "_" + kind,
        vars + bulk_state + "∀ q : \{sassn}, \{cond} && (∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, R(gs,ms,h) → \{bound("ms")}) && sl_triple(st(v,l,R),\{next},q) → sl_triple(st(v,l,R),\{code},q)",
        seq([
          term_rw([thm("bulk_st")]),
          bulk_strip(),
          @tactics.match_mp_tac(safe_step),
          @tactics.exists_tac(tm(out)),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([
              term_rw(bulk_norm()),
              @tactics.match_mp_tac(@simp.rewrite_rule(ths(bulk_norm()))(det)),
              @tactics.exists_tac(tm(j)),
              term_take(thm("bulk_frame")),
              @tactics.pop_assum(part => @tactics.first_assum(t => {
                @tactics.strip_assume_tac(@drule.match_mp(t)(part))
              })),
              term_asm([]),
            ]),
            seq([
              @tactics.gen_tac,
              term_rw(bulk_norm()),
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths(bulk_norm()))),
              term_use(),
              @tactics.exists_tac(tm(j)),
              term_asm([]),
            ]),
          ])),
        ]),
      )
    }
  }
}

///|
fn bulk_stars() -> Array[@kernel.Thm] {
  [thm("star_assoc"), thm("star_left_comm"), thm("star_comm")]
}

///|
/// Compute a one-byte prefix from the existing packed access rules.
/// The source is still owned after the store, in either copy direction.
fn prove_bulk_byte() -> Unit raise {
  let v = "(v : List[Value])"
  let l = "(l : List[Value])"
  let d = "(d : Word[32])"
  let x = "(x : Word[32])"
  let b = "(b : Word[8])"
  let a = "(a : Word[8])"
  let fp = "(fp : \{rty})(gs,ms)"
  let nil = "(NIL : \{bulk_bytes})"
  let simp = @simp.rewrite_rule(ths(bulk_norm() + bulk_stars() + [
    @lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES"), @class.thm("ETA_AX"),
    thm("byte_roundtrip"),
  ]))
  let join = (first : @kernel.Thm, next : @kernel.Thm) => {
    simp(@drule.match_mp(thm("sl_seq"))(@bool.conj(first, next)))
  }
  for copy in [false, true] {
    let dst = "pts(val(\{d}),[\{a}])"
    let src = "pts(val(\{x}),[\{b}])"
    let rest = if copy { "star(\{src},\{fp})" } else { fp }
    let r = bulk_region + "star(\{dst},\{rest})"
    let push = (stack : String, y : String) => {
      simp(term_at(thm("st_const"), [stack, l, r, "ConstInt32(\{y})"]))
    }
    let stack = "APPEND(\{v},[V_num(ConstInt32(\{d}))])"
    let first = join(push(v,d), push(stack,x))
    let read = if copy {
      join(first, simp(term_at(thm("st_load_byte_split"), [
        stack, l, "val(\{x})", nil, b, nil,
        bulk_region + "star(\{dst},\{fp})", x, "0", "0",
      ])))
    } else {
      first
    }
    let store = simp(term_at(thm("st_store_byte_split"), [
      v, l, "val(\{d})", nil, a, nil, bulk_region + rest, d, "0", "0",
      if copy { "(word_zx(\{b}) : Word[32])" } else { x },
    ]))
    let step = join(read, store)
    let vars = [v, l, d, x, a] + (if copy { [b] } else { [] }) + ["(fp : \{rty})"]
    record(bulk_op(copy).to_lower() + "_byte", @bool.genl(@list.List(vars.map(tm)), step))
  }
}

