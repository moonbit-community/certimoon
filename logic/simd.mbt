// Integer SIMD. As for scalar arithmetic, the stack rules are independent
// of the frame. Keep vector values abstract during symbolic execution.

///|
fn simd_ops() -> Array[(String, Array[String], String, Array[String], String, Int)] {
  let x = "V_vec(ConstVec128((x : V128)))"
  let y = "V_vec(ConstVec128((y : V128)))"
  [
    ("unop_vec", ["op : Unop_vec", "x : V128"], "Unop_vec((op : Unop_vec))",
      [x], "V_vec(ConstVec128(app_unop_vec_v(op,x)))", 11),
    ("binop_vec", ["op : Binop_vec", "x : V128", "y : V128"], "Binop_vec((op : Binop_vec))",
      [x, y], "V_vec(ConstVec128(v128_bin(op,x,y)))", 12),
    ("splat_vec", ["sv : Shape_vec", "c : V_num"], "Splat_vec((sv : Shape_vec))",
      ["V_num((c : V_num))"], "V_vec(app_splat_vec(sv,c))", 17),
    ("extract_vec", ["sv : Shape_vec", "sx : Sx", "i : Num", "x : V128"],
      "Extract_vec((sv : Shape_vec),(sx : Sx),(i : Num))",
      [x], "V_num(app_extract_vec(sv,sx,i,ConstVec128(x)))", 18),
  ]
}

///|
fn prove_simd_rules() -> Unit raise {
  let _ = lemma(
    "extract_lane32",
    "∀ sx : Sx, ∀ i : Num, ∀ x : V128, app_extract_vec(Svi(I32_4),sx,i,ConstVec128(x)) == ConstInt32(word(v128_u32(x,i)))",
    term_rw(["app_extract_vec","deserialise_i32","v128_u32"].map(@wasm.thm)),
  )
  let compute = @wasm.compute_conv([])
  for (width,count) in [(16,8),(32,4)] {
    let shape = "Svi(I\{width}_\{count})"
    let pack = "v128_pack\{width}"
    let _ = lemma(
      "v128_splat\{width}",
      "∀ x : Word[32], app_splat_vec(\{shape},ConstInt32(x)) == ConstVec128(\{pack}((i : Num) => val(x)))",
      @tactics.conv_tac(compute),
    )
  }
  let s = tm("(s : Wstore)")
  let f = tm("(f : Wframe)")
  let rb = @bool.conjuncts_rule(@wasm.thm("reduce_base_rules")).to_array()
  let rs = @bool.conjuncts_rule(@wasm.thm("reduce_simple_rules")).to_array()
  let assn = (vs : String, frame : String) => {
    "(vs : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (∃ vs0 : List[Value], vs == APPEND(vs0,[\{vs}]) && \{frame})"
  }
  let plain = "p(vs0,ls,gs,ms,h)"
  let as_basic = (v : String) => {
    "Basic(" + v.replace_all(old="V_vec(",new="EConstVec(").replace_all(old="V_num(",new="EConstNum(") + ")"
  }
  let defs = ["app_unop_vec", "app_binop_vec", "app_binop_vec_v", "map_option"].map(@wasm.thm)
  for (name, vars, op, inputs, result, index) in simd_ops() {
    let instr = "Basic(\{op})"
    let ops = inputs.map(as_basic)
    let code = "[" + (ops + [instr]).join(",") + "]"
    let (_, body) = @basics.strip_abs(tm(vars.map(v => "(\{v}) => ").join("") + as_basic(result)))
    let typed = if index == 11 {
      "Basic(EConstVec(app_unop_vec((op : Unop_vec),ConstVec128((x : V128)))))"
    } else { show(body) }
    let prefix = prove_prefix(name, ops, instr, prove_arities(name, instr, ops.length()))
    let _ = prove_value_rule(
      "sl_" + name,
      "∀ p : \{sassn}, " + vars.map(v => "∀ \{v}, ").join("") +
      "sl_triple(\{assn(inputs.join(","),plain)},[\{op}],\{assn(result,plain)})",
      ops, instr, "", prefix,
      lazily(() => @wasm.step_cases(s,f,tm(code),compute=false)),
      seq([
        @tactics.match_mp_tac(rb[0]),
        if index == 12 {
          seq([@tactics.match_mp_tac(rs[index]), term_rw(defs)])
        } else {
          @tactics.match_accept_tac(rs[index])
        },
      ]),
      step="[\{typed}]",
      unfold=defs,
    )
  }
  let k = "Basic(EConstNum(ConstInt32((k : \{w32}))))"
  let load = "Basic(Load_vec(Load_128,(a : Num),(off : Num)))"
  let prefix = prove_prefix("load_v128",[k],load,prove_arities("load_vec",load,1))
  let mem = "EL((j : Num),s_mems((s : Wstore)))"
  let frame = "star((p : \{sassn})((vs0 : List[Value]),f_locs((f : Wframe)),gvals(s,f),mem_length(\{mem})),(r : \{hprop}))"
  let heap_post = "star(pts(val(k)+off,bs),p(vs0,ls,gs,ms),h)"
  let bs = "(bs : List[Word[8]])"
  let defs = ["load_vec","t_vec_length"].map(@wasm.thm)
  let _ = prove_value_rule(
    "sl_load_v128",
    "∀ p : \{sassn}, ∀ k : Word[32], ∀ a : Num, ∀ off : Num, ∀ bs : List[Word[8]], LENGTH(bs) == 16 → sl_triple(\{assn("V_num(ConstInt32(k))",heap_post)},[Load_vec(Load_128,a,off)],\{assn("V_vec(ConstVec128(deserialise_v128(bs)))",heap_post)})",
    [k],load,"",prefix,
    lazily(() => @wasm.step_cases(s,f,tm("[\{k},\{load}]"),compute=false)),
    seq([
      @tactics.match_mp_tac(rb[20]),
      @tactics.exists_tac(tm("(j : Num)")),
      @tactics.exists_tac(tm(mem)),
      term_asm(defs),
    ]),
    step="[Basic(EConstVec(ConstVec128(deserialise_v128(\{bs}))))]",
    facts=have(
      "load(\{mem},val((k : Word[32])),(off : Num),16) == SOME(\{bs})",
      seq([
        @tactics.mp_tac(term_at(thm("load_pts"),[mem,"val((k : Word[32]))","(off : Num)",bs,frame])),
        term_rw([@equal.gsym(thm("star_assoc")),@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),
        term_asm([]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        term_rw([]),
      ]),
    ),
    unfold=defs,
  )
}

///|
fn prove_simd_states(frame : String, vars : String) -> Unit raise {
  let _ = st_rule("st_const_vec",
    "\{vars}, ∀ c : V_vec, sl_triple(st(v,l,r),[EConstVec(c)],st(APPEND(v,[V_vec(c)]),l,r))",
    "sl_const_vec", [frame,"(c : V_vec)"])
  for (name, args, op, inputs, result, _) in simd_ops() {
    let _ = st_rule(
      "st_" + name, vars + ", " + args.map(v => "∀ \{v}, ").join("") +
      "sl_triple(st(APPEND(v,[\{inputs.join(",")}]),l,r),[\{op}],st(APPEND(v,[\{result}]),l,r))",
      "sl_" + name, [frame] + args.map(v => "(\{v})"),
    )
  }
  for name in ["set","tee"] {
    let post = if name == "set" { "v" } else { "APPEND(v,[V_vec(c)])" }
    let _ = st_rule(
      "st_local_" + name + "_vec",
      "\{vars}, ∀ k : Num, ∀ c : V_vec, k < LENGTH(l) → sl_triple(st(APPEND(v,[V_vec(c)]),l,r),[Local_\{name}(k)],st(\{post},list_update(l,k,V_vec(c)),r))",
      "sl_local_" + name + "_vec", [frame,"(k : Num)","(c : V_vec)"],
    )
  }
}

///|
fn prove_simd_slices() -> Unit raise {
  let w = bulk_bytes
  let frame = "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs0 == (v : List[Value]) && ls == (l : List[Value]) && (fp : \{rty})(gs,ms,h)"
  let region = (a : String, bs : String) => bulk_region + "star(pts(\{a},\{bs}),fp(gs,ms))"
  let args = ["(v : List[Value])","(l : List[Value])","(P : Word[32])","(xs : \{w})","(fp : \{rty})"]
  let p = "val((P : Word[32]))"
  let j = "val((J : Word[32]))"
  let i = "\{j}+(off : Num)"
  let xs = "(xs : \{w})"
  let mid = bulk_slice(xs,i,"16")
  let sides = bulk_sides(p,xs,i,"16")
  let fp = bulk_region + "star(\{sides},(fp : \{rty})(gs,ms))"
  for read in [true, false] {
    let name = if read { "load_v128" } else { "store_v128" }
    let op = if read { "Load_vec(Load_128,a,off)" } else { "Store_vec(Store_128,a,off)" }
    let vec = if read { [] } else { ["(x : V128)"] }
    let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ P : Word[32], ∀ xs : \{w}, ∀ fp : \{rty}, " +
      (if read { "" } else { "∀ x : V128, " })
    let stmt = (address : String, base : String, data : String, after : String) => {
      let input = "V_num(ConstInt32(\{address}))" + (if read { "" } else { ",V_vec(ConstVec128(x))" })
      let post = if read { "APPEND(v,[V_vec(ConstVec128(deserialise_v128(\{data})))])" } else { "v" }
      "sl_triple(st(APPEND(v,[\{input}]),l,\{region(base,"xs")}),[\{op}],st(\{post},l,\{region(base,after)}))"
    }
    let memarg = ["(a : Num)", "(off : Num)"]
    let inst = term_at(thm("sl_" + name), [frame,args[2]] + memarg + vec + [xs])
    let (pre,_,post) = triple_parts(@bool.undisch(inst))
    let direct = lemma(
      "st_" + name,
      vars + "∀ a : Num, ∀ off : Num, LENGTH(xs) == 16 → " +
      stmt("P","val(P)+off","xs",if read { "xs" } else { "serialise_v128(x)" }),
      seq([
        bulk_strip(),
        @tactics.match_mp_tac(thm("sl_conseq")),
        @tactics.exists_tac(pre),
        @tactics.exists_tac(post),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(@list.List([
          solve(seq([@tactics.match_mp_tac(inst),term_asm([])])),
          seq([
            term_rw([thm("st"),thm("star_pure_r"),@class.thm("ETA_AX")]),
            bulk_strip(),
            subst_vars(),
            @tactics.try_tac(@tactics.exists_tac(tm(args[0]))),
            term_asm([]),
          ]),
        ])),
      ]),
    )
    let data = "serialise_v128((x : V128))"
    let after = if read { xs } else { bulk_splice(xs,i,"16",data) }
    let focus = term_at(thm("bulk_focus"),[p,xs,i,"16"])
    let rule = @equal.beta_rule(term_at(direct,[args[0],args[1],"word_add((P : Word[32]),(J : Word[32]))",mid,fp]+vec+memarg))
    let side = seq([
      @simp.asm_simp_tac(ths([thm("bulk_slice_length"),@wasm.thm("serialise_v128_len")])),
      @int.asm_arith_tac,
    ])
    let _ = lemma(
      "st_" + name + "_offset",
      vars + "∀ J : Word[32], ∀ a : Num, ∀ off : Num, val(P)+LENGTH(xs) <= 4294967296 && val(J)+off+16 <= LENGTH(xs) → " +
      stmt("word_add(P,J)","val(P)",mid,after),
      seq([
        bulk_strip(),
        have("\{p}+\{j} < 4294967296",@int.asm_arith_tac),
        if read { @tactics.all_tac } else {
          seq([
            @tactics.mp_tac(term_at(thm("bulk_splice"),[p,xs,i,"16",data])),
            @tactics.thenl(@tactics.ants_tac,@list.List([side,@tactics.disch_then(t => term_rw([t]))])),
          ])
        },
        @tactics.mp_tac(focus),
        @tactics.thenl(@tactics.ants_tac,@list.List([side,@tactics.disch_then(t => term_rw([t]))])),
        @tactics.mp_tac(rule),
        @tactics.thenl(@tactics.ants_tac,@list.List([
          side,
          @simp.asm_simp_tac(ths([thm("val_add_nowrap"),@arith.thm("ADD_ASSOC")] + bulk_stars())),
        ])),
      ]),
    )
  }
}
