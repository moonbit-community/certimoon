// Reassemble a decoder point using per-pass I/O increments. The
// previous call's output total is unrelated to the size of this slice.

///|
fn sd_point_args() -> Array[String] {
  [
    sd_state,
    "(v : StreamDecState)",
    "(view : \{bs})",
    "(chunk : \{bs})",
    word("n"),
    word("cap"),
    word("eof"),
    "(x : \{bs})",
    "(y : \{bs})",
    "(t : StreamDecState)",
    "(rank : Num)",
  ]
}

///|
fn sd_point_work(view : String) -> String {
  "sd_work(val(\{word("n")}),val(\{word("cap")})," +
  [0, 4, 52, 12, 108].map(k => "sd_at(\{view},\{k})").join(",") +
  ")"
}

///|
fn sd_point_open() -> Unit raise {
  let args = sd_point_args()
  let view = args[2]
  let fact = "sd_point(\{args.join(",")})"
  let _ = @logic.lemma_term(
    "sd_point_open",
    @bool.list_mk_forall(
      @list.List(args.map(tm)),
      tm(
        "\{fact} && sd_at(\{view},12) < 10 → sd_running(view) && (∃ seed : \{bs}, ∃ base : \{bs}, ∃ out : \{bs}, sd_account(view,v,x,y,t,seed,APPEND(base,x),out))",
      ),
    ),
    seq([
      rw([thm("sd_point")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.conj_tac,
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      sd_witness(["(seed : \{bs})", "(base : \{bs})", "(out : \{bs})"]),
      @tactics.first_assum(u => @tactics.accept_tac(u)),
    ]),
  )
}

///|
fn sd_point_move() -> Unit raise {
  let args = sd_point_args()
  let next = "(next : \{bs})"
  let a = "(a : \{bs})"
  let b = "(b : \{bs})"
  let u = "(u : StreamDecState)"
  let seed = "(seed : \{bs})"
  let base = "(base : \{bs})"
  let out = "(out : \{bs})"
  let xs = "APPEND(\{args[7]},\{a})"
  let ys = "APPEND(\{args[8]},\{b})"
  let init = "sd_point(\{args.join(",")})"
  let now = args.copy()
  now[2] = next
  now[7] = xs
  now[8] = ys
  now[9] = u
  now[10] = sd_point_work(next)
  let frame = "\{init} && LENGTH(\{next}) == LENGTH(view) && drop(40960,next) == drop(40960,view) && sd_at(next,20) == sd_at(view,20) && " +
    "sd_at(next,0) == sd_at(view,0)+LENGTH(\{a}) && sd_at(next,4) == sd_at(view,4)+LENGTH(\{b}) && " +
    "sd_at(next,40) == MOD(sd_at(view,40)+LENGTH(b),4294967296) && LENGTH(x)+LENGTH(a) <= val(n) && " +
    "\{xs} == take(LENGTH(\{xs}),chunk) && LENGTH(y)+LENGTH(b) <= val(cap) && sd_frame_same(view,next)"
  let acc = "sd_running(next) && sd_account(next,v,\{xs},\{ys},\{u},\{seed},APPEND(APPEND(\{base},x),a),\{out})"
  let ph = "sd_at(\{next},12)"
  let valid = "sd_valid(sd_write(next,32,if \{ph} == 10 { word(0) } else { word(4294967295) }))"
  let terminal = "\{valid} && dec_update(v,\{xs},\{ys},\{u}) && dec_hold(u) == sd_at(next,48) && dec_width(u) == sd_at(next,52) && " +
    "((\{ph} == 10 && dec_complete(u)) || (\{ph} == 11 && (∀ z : \{bs}, dec_reject(u,z))))"
  let facts = sd_fields(
    @simp.pure_once_rewrite_rule(ths([thm("sd_point")]))(
      @kernel.assume_rule(tm(init)),
    ),
  )
  for active in [true, false] {
    let name = if active { "sd_point_continue" } else { "sd_point_finish" }
    let more = if active { acc } else { terminal }
    let extra = if active { [seed, base, out] } else { [] }
    let stmt = tm("\{frame} && (\{more}) → sd_point(\{now.join(",")})")
    let proof = if active {
      seq([
        @tactics.disj1_tac,
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @tactics.first_assum(u => @tactics.accept_tac(u)),
            seq([
              sd_witness([seed, base, out]),
              rw([@lists.thm("APPEND_ASSOC")]),
              @tactics.first_assum(u => @tactics.accept_tac(u)),
            ]),
          ]),
        ),
      ])
    } else {
      seq([
        @tactics.disj2_tac,
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(
          @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
        ),
        @meson.asm_meson_tac(ths([])),
      ])
    }
    let params = args + [next, a, b, u] + extra
    let _ = @logic.lemma_term(
      name,
      @bool.list_mk_forall(@list.List(params.map(tm)), stmt),
      seq([
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        seq([0, 1, 2, 3, 4, 8, 11].map(i => @tactics.assume_tac(facts[i]))),
        rw([thm("sd_point")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(
          @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
        ),
        @tactics.try_tac(
          @logic.solve(
            arw([
              @lists.thm("LENGTH_APPEND"),
              thm("sd_mod_add"),
              thm("sd_frame_same"),
              @arith.thm("ADD_ASSOC"),
            ]),
          ),
        ),
        @tactics.try_tac(
          @logic.solve(
            seq([
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_frame_same")]))),
              arw([thm("sd_frame_same")]),
            ]),
          ),
        ),
        proof,
      ]),
      kind="theorem",
    )
  }
}
