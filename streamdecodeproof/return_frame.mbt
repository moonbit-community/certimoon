// Rebuild the exact ABI image from the state and destination payloads
// owned at a return. The caller's stack, globals and outside heap are
// those from the original native-call obligation.

///|
fn sd_call_return() -> @kernel.Term raise {
  let bridge = thm("sd_active_from_dispatch")
  let outer = @basics.strip_forall(@basics.dest_imp(@kernel.concl(bridge)).0).1
  let inner = @basics.strip_forall(@basics.dest_imp(outer).1).1
  parts(@basics.dest_imp(inner).1)[1]
}

///|
fn sd_dst_image(y : String) -> String {
  let dest = "(dst0 : \{bs})"
  let off = "val(\{word("off")})"
  "APPEND(take(\{off},\{dest}),APPEND(\{y},drop(\{off}+LENGTH(\{y}),\{dest})))"
}

///|
fn sd_live_cells(xs : String, y : String) -> Array[String] {
  let cells = sd_control_data(xs)
  cells[4] = "pts(val(\{word("dst")}),\{sd_dst_image(y)})"
  cells
}

///|
fn sd_return_frame() -> Unit raise {
  let y = "(y : \{bs})"
  let x = "(x : \{bs})"
  let off = word("off")
  let dst = "(dst0 : \{bs})"
  let cap = word("cap")
  let image = sd_dst_image(y)
  let _ = lemma(
    "sd_dst_length",
    "∀ dst0 : \{bs}, ∀ off : Word[32], ∀ cap : Word[32], ∀ y : \{bs}, val(off)+val(cap) <= LENGTH(dst0) && LENGTH(y) <= val(cap) → LENGTH(\{image}) == LENGTH(dst0)",
    seq([
      strip,
      @logic.have("val(\{off}) <= LENGTH(\{dst})", @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths([
          @lists.thm("LENGTH_APPEND"),
          thm("length_take"),
          thm("length_drop"),
        ]),
      ),
      @int.asm_arith_tac,
    ]),
  )
  let next = "(next : \{bs})"
  let code = word("code")
  let cells = sd_live_cells(next, y)
  let frame = region(cells).replace_all(
    old="(fp : \{rty})",
    new="(" + sd_heap_frame + ")",
  )
  let result = tm("st(\{values([code])},(locals : List[Value]),\{frame})")
  let ready = tm(
    "val(\{off})+val(\{cap}) <= LENGTH(\{dst}) && LENGTH(\{y}) <= val(cap) && " +
    "LENGTH(\{x}) <= val(\{word("n")}) && \{x} == take(LENGTH(x),(chunk : \{bs})) && LENGTH(\{next}) == LENGTH(\{sd_state}) && " +
    "sd_at(next,0) == LENGTH(x) && sd_at(next,4) == LENGTH(y) && (post : \{sd_cont})(val(\{code}),next,x,y)",
  )
  let conclusion = @basics.list_mk_icomb(
    "sd_entails",
    @list.List([result, sd_call_return()]),
  )
  let step = @bool.mk_imp(ready, conclusion)
  let star = [
    thm("sd_image_cells"),
    thm("region_cons"),
    @pair.thm("FST"),
    @pair.thm("SND"),
    @class.thm("ETA_AX"),
  ]
  let _ = @logic.lemma_term(
    "sd_return_frame",
    @bool.list_mk_forall(@kernel.frees(step), step),
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_dst_length", [dst, off, cap, y], arw([])),
      rw([thm("sd_entails"), thm("st")]),
      @logic.beta_goal(),
      rw([thm("star_pure_r"), @equal.gsym(thm("star_assoc"))]),
      rw(sd_stars() + star),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([]),
      sd_witness([code, sd_cells(cells)]),
      @logic.beta_goal(),
      arw(sd_stars() + star),
      sd_witness([next, x, y]),
      arw([]),
      @tactics.first_assum(u => @tactics.accept_tac(u)),
    ]),
    kind="theorem",
  )
}
