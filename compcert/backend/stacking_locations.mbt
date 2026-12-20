// CompCert v3.18, backend/Stackingproof.v, Local and Outgoing slots.
// See stacking_program.mbt for the license.

///|
let stacking_location_args : String =
  "∀ j : \{op_injection_type}, ∀ sp : Positive, ∀ pos : Int, ∀ bound : Int, ∀ sl : Slot, ∀ ls : Linear_locset, "

///|
let stacking_location_lhs : String = "stacking_contains_locations(j, sp, pos, bound, sl, ls)"

///|
let stacking_slot_args : String = "∀ ofs : Int, ∀ ty : Typ, "

///|
let stacking_slot_valid : String = (
  #|int_of_num(0) <= ofs → ofs + locations_typesize(ty) <= bound → int_divides(typealign(ty), ofs) →
)

///|
let stacking_slot_value : String = (
  #|(∃ v : Val, mem_load(chunk_of_type(ty), m, sp, pos + int_of_num(4) * ofs) == SOME(v) &&
  #|   val_inject(j, ls(S(sl, ofs, ty)), v))
)

///|
fn define_stacking_locations() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let name = "stacking_contains_locations"
  let args = stacking_location_args
  let lhs = stacking_location_lhs
  let pred = (
    #|int_divides(int_of_num(8), pos) && int_of_num(0) <= pos &&
    #|pos + int_of_num(4) * bound <= two_power_nat(64) &&
    #|mem_range_perm(m, sp, pos, pos + int_of_num(4) * bound, Cur, Freeable) &&
    $|(\{stacking_slot_args} \{stacking_slot_valid} \{stacking_slot_value})
  )
  let footprint = "blk == sp && pos <= i && i < pos + int_of_num(4) * bound"
  let p = "((m : Mem) => \{pred})"
  let fp = "((blk : Positive) => (i : Int) => \{footprint})"
  // A slot is measured in words. Every byte loaded for it belongs to
  // the half-open interval in the assertion's footprint.
  lemma("stacking_slot_footprint", (
    #|∀ pos : Int, ∀ bound : Int, ∀ ofs : Int, ∀ ty : Typ, ∀ i : Int,
    #|int_of_num(0) <= ofs → ofs + locations_typesize(ty) <= bound →
    #|pos + int_of_num(4) * ofs <= i &&
    #|  i < pos + int_of_num(4) * ofs + size_chunk(chunk_of_type(ty)) →
    #|pos <= i && i < pos + int_of_num(4) * bound
  ), seq([
    rw([thm("stacking_size_type_chunk"), thm("stacking_typesize_typesize")]),
    @int.int_arith_tac,
  ]))
  let invar = seq([
    gens, @tactics.disch_then(h => @tactics.disch_then(changed => {
      let xs = @bool.conjuncts_rule(h).to_array()
      let keep = (lemma_name : String) => @drule.match_mp(thm(lemma_name))(changed)
      let sp = tm("(sp : Positive)")
      let slot = @list.List([tm("(ofs : Int)"), tm("(ty : Typ)")])
      let load = @bool.specl(@list.List([
        tm("chunk_of_type((ty : Typ))"), sp, tm("(pos : Int) + int_of_num(4) * (ofs : Int)"),
      ]), keep("mem_load_unchanged_on"))
      seq([
        rw([xs[0], xs[1], xs[2]]),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            @tactics.mp_tac(@bool.spec(sp, keep("mem_perm_unchanged_on"))),
            @tactics.mp_tac(xs[3]), rw([thm("mem_range_perm")]), op_meson([]),
          ]),
          seq([
            gens, @tactics.mp_tac(load), rw([]),
            op_meson([@bool.specl(slot, xs[4]), thm("stacking_slot_footprint")]),
          ]),
        ])),
      ])
    })),
  ])
  let valid = seq([
    rw([thm("mem_range_perm")]), @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(), op_meson([thm("mem_perm_valid_block")]),
  ])
  // Rebuild the memory assertion through the common abstract type, proving
  // both obligations before exposing its predicate and footprint.
  lemma(name + "_wf", args + "massert_wf(\{p}, \{fp})", seq([
    gens, @tactics.conv_tac(@simp.rewr_conv(thm("massert_wf"))),
    @tactics.conv_tac(@equal.depth_conv(@equal.beta_conv)),
    @tactics.thenl(@tactics.conj_tac, @list.List([invar, valid])),
  ]))
  def(name, args + "\{lhs} == mk_massert((\{p}, \{fp}))")
  lemma(name + "_fields", args + "dest_massert(\{lhs}) == (\{p}, \{fp})",
    rw([thm(name), @equal.gsym(@bool.conjunct2(thm("massert_tybij"))),
      @pair.thm("FST"), @pair.thm("SND"), thm(name + "_wf")]))
  let project = rw([thm("m_pred"), thm("m_footprint"), thm(name + "_fields"),
    @pair.thm("FST"), @pair.thm("SND")])
  lemma(name + "_pred", args + "∀ m : Mem, m_pred(\{lhs}, m) == (\{pred})", project)
  lemma(name + "_footprint", args + "∀ blk : Positive, ∀ i : Int, m_footprint(\{lhs}, blk, i) == (\{footprint})", project)
}
