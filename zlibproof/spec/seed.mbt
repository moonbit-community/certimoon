// The window check restricts the dictionary to its suffix. States carry only O,
// newest first. A command sees S ++ O and can overlap the seed boundary.
// Project back to O before progress, capacity and final-output checks.

///|
fn define_seeded() -> Unit raise {
  def(
    "seed_command",
    "seed_command(seed,window,input,s) == phase_command(zphase(s),seed,window,input,cursor(s),history(s))",
  )
  def(
    "seed_step",
    (
      #|seed_step(seed,limit,window,input,s) ==
      #|  ((cmd : (Bool,ZState)) => commit_command(limit,input,s,FST(cmd),SND(cmd)))
      #|    (seed_command(seed,window,input,s))
    ),
  )
  prim(
    "seed_walk",
    (
      $|(seed_walk : (Num, \{bs}, Option[Num], Num, \{bs}, ZState) -> DecodeResult)(0,seed,limit,window,input,s) == Exhausted &&
      #|seed_walk(SUC(n),seed,limit,window,input,s) ==
      #|  resume_walk(seed_step(seed,limit,window,input,s),
      #|    (t : ZState) => seed_walk(n,seed,limit,window,input,t))
    ),
  )
  def(
    "inflate_raw_seeded",
    "inflate_raw_seeded(seed,limit,window,input,p) == seed_walk(1+(8*LENGTH(input)-p),seed,limit,window,input,initial_state(p))",
    doc="The seed supplies history only. The capacity and successful result count newly produced bytes.",
  )
  let step = lemma(
    "seed_step_empty",
    state_args + "seed_step(NIL,limit,window,input,s) == step(limit,window,input,s)",
    rw(["seed_step", "seed_command", "step", "command"].map(thm)),
  )
  let walk = lemma(
    "seed_walk_empty",
    "∀ n : Num, " + state_args +
    "seed_walk(n,NIL,limit,window,input,s) == walk(n,limit,window,input,s)",
    seq([@nums.induct_tac, arw([thm("seed_walk"), thm("walk"), step])]),
  )
  let raw = lemma(
    "inflate_raw_seeded_empty",
    "∀ limit : Option[Num], ∀ window : Num, ∀ input : \{bs}, ∀ p : Num, inflate_raw_seeded(NIL,limit,window,input,p) == inflate_raw(limit,window,input,p)",
    rw([thm("inflate_raw_seeded"), thm("inflate_raw"), walk]),
    kind="theorem",
  )
  def(
    "spec_decode_into_seeded",
    (
      #|spec_decode_into_seeded(seed,input,cap) ==
      #|  (if !zheader_valid(input) { Invalid } else {
      #|    if has_dictionary(input) { UnsupportedDictionary } else {
      #|      finish_member(inflate_raw_seeded(seed,SOME(cap),zwindow(input),input,16),input) } })
    ),
    doc="Apply the legacy RFC 1950 framing policy to a supplied history suffix. FDICT retains its legacy error.",
  )
  let _ = lemma(
    "spec_decode_into_seeded_empty",
    "∀ input : \{bs}, ∀ cap : Num, spec_decode_into_seeded(NIL,input,cap) == spec_decode_into(input,cap)",
    rw([thm("spec_decode_into_seeded"), thm("spec_decode_into"), thm("decode"), raw]),
    kind="theorem",
  )
}


///|
fn define_seed_copy() -> Unit raise {
  prim(
    "unseed",
    "unseed((NIL : \{bs}), (xs : \{bs})) == xs && unseed(CONS(x,seed),xs) == unseed(seed,TL(xs))",
    on="list",
  )
  let _ = lemma(
    "unseed_append",
    "∀ seed : \{bs}, ∀ out : \{bs}, unseed(seed,APPEND(seed,out)) == out",
    seq([
      @lists.list_induct_tac,
      arw([thm("unseed"), @lists.thm("APPEND"), @lists.thm("TL")]),
    ]),
  )
  def(
    "seed_copy",
    "seed_copy(n,d,hist,seed) == REVERSE(unseed(seed,REVERSE(copy(n,d,APPEND(hist,REVERSE(seed))))))",
    doc="Copy in the logical history S ++ O and retain only the new output history.",
  )
  let l = @lists.thm
  let a = @arith.thm
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let vars = "∀ n : Num, ∀ d : Num, ∀ hist : \{bs}, ∀ seed : \{bs}, "
  let project = [l("REVERSE_APPEND"),l("REVERSE_REVERSE"),thm("unseed_append")]
  let inside = lemma(
    "copy_inside",
    vars + "1 <= d && d <= LENGTH(hist) → copy(n,d,APPEND(hist,seed)) == APPEND(copy(n,d,hist),seed)",
    seq([
      @nums.induct_tac, rw([thm("copy")]),strip,
      have("(d : Num)-1 < LENGTH((hist : \{bs}))",@int.asm_arith_tac),
      @tactics.first_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([
        tm("(d : Num)"),tm("CONS(EL(d-1,(hist : \{bs})),hist)"),tm("(seed : \{bs})"),
      ]),t))),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        seq([rw([l("LENGTH")]),@int.asm_arith_tac]),
        arw([l("EL_APPEND"),l("LENGTH"),l("APPEND")]),
      ])),
    ]),
  )
  let _ = lemma(
    "seed_copy_inside",
    vars + "1 <= d && d <= LENGTH(hist) → seed_copy(n,d,hist,seed) == copy(n,d,hist)",
    seq([strip,@simp.asm_simp_tac(ths([thm("seed_copy"),inside]+project))]),
  )
  let prefix = lemma(
    "copy_dict_prefix",
    vars + "LENGTH(hist)+n <= d && d <= LENGTH(hist)+LENGTH(seed) → copy(n,d,APPEND(hist,REVERSE(seed))) == APPEND(stored_bytes(n,seed,LENGTH(seed)-(d-LENGTH(hist)),hist),REVERSE(seed))",
    seq([
      @nums.induct_tac,rw([thm("copy"),thm("stored_bytes")]),strip,
      have("!((d : Num)-1 < LENGTH((hist : \{bs}))) && d-1-LENGTH(hist) < LENGTH(REVERSE((seed : \{bs}))) && SUC(d-1-LENGTH(hist)) == d-LENGTH(hist) && LENGTH(seed)-(d-SUC(LENGTH(hist))) == LENGTH(seed)-(d-LENGTH(hist))+1",
        seq([rw([l("LENGTH_REVERSE")]),@int.asm_arith_tac])),
      @logic.split_conjs(),
      @tactics.mp_tac(at("history_forward",["REVERSE((seed : \{bs}))","(d : Num)-1-LENGTH((hist : \{bs}))"])),
      arw([l("REVERSE_REVERSE"),l("LENGTH_REVERSE"),l("EL_APPEND")]),
      @tactics.disch_tac,
      @tactics.first_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([
        tm("(d : Num)"),tm("CONS(EL(LENGTH((seed : \{bs}))-(d-LENGTH((hist : \{bs}))),seed),hist)"),tm("(seed : \{bs})"),
      ]),t))),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        seq([rw([l("LENGTH")]),@int.asm_arith_tac]),
        arw([l("EL_APPEND"),l("LENGTH"),l("APPEND")]),
      ])),
    ]),
  )
  let split = lemma(
    "copy_dict_add",
    "∀ k : Num, ∀ n : Num, ∀ d : Num, ∀ hist : \{bs}, copy(k+n,d,hist) == copy(n,d,copy(k,d,hist))",
    seq([@nums.induct_tac,arw([a("ADD_CLAUSES"),thm("copy")])]),
  )
  let size = lemma(
    "stored_bytes_length",
    "∀ n : Num, ∀ input : \{bs}, ∀ i : Num, ∀ hist : \{bs}, LENGTH(stored_bytes(n,input,i,hist)) == LENGTH(hist)+n",
    seq([@nums.induct_tac,arw([thm("stored_bytes"),l("LENGTH")]),@int.arith_tac]),
  )
  let k = "(k : Num)"
  let h = "(hist : \{bs})"
  let d = "(d : Num)"
  let seed = "(seed : \{bs})"
  let out = "stored_bytes(k,seed,LENGTH(seed)-(d-LENGTH(hist)),hist)"
  let general = lemma(
    "copy_dict_split",
    vars + "∀ k : Num, LENGTH(hist) < d && d <= LENGTH(hist)+LENGTH(seed) && LENGTH(hist)+k <= d && k <= n && (k < n → d <= LENGTH(hist)+k) → copy(n,d,APPEND(hist,REVERSE(seed))) == APPEND(copy(n-k,d,\{out}),REVERSE(seed))",
    seq([
      strip,
      have("\{k}+((n : Num)-k) == n",@int.asm_arith_tac),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm(k),tm("(n : Num)-k"),tm(d),tm("APPEND(\{h},REVERSE(\{seed}))")]),split)),
      arw([]),
      @tactics.disch_then(t=>@tactics.subst1_tac(t)),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm(k),tm(d),tm(h),tm(seed)]),prefix)),
      arw([]),
      @tactics.disch_then(t=>rw([t])),
      @class.asm_cases_tac(tm("(n : Num) == (k : Num)")),
      @tactics.first(@list.List([
        @logic.solve(arw([a("SUB_REFL"),thm("copy")])),
        seq([@tactics.match_mp_tac(inside),rw([size]),@int.asm_arith_tac]),
      ])),
    ]),
  )
  let splice = lemma(
    "copy_dict_splice",
    vars + "∀ k : Num, LENGTH(hist) < d && d <= LENGTH(hist)+LENGTH(seed) && k == (if n < d-LENGTH(hist) { n } else { d-LENGTH(hist) }) → copy(n,d,APPEND(hist,REVERSE(seed))) == APPEND(copy(n-k,d,\{out}),REVERSE(seed))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),@class.cond_cases_tac,
      strip,@tactics.match_mp_tac(general),@int.asm_arith_tac,
    ]),
    kind="theorem",
    doc="hist = REVERSE(O). Splice k = min(n,d - LENGTH(O)) bytes from S. Any remaining copy reads only O and the spliced bytes.",
  )
  let _ = lemma(
    "seed_copy_splice",
    vars + "∀ k : Num, LENGTH(hist) < d && d <= LENGTH(hist)+LENGTH(seed) && k == (if n < d-LENGTH(hist) { n } else { d-LENGTH(hist) }) → seed_copy(n,d,hist,seed) == copy(n-k,d,\{out})",
    seq([
      strip,
      @tactics.mp_tac(@bool.ispecl(@list.List(["(n : Num)",d,h,seed,k].map(tm)),splice)),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        arw([]),@tactics.disch_then(t=>rw([thm("seed_copy"),t]+project)),
      ])),
    ]),
  )
}
