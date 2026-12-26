// Relate the totals accumulated during this call to the command which
// is currently in progress. The state argument includes the phase saved
// from local 10. The historical input and output can span earlier calls.

///|
fn sd_loop_account() -> Unit raise {
  let v = "(v : StreamDecState)"
  let t = "(t : StreamDecState)"
  let s = "(state : \{bs})"
  let seed = "(seed : \{bs})"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let vars = "∀ state : \{bs}, ∀ v : StreamDecState, ∀ seed : \{bs}, ∀ c : \{bs}, ∀ out : \{bs}, "
  let pass = "sd_account(\{s},\{v},\{x},\{y},\{t},\{seed},\{c},\{out})"
  def(
    "sd_account",
    "\{pass} == (dec_update(v,x,y,t) && sd_residual(state,t,seed,c,out) && sd_at(state,0) == LENGTH(x) && sd_at(state,4) == LENGTH(y))",
  )
  let _ = lemma(
    "sd_account_start",
    vars +
    "sd_residual(state,v,seed,c,out) && sd_at(state,0) == 0 && sd_at(state,4) == 0 → sd_account(state,v,NIL,NIL,v,seed,c,out)",
    seq([
      strip,
      arw([thm("sd_account"), @lists.thm("LENGTH")]),
      @tactics.match_mp_tac(at("sd_update_empty", [v, "LENGTH(\{c})"])),
      @tactics.undisch_tac(tm("sd_residual(\{s},\{v},\{seed},\{c},\{out})")),
      rw([thm("sd_residual")]),
      strip,
      arw([]),
    ]),
  )
  let eof = word("eof")
  let cleared = "sd_write(\{sd_cleared(s)},20,\{eof})"
  let _ = lemma(
    "sd_account_resume",
    vars +
    "∀ eof : Word[32], 40960 <= LENGTH(state) && sd_residual(state,v,seed,c,out) → sd_account(\{cleared},v,NIL,NIL,v,seed,c,out)",
    seq([
      strip,
      sd_fact("sd_resumed_entry", [s, v, seed, c, out, eof], arw([])),
      @tactics.match_mp_tac(thm("sd_account_start")),
      arw([]),
    ]),
    kind="theorem",
  )
  let tail = "(tail : \{bs})"
  let ys = "(ys : \{bs})"
  let init = "APPEND(sd_initial,\{tail})"
  let updated = sd_dict_written().replace_all(old=sd_xs, new=sd_cleared(init))
  let image = "sd_write(sd_write(\{updated},20,\{eof}),12,word(2))"
  let fresh = "sd_seed_view(sd_seed_scratch(\{tail},\{ys}),\{ys},\{eof})"
  let _ = lemma(
    "sd_dictionary_phase",
    "∀ tail : \{bs}, ∀ ys : \{bs}, ∀ eof : Word[32], 40704 <= LENGTH(tail) && LENGTH(ys) < 2147483648 → \{image} == \{fresh}",
    seq([
      strip,
      @simp.asm_simp_tac(
        ths([
          thm("sd_start_zero_0"),
          thm("sd_start_zero_4"),
          thm("sd_dictionary_image"),
        ]),
      ),
      sd_fact("sd_dict_span", [ys], arw([])),
      sd_fact("sd_dict_count", [ys], arw([])),
      arw([
        thm("sd_seed_view"),
        thm("sd_start_zero_0"),
        thm("sd_start_zero_4"),
        thm("sd_seed_mask"),
      ]),
    ]),
  )
  for copy in [false, true] {
    let data = if copy { ys } else { "(NIL : " + bs + ")" }
    let state = if copy {
      image
    } else {
      "sd_write(sd_write(\{sd_cleared(init)},20,\{eof}),12,word(2))"
    }
    let more = if copy { "∀ ys : \{bs}, " } else { "" }
    let room = if copy { " && LENGTH(ys) < 2147483648" } else { "" }
    let _ = lemma(
      if copy {
        "sd_account_seeded"
      } else {
        "sd_account_empty"
      },
      "∀ tail : \{bs}, " +
      more +
      "∀ eof : Word[32], 40704 <= LENGTH(tail)\{room} → " +
      "sd_account(\{state},dec_start(\{data}),NIL,NIL,dec_start(\{data}),\{data},NIL,NIL)",
      seq([
        strip,
        sd_fact("sd_seeded_start", [tail, data, eof], arw([])),
        @tactics.match_mp_tac(thm("sd_account_start")),
        @simp.asm_simp_tac(
          ths([
            if copy {
              thm("sd_dictionary_phase")
            } else {
              @equal.gsym(thm("sd_absent_dictionary"))
            },
          ]),
        ),
      ]),
      kind="theorem",
    )
  }
  let a = "(a : \{bs})"
  let b = "(b : \{bs})"
  let q = "(q : Num)"
  let width = "(width : Num)"
  let next = "(next : \{bs})"
  let cs = "APPEND(\{c},\{a})"
  let os = "APPEND(\{out},\{b})"
  let args = [t, c, out, a, b, q, width]
  let checkpoint = "sd_checkpoint(\{args.join(",")})"
  let body = vars + "∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, "
  let _ = lemma(
    "sd_account_extend",
    body +
    "∀ a : \{bs}, ∀ b : \{bs}, ∀ q : Num, ∀ width : Num, ∀ next : \{bs}, ∀ h : \{bs}, ∀ part : \{bs}, ∀ p : Num, ∀ phase : Phase, " +
    "\{pass} && dec_demand(t,a,b) && q+width == 8*LENGTH(\{cs}) && width < 8 && " +
    "sd_boundary(\{checkpoint},seed,sd_at(next,44),\{cs},\{os},h,p,phase) && \{os} == APPEND(h,part) && " +
    "sd_command(next,seed,\{cs},h,part,p,q,phase) && sd_history(next,seed,\{os}) && " +
    "sd_at(next,40) == MOD(LENGTH(\{os}),4294967296) && sd_at(next,48) == le_bits(\{cs},q,width) && sd_at(next,52) == width && " +
    "sd_at(next,0) == sd_at(state,0)+LENGTH(a) && sd_at(next,4) == sd_at(state,4)+LENGTH(b) → " +
    "sd_account(next,v,APPEND(x,a),APPEND(y,b),\{checkpoint},seed,\{cs},\{os})",
    seq([
      rw([thm("sd_account")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.undisch_tac(tm("sd_residual(\{s},\{t},\{seed},\{c},\{out})")),
      @tactics.disch_then(hyp => {
        @tactics.assume_tac(
          @simp.pure_once_rewrite_rule(ths([thm("sd_residual")]))(hyp),
        )
      }),
      @logic.split_conjs(),
      sd_fact(
        "sd_checkpoint_residual",
        args +
        [
          next,
          seed,
          "(h : \{bs})",
          "(part : \{bs})",
          "(p : Num)",
          "(phase : Phase)",
        ],
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first_assum(u => @tactics.accept_tac(u)),
        ]),
      ),
      sd_fact("sd_update_compose", [v, x, y, t, a, b, checkpoint], arw([])),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
      ),
      arw([@lists.thm("LENGTH_APPEND")]),
    ]),
    kind="theorem",
  )
}
