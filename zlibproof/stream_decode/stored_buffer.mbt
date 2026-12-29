// A stored copy cannot cross the end of the ring. Represent both
// destinations as a splice and use the source slice in both places.

///|
fn sd_splice_bytes(xs : String, i : String, k : String, b : String) -> String {
  "APPEND(take(\{i},\{xs}),APPEND(\{b},drop(\{k},drop(\{i},\{xs}))))"
}

///|
fn sd_stored_data(k : String) -> String {
  "take(\{k},drop(val(\{word("i")})+val(\{word("c0")}),(input : \{bs})))"
}

///|
fn sd_stored_window(k : String) -> String {
  sd_splice_bytes("(ring : \{bs})", "val(\{word("c60")})", k, sd_stored_data(k))
}

///|
fn sd_stored_prefix_bytes() -> Unit raise {
  let l = @lists.thm
  let x = "(x : \{bs})"
  let chunk = "(chunk : \{bs})"
  let k = "(k : Num)"
  let data = "take(\{k},drop(LENGTH(\{x}),\{chunk}))"
  let _ = lemma(
    "sd_stored_prefix_bytes",
    "∀ x : \{bs}, ∀ chunk : \{bs}, ∀ k : Num, x == take(LENGTH(x),chunk) && LENGTH(x)+k <= LENGTH(chunk) → " +
    "APPEND(x,\{data}) == take(LENGTH(APPEND(x,\{data})),chunk)",
    seq([
      gen,
      @tactics.disch_then(u => {
        let (eq, bound) = @bool.conj_pair(u)
        let join = @simp.pure_rewrite_rule(ths([@equal.sym(eq)]))(
          at("bulk_join", [chunk, "LENGTH(\{x})"]),
        )
        let more = @equal.subs(
          ths([join]),
          at("sd_take_append", [x, "drop(LENGTH(\{x}),\{chunk})", k]),
        )
        let size = @bool.mp(
          at("bulk_slice_length", [chunk, "LENGTH(\{x})", k]),
          bound,
        )
        rw([l("LENGTH_APPEND"), size, more])
      }),
    ]),
  )
}

///|
fn sd_stored_source_bytes() -> Unit raise {
  let input = "(input : \{bs})"
  let chunk = "(chunk : \{bs})"
  let x = "(x : \{bs})"
  let i = "val(\{word("i")})"
  let u = "val(\{word("c0")})"
  let n = "val(\{word("n")})"
  let k = "(k : Num)"
  let data = sd_stored_data(k)
  let size = "\{i}+\{n} <= LENGTH(\{input}) && \{chunk} == take(\{n},drop(\{i},\{input})) && \{x} == take(LENGTH(x),chunk) && \{u} == LENGTH(x) && \{u}+\{k} <= \{n}"
  sd_all(
    "sd_stored_source_bytes",
    "\{size} → LENGTH(\{data}) == \{k} && APPEND(\{x},\{data}) == take(LENGTH(APPEND(x,\{data})),chunk)",
    seq([
      gen,
      @tactics.disch_then(t => {
        let f = sd_fields(t)
        let len = sd_apply(
          at("bulk_slice_length", [input, "\{i}+\{u}", k]),
          f,
          solve=g => sd_arithmetic([f[0], f[4]], g),
        )
        let sub = @simp.pure_rewrite_rule(ths([@equal.sym(f[1])]))(
          sd_apply(at("sd_subslice", [input, i, n, u, k]), f),
        )
        let eq = @simp.pure_rewrite_rule(ths([@equal.sym(f[1])]))(
          sd_apply(at("bulk_slice_length", [input, i, n]), f),
        )
        let prefix_ = sd_apply(at("sd_stored_prefix_bytes", [x, chunk, k]), f, solve=g => {
          sd_arithmetic([f[3], f[4], eq], g)
        })
        let change = @equal.subs(ths([@equal.sym(f[3])]), prefix_)
        @tactics.accept_tac(@bool.conj(len, @equal.subs(ths([sub]), change)))
      }),
    ]),
  )
}

///|
fn sd_stored_ring_bytes() -> Unit raise {
  let p = "(p : Num)"
  let k = "(k : Num)"
  let b = "(b : \{bs})"
  let ring = "(ring : \{bs})"
  let h = "(h : \{bs})"
  let j = "(a : Num)"
  let dest = sd_splice_bytes(ring, p, k, b)
  let _ = lemma(
    "sd_stored_ring_bytes",
    "∀ ring : \{bs}, ∀ p : Num, ∀ k : Num, ∀ b : \{bs}, ∀ h : \{bs}, LENGTH(ring) == 32768 && p+k <= 32768 && LENGTH(b) == k && ring_tracks(sd_slots(ring),p,h) → " +
    "LENGTH(\{dest}) == 32768 && ring_tracks(sd_slots(\{dest}),MOD(p+k,32768),APPEND(REVERSE(b),h))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_patch_length", [ring, p, k, b], @int.asm_arith_tac),
      @tactics.thenl(@tactics.conj_tac, @list.List([arw([]), @tactics.all_tac])),
      @tactics.mp_tac(
        at("sd_stored_history", [
          "sd_slots(\{ring})",
          "sd_slots(\{dest})",
          p,
          h,
          b,
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            arw([]),
            gen,
            @tactics.disch_tac,
            rw([thm("sd_slots")]),
            @class.cond_cases_tac,
            @tactics.try_tac(
              @logic.solve(
                seq([
                  @tactics.match_mp_tac(thm("sd_patch_other")),
                  @int.asm_arith_tac,
                ]),
              ),
            ),
            @logic.have(
              "\{p} <= LENGTH(\{ring}) && !(\{j}<p) && a-p < LENGTH(\{b})",
              @int.asm_arith_tac,
            ),
            @logic.split_conjs(),
            @simp.asm_simp_tac(
              ths([@lists.thm("EL_APPEND"), thm("length_take")]),
            ),
            @tactics.repeat_tac(@class.cond_cases_tac),
            @int.asm_arith_tac,
          ]),
          arw([]),
        ]),
      ),
    ]),
  )
}

///|
fn sd_stored_dest_bytes() -> Unit raise {
  let l = @lists.thm
  let y = "(y : \{bs})"
  let b = "(b : \{bs})"
  let k = "(k : Num)"
  let c4 = "val(\{word("c4")})"
  let off = "val(\{word("off")})"
  let (pre, ys) = sd_dest_parts()
  let split = "\{off}+\{c4}"
  let dst = "(dst0 : \{bs})"
  let old = sd_dst_image(y)
  let next = sd_splice_bytes(old, split, k, b)
  sd_all(
    "sd_stored_dest_bytes",
    "\{off} <= LENGTH(\{dst}) && \{c4} == LENGTH(\{y}) && LENGTH(\{b}) == \{k} → \{sd_dst_image("APPEND(\{y},\{b})")} == \{next}",
    seq([
      strip,
      sd_fact("length_take", [dst, off], arw([])),
      @tactics.mp_tac(at("store_slice", [pre, ys])),
      arw([l("LENGTH_APPEND"), l("APPEND_ASSOC"), @arith.thm("ADD_ASSOC")]),
      strip,
      arw([]),
      rw([thm("sd_drop_twice")]),
    ]),
  )
}

///|
fn sd_transfer_stored() -> Unit raise {
  let k = sd_emit_count("stored")
  let n = "val(\{k})"
  let input = "(input : \{bs})"
  let data = sd_stored_data(n)
  let window = sd_stored_window(n)
  let pre = tm(
    sd_emit_pre("stored") +
    " && val(\{word("i")})+val(\{word("n")}) <= LENGTH(\{input}) && (chunk : \{bs}) == take(val(n),drop(val(i),input))",
  )
  let facts = sd_fields(@kernel.assume_rule(pre))
  let active = sd_fields(
    sd_apply(@bool.spec_all(thm("sd_writable_stored")), facts),
  )
  let count = active.length() - 1
  let input_facts = sd_unfold("sd_point", facts[0])
  let common = facts + active[:count].to_owned()
  let source = sd_fields(
    sd_apply(
      sd_instance("sd_stored_source_bytes", [("(k : Num)", n)]),
      common + [input_facts[6]],
    ),
  )
  let proof = sd_recover(active[count], witness => {
    let inputs = common + sd_fields(witness) + source
    let hist = "APPEND(REVERSE((out : \{bs})),REVERSE((seed : \{bs})))"
    let ring = sd_fields(
      sd_apply(
        at("sd_stored_ring_bytes", [
          "(ring : \{bs})",
          "val(\{word("c60")})",
          n,
          data,
          hist,
        ]),
        inputs,
      ),
    )
    let slots = @simp.pure_rewrite_rule(
      ths([@equal.gsym(@lists.thm("APPEND_ASSOC"))]),
    )(ring[1])
    let tracks = sd_under(
      tm(
        "ring_tracks(sd_slots(\{window}),MOD(val(\{word("c60")})+\{n},32768),APPEND(REVERSE(APPEND((out : \{bs}),\{data})),REVERSE((seed : \{bs}))))",
      ),
      [],
      seq([
        rw([
          @lists.thm("REVERSE_APPEND"),
          @equal.gsym(@lists.thm("APPEND_ASSOC")),
        ]),
        @tactics.accept_tac(slots),
      ]),
    )
    let point = sd_after_point("stored", window, inputs + [ring[0], tracks])
    @bool.conj(ring[0], point)
  })
  let result = @bool.gen_all(
    @bool.disch(pre, sd_pack(active[1:count].to_owned() + [source[0], proof])),
  )
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record("sd_transfer_stored", result, kind="theorem")
}
