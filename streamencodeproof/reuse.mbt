// These are body judgements. They retain the original Specs parameter.
// Replacing a program by an equal list does not establish specs_ok for
// another module. The equality proofs include the direct call operands.

///|
fn reuse() -> Unit raise {
  let eqs = []
  for i,name in roles {
    if i == 0 || (7 <= i && i <= 23) || i >= 31 {
      let f = stream_manifest.functions[i]
      let (index,params,results,locals,edges) = @deflateproof.shared_signature(name)
      assert_eq(index,f.index)
      assert_eq(params,f.params)
      assert_eq(results,f.results)
      assert_eq(locals,f.locals)
      assert_eq(edges,f.callees)
      if i <= 23 { assert_true(edges.is_empty()) }
      let original = "enc_"+name+"_code"
      let eq = @kernel.trans(thm(code(name)),@equal.sym(thm(original)))
      eqs.push(eq)
      let bodies = match name {
        "try_dynamic" => ["try_dynamic_link"]
        "basic_block" | "encode_block" => [name+"_body","fast_"+name+"_body","std_"+name+"_body"]
        "add_cl_leaf" => ["add_cl_leaf_body","std_add_cl_leaf_body"]
        _ => [name+"_body"]
      }
      for body in bodies {
        let old = thm(if ["trim_lengths","validate_and_assign_codes","emit_dynamic_block","validate_runs","price_dynamic","prepare_header","rle_encode_lengths","cl_order_size","merge_queues","sort_leaves","count_symbols","fold","update"].contains(name) { "se_base_"+body } else { "enc_"+body })
        let next = @equal.subs(ths([@equal.sym(eq)]),old)
        assert_false(@basics.aconv(@kernel.concl(old),@kernel.concl(next)),msg=body)
        @logic.record("se_"+body,next)
      }
    }
  }
  assert_eq(eqs.length(),22)
  let mut all = eqs[eqs.length()-1]
  for i=eqs.length()-2; i>=0; i=i-1 {
    all = @bool.conj(eqs[i],all)
  }
  @logic.record("se_shared_code",all,kind="theorem",
    doc="Equal instruction lists for the 16 shared leaves, the two pointer and length helpers, and four callers including all direct call indices.")
}

///|
fn block_witness() -> Unit raise {

  for (tag,mode,price) in [("enc_","1","List[FixedToken]"),("enc_std_","2","Num")] {
    let last = "LENGTH(enc_part(xs)) == LENGTH(xs)"
    let vars = ["seed","input","lead","xs","wire","next"].map(v=>"∀ \{v} : \{bs}, ").join("")+
      "∀ carry : Num, ∀ rembits : Num, ∀ y : Num, ∀ s : Num, ∀ rate : \{price}, "
    let cond = "\{tag}stream(seed,input,lead,xs,wire,carry,rembits) && "+
      "\{tag}plan(enc_window(seed,lead),enc_part(xs),wire,carry,rembits,\{last},rate,next,y,s) && \{last}"
    let _ = lemma("se_mode_"+mode+"_payload",vars+cond+" → "+
      "stream_payload(\{mode},seed,input,next) && y == 0 && s == 0",
      seq([gen,@tactics.disch_then(t=>@tactics.mp_tac(@drule.match_mp(thm(tag+"stream_final"))(t))),
        @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        rw([thm("stream_payload")]),@tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(@list.List([@tactics.first_assum(t=>@tactics.accept_tac(t)),
          seq([@tactics.disj2_tac,@tactics.thenl(@tactics.conj_tac,@list.List([
            arw([]),seq([@tactics.match_mp_tac(thm("se_budget_witness")),arw([])]),
          ]))])])),
      ]),kind="theorem")
  }
}
