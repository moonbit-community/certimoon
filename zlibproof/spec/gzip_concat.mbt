///|
fn gzip_concat_capacity() -> Unit raise {
  let rr = result_rules()
  let vars = "∀ n : Num, "+gz_vars+"∀ cap : Num, "
  let ok = "∀ out : \{bs}, ∀ k : Num, "
  let walk = "gzip_walk(n,NONE,input,p)"
  let limited = "gzip_walk(n,SOME(cap),input,p)"
  let ins = "(input : \{bs})"
  let pos = "(p : Num)"
  let cap = "(cap : Num)"
  let _ = lemma("gzip_prepend_success",
    "∀ prefix : \{bs}, ∀ r : DecodeResult, "+ok+"gzip_prepend(r,prefix) == Ok(out,k) → (∃ rest : \{bs}, r == Ok(rest,k) && out == APPEND(prefix,rest))",
    seq([gz_gen,gz_case("r"),rw([thm("gzip_prepend")]+rr),@meson.meson_tac(ths([]))]))
  let _ = lemma("gzip_prepend_full",
    "∀ r : DecodeResult, ∀ prefix : \{bs}, (gzip_prepend(r,prefix) == OutputFull) == (r == OutputFull)",
    seq([gz_gen,gz_case("r"),rw([thm("gzip_prepend")]+rr)]))
  let run = "∀ run : (Option[Num],Num) -> DecodeResult, ∀ len : Num, ∀ limit : Option[Num], ∀ r : DecodeResult, "
  let _ = lemma("gzip_join_success",run+ok+
    "gzip_join(r,len,limit,run) == Ok(out,k) → (∃ xs : \{bs}, ∃ j : Num, r == Ok(xs,j) && (if j == len { out == xs && k == j } else { ∃ rest : \{bs}, run(gzip_remaining(limit,LENGTH(xs)),j) == Ok(rest,k) && out == APPEND(xs,rest) }))",
    seq([gz_gen,gz_case("r"),rw([thm("gzip_join")]+rr),
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
      @class.cond_cases_tac,arw(rr),@meson.meson_tac(ths([thm("gzip_prepend_success")]))]))
  let _ = lemma("gzip_join_full",run+
    "gzip_join(r,len,limit,run) == OutputFull → r == OutputFull || (∃ xs : \{bs}, ∃ j : Num, r == Ok(xs,j) && !(j == len) && run(gzip_remaining(limit,LENGTH(xs)),j) == OutputFull)",
    seq([gz_gen,gz_case("r"),rw([thm("gzip_join")]+rr),
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
      @class.cond_cases_tac,arw([thm("gzip_prepend_full")]+rr)]))
  let xs = "(xs : \{bs})"
  let j = "(j : Num)"
  let apply = (name : String) => @tactics.disch_then(t=>
    @tactics.strip_assume_tac(@equal.beta_rule(@drule.match_mp(thm(name))(t))))
  let tail = "gzip_walk((n : Num),SOME(\{cap}-LENGTH(\{xs})),\{ins},\{j})"
  let rest = "(rest : \{bs})"
  let k = "(k : Num)"
  let _ = lemma("gzip_walk_capacity",vars+ok+"\{walk} == Ok(out,k) → \{limited} == (if LENGTH(out) <= cap { Ok(out,k) } else { OutputFull })",
    seq([@nums.induct_tac,rw([thm("gzip_walk")]+rr),gz_gen,
      apply("gzip_join_success"),
      @tactics.mp_tac(at("gzip_at_capacity",[ins,pos,cap,xs,j])),arw([]),@tactics.disch_tac,
      @class.asm_cases_tac(tm("\{j} == LENGTH(\{ins})")),
      @tactics.first_x_assum(t=> {
        guard @logic.head_name(@kernel.concl(t)) == "COND" else { return @tactics.no_tac }
        seq([@tactics.mp_tac(t),arw([thm("gzip_remaining")]),gz_strip])
      }),
      @logic.subst_vars(),
      @tactics.try_tac(@logic.solve(seq([arw([]),@class.cond_cases_tac,arw([thm("gzip_join")])]))),
      have("\{tail} == (if LENGTH(\{rest}) <= \{cap}-LENGTH(\{xs}) { Ok(\{rest},\{k}) } else { OutputFull })",
        seq([@tactics.first_assum(@tactics.match_mp_tac),arw([])])),
      arw([@lists.thm("LENGTH_APPEND")]),
      gz_split([thm("gzip_join"),thm("gzip_remaining"),thm("gzip_prepend")]),
      @int.asm_arith_tac]))
  prim("gzip_overflow_path",
    (
      $|gzip_overflow_path(0,(input : \{bs}),p,cap) == false &&
      #|gzip_overflow_path(SUC(n),input,p,cap) ==
      #| (gzip_member_witness(input,p,cap) ||
      #|  (∃ xs : List[Word[8]], ∃ j : Num, gzip_member_at(SOME(cap),input,p) == Ok(xs,j) &&
      #|   !(j == LENGTH(input)) && gzip_overflow_path(n,input,j,cap-LENGTH(xs))))
    ),doc="Zero or more successful bounded members, followed by a validated raw command crossing the remaining budget.")
  let _ = lemma("gzip_walk_full",vars+"\{limited} == OutputFull → gzip_overflow_path(n,input,p,cap)",
    seq([@nums.induct_tac,rw([thm("gzip_walk"),thm("gzip_overflow_path")]+rr),
      gz_gen,apply("gzip_join_full"),
      @tactics.first(@list.List([
        @logic.solve(seq([@tactics.disj1_tac,@tactics.match_mp_tac(thm("gzip_at_full")),arw([])])),
        seq([@tactics.disj2_tac,@tactics.exists_tac(tm(xs)),@tactics.exists_tac(tm(j)),
          arw([]),@tactics.first_assum(@tactics.match_mp_tac),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("gzip_remaining")]))),arw([])]),
      ]))]))
  let top = "∀ input : \{bs}, ∀ cap : Num, "
  let _ = lemma("gzip_concat_capacity",top+ok+
    "spec_gzip(input) == Ok(out,k) → spec_gzip_into(input,cap) == (if LENGTH(out) <= cap { Ok(out,k) } else { OutputFull })",
    seq([rw([thm("spec_gzip"),thm("spec_gzip_into")]),gz_gen,@tactics.match_accept_tac(thm("gzip_walk_capacity"))]),kind="theorem")
  let _ = lemma("gzip_concat_overflow_witness",top+
    "spec_gzip_into(input,cap) == OutputFull → gzip_overflow_path(SUC(LENGTH(input)),input,0,cap)",
    seq([rw([thm("spec_gzip_into")]),gz_gen,@tactics.match_accept_tac(thm("gzip_walk_full"))]),kind="theorem")
  let _ = lemma("gzip_concat_append",top+"∀ xs : \{bs}, ∀ j : Num, ∀ ys : \{bs}, "+
    "spec_gzip_member_into(input,cap) == Ok(xs,j) && j < LENGTH(input) && gzip_walk(LENGTH(input),SOME(cap-LENGTH(xs)),input,j) == Ok(ys,LENGTH(input)) → spec_gzip_into(input,cap) == Ok(APPEND(xs,ys),LENGTH(input))",
    seq([rw([thm("spec_gzip_member_into"),thm("spec_gzip_into"),thm("gzip_walk")]),gz_strip,
      have("!(\{j} == LENGTH(\{ins}))",@int.asm_arith_tac),
      arw([thm("gzip_join"),thm("gzip_remaining"),thm("gzip_prepend")])]),kind="theorem")
}
