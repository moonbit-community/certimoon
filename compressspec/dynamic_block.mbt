// A packet uses the same logical tokens as the matcher. Only the fields
// and their widths depend on the proposed trees. Positions are absolute,
// so a non-final packet can pass its bit carry to any following block.

///|
fn dynamic_block_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let h = "(h : \{bs})"
  let last = "(last : Bool)"
  let ll = "(ll : \{ns})"
  let dl = "(dl : \{ns})"
  let seed = "(seed : \{bs})"
  let xs = "(xs : \{bs})"
  let x = "(x : \{bs})"
  let b = "(b : Word[8])"
  let d = "(d : Num)"
  let u = "(u : FixedToken)"
  let q = "(q : Num)"
  let k = "(k : Num)"
  let z = "(z : Num)"
  let r = "(r : Num)"
  let ts = "(ts : List[FixedToken])"
  let env = dynamic_env+"∀ xs : \{bs}, "
  let state = "ZState(p,h,\{dynamic_phase})"
  let cons = ["standard_range","cursor","history","produced"].map(thm)+[l("LENGTH"),l("LENGTH_APPEND"),l("LENGTH_REVERSE")]
  let build = (i : Int,extra : Array[String]) => {
    seq([rw([thm("standard_emit")]),@tactics.disj2_tac,rw([thm("dynamic_emit")])]+
      [p,h,last,ll,dl].map(s=>@tactics.exists_tac(tm(s)))+[arw([])]+
      Array::make(i,@tactics.disj2_tac)+(if i==3 {[]} else {[@tactics.disj1_tac]})+
      extra.map(s=>@tactics.exists_tac(tm(s)))+[arw([])])
  }
  let bounds = seq([rw([thm("dynamic_match_end")]),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("dynamic_match_fields"),thm("dynamic_symbol"),thm("fixed_field"),thm("in_bits"),
      l("LENGTH"),l("LENGTH_APPEND"),l("LENGTH_REVERSE")]))),@logic.split_conjs(),@int.asm_arith_tac])
  let _ = lemma("dynamic_byte_range",env+"∀ b : Word[8], "+dynamic_trees_ok+"dynamic_symbol(input,p,ll,val(b)) && "+
    "LENGTH(CONS(b,h)) <= LENGTH(xs) → standard_range(input,seed,xs,\{state},false,"+
    "ZState(p+EL(val(b),ll),CONS(b,h),\{dynamic_phase}))",
    seq([gz_strip,rw(cons),@tactics.thenl(@tactics.conj_tac,@list.List([build(1,[b]),bounds]))]))
  let _ = lemma("dynamic_copy_range",env+"∀ x : \{bs}, ∀ d : Num, "+dynamic_trees_ok+"3 <= LENGTH(x) && LENGTH(x) <= 258 && "+
    "match_span(APPEND(seed,REVERSE(h)),x,d) && dynamic_match_fields(input,p,LENGTH(x),d,ll,dl) && "+
    "LENGTH(APPEND(REVERSE(x),h)) <= LENGTH(xs) → standard_range(input,seed,xs,\{state},false,"+
    "ZState(dynamic_match_end(p,LENGTH(x),d,ll,dl),APPEND(REVERSE(x),h),\{dynamic_phase}))",
    seq([gz_strip,rw(cons),@tactics.thenl(@tactics.conj_tac,@list.List([build(2,[x,d]),bounds]))]))
  prim("dynamic_token","dynamic_token(EmitByte(b),input,p,ll,\{dl},r) == "+
    "(dynamic_symbol(input,p,ll,val(b)) && r == p+EL(val(b),ll)) && "+
    "dynamic_token(EmitMatch(x,d),input,p,ll,dl,r) == "+
    "(dynamic_match_fields(input,p,LENGTH(x),d,ll,dl) && r == dynamic_match_end(p,LENGTH(x),d,ll,dl))",on="fixedToken")
  let _ = lemma("dynamic_token_range",env+"∀ u : FixedToken, ∀ r : Num, "+dynamic_trees_ok+
    "token_ok(u,seed,h) && dynamic_token(u,input,p,ll,dl,r) && LENGTH(token_push(u,h)) <= LENGTH(xs) → "+
    "LENGTH(h) <= LENGTH(xs) && standard_range(input,seed,xs,\{state},false,ZState(r,token_push(u,h),\{dynamic_phase}))",
    seq([gz_gen,@tactics.struct_cases_tac(@bool.spec(tm(u),@ind_types.cases("fixedToken"))),
      rw(["dynamic_token","token_ok","token_push"].map(thm)),gz_strip,
      store_simp([thm("dynamic_byte_range"),thm("dynamic_copy_range")]),bounds]))
  prim("dynamic_payload","dynamic_payload((NIL : List[FixedToken]),\{ip},\{p},\{ll},\{dl},\{z}) == (p == z) && "+
    "dynamic_payload(CONS(u,ts),input,p,ll,dl,z) == (∃ r : Num, dynamic_token(u,input,p,ll,dl,r) && dynamic_payload(ts,input,r,ll,dl,z))",on="list")
  let out = "token_replay(ts,h)"
  let prior = "(prior : \{bs})"
  let next = "token_push((h : FixedToken),\{prior})"
  let _ = lemma("dynamic_tokens_inverse","∀ ts : List[FixedToken], "+env.replace_all(old="∀ h :",new="∀ prior :")+"∀ k : Num, ∀ z : Num, ∀ q : Num, "+
    dynamic_trees_ok+"tokens_ok(ts,seed,prior) && dynamic_payload(ts,input,p,ll,dl,z) && LENGTH(token_replay(ts,prior)) <= LENGTH(xs) && "+
    "standard_path(k,input,seed,xs,ZState(z,token_replay(ts,prior),\{dynamic_phase}),q) → "+
    "LENGTH(prior) <= LENGTH(xs) && standard_path(LENGTH(ts)+k,input,seed,xs,ZState(p,prior,\{dynamic_phase}),q)",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      seq([rw([l("LENGTH"),a("ADD_CLAUSES")]+["tokens_ok","dynamic_payload","token_replay"].map(thm)),gz_strip,arw([])]),
      seq([rw([l("LENGTH"),a("ADD_CLAUSES")]+["tokens_ok","dynamic_payload","token_replay"].map(thm)),
        gz_gen,@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([ip,r,seed,next,last,ll,dl,xs,k,z,q].map(tm)),t))),
        @tactics.thenl(@tactics.ants_tac,@list.List([arw([]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t))])),
        fixed_fact("dynamic_token_range",[ip,p,seed,prior,last,ll,dl,xs,"(h : FixedToken)",r],arw([])),
        arw([thm("standard_path")]),@tactics.exists_tac(tm("ZState(\{r},\{next},Tokens(\{last},\{ll},\{dl}))")),arw([])]),
    ])),kind="theorem")
  let _ = lemma("dynamic_eob_range",env+dynamic_trees_ok+"dynamic_symbol(input,p,ll,256) && LENGTH(h) <= LENGTH(xs) → "+
    "standard_range(input,seed,xs,\{state},last,ZState(p+EL(256,ll),h,Header))",
    seq([gz_strip,rw(cons),@tactics.thenl(@tactics.conj_tac,@list.List([build(3,[]),bounds]))]))
  let n = "(n : Num)"
  let cl = "(cl : \{ns})"
  let header = "in_bits(input,p,3) && ((stream_bit(input,p) == 1) == last) && le_bits(input,p+1,2) == 2 && "+
    "dynamic_header_fields(input,p+3,n,cl,ll,dl,r) && p < r && r <= 8*LENGTH(input)"
  let _ = lemma("dynamic_header_range",env+"∀ n : Num, ∀ cl : \{ns}, ∀ r : Num, "+dynamic_trees_ok+
    header+" && LENGTH(h) <= LENGTH(xs) → standard_range(input,seed,xs,ZState(p,h,Header),false,ZState(r,h,\{dynamic_phase}))",
    seq([gz_strip,rw(cons),@tactics.thenl(@tactics.conj_tac,@list.List([build(0,[n,cl,r]),seq([arw([]),@int.asm_arith_tac])]))]))
  def("standard_continue","standard_continue(k,input,seed,xs,last,p,h,q) == "+
    "(if last { k == 0 && p == q && h == REVERSE(xs) } else { "+
    "∃ j : Num, k == SUC(j) && standard_path(j,input,seed,xs,ZState(p,h,Header),q) })")
  let _ = lemma("standard_continue_path","∀ k : Num, ∀ input : \{bs}, ∀ seed : \{bs}, ∀ xs : \{bs}, ∀ s : ZState, "+
    "∀ last : Bool, ∀ p : Num, ∀ h : \{bs}, ∀ q : Num, "+
    "standard_range(input,seed,xs,s,last,ZState(p,h,Header)) && standard_continue(k,input,seed,xs,last,p,h,q) → "+
    "standard_path(k,input,seed,xs,s,q)",
    seq([gz_gen,rw([thm("standard_continue")]),@class.cond_cases_tac,arw([]),gz_strip,@logic.subst_vars(),
      arw([thm("standard_path")]),@tactics.exists_tac(tm("ZState(\{p},\{h},Header)")),arw([])]))
  let replay = "token_replay(\{ts},\{h})"
  let _ = lemma("dynamic_block_inverse",env+"∀ n : Num, ∀ cl : \{ns}, ∀ r : Num, ∀ ts : List[FixedToken], ∀ z : Num, ∀ k : Num, ∀ q : Num, "+
    dynamic_trees_ok+header+" && tokens_ok(ts,seed,h) && dynamic_payload(ts,input,r,ll,dl,z) && dynamic_symbol(input,z,ll,256) && "+
    "LENGTH(\{out}) <= LENGTH(xs) && standard_continue(k,input,seed,xs,last,z+EL(256,ll),\{out},q) → "+
    "standard_path(SUC(LENGTH(ts)+k),input,seed,xs,ZState(p,h,Header),q)",
    seq([gz_strip,fixed_fact("dynamic_eob_range",[ip,z,seed,replay,last,ll,dl,xs],arw([])),
      fixed_fact("standard_continue_path",[k,ip,seed,xs,"ZState(\{z},\{replay},Tokens(\{last},\{ll},\{dl}))",last,"\{z}+EL(256,\{ll})",replay,q],arw([])),
      fixed_fact("dynamic_tokens_inverse",[ts,ip,r,seed,h,last,ll,dl,xs,k,z,q],arw([])),
      rw([thm("standard_path")]),@tactics.exists_tac(tm("ZState(\{r},\{h},Tokens(\{last},\{ll},\{dl}))")),arw([]),
      fixed_fact("dynamic_header_range",[ip,p,seed,h,last,ll,dl,xs,n,cl,r],arw([])),arw([])]),kind="theorem")
}
