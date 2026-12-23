// The frame here is the scanner's original memory, including the entire
// destination. Restoring its command witness after header preparation
// keeps the price and the token tape tied to a single scan.

///|
let candidate_tape = "APPEND(MAP(enc_token_word,\{fast_ts}),\{fast_pool})"

///|
let candidate_price = "word(enc_price(\{fast_ts}))"

///|
let candidate_vars : Array[String] = ["ts : \{token_list}","pool : \{word_list}","slots : \{word_list}"]

///|
let candidate_scan = "\{std_count} == word(LENGTH(\{fast_ts})) && \{hand_scan} && LENGTH(ts)+LENGTH(\{fast_pool}) == 32768 && LENGTH(\{fast_slots}) == 16384"

///|
fn candidate_fields() -> Array[String] {
  offer_names(8)[1:].to_owned()+alpha_names_at(4)
}

///|
fn candidate_state() -> String {
  let regs = alpha_regs(4)
  for i,p in std_try_spec().params {regs[i] = p}
  let facts = [std_ready,candidate_scan,alpha_valid,alpha_header(alpha_words[7]),alpha_facts(4).replace_all(old=workspace_tape,new=candidate_tape)
    .replace_all(old=leaf_n,new="LENGTH(\{fast_ts})").replace_all(old="(saved : Word[32])",new=candidate_price)]
  let mem = stars(controls(block_old)+fast_spans+[output(wire_bytes)]+fast_private(candidate_tape,fast_slots)+
    alpha_arrays(alpha_words,alpha_address),frame)
  let p = join_state(regs,facts.join(" && "),mem)
  p.replace_all(old=state_lambda,new=state_lambda+(candidate_vars+candidate_fields()).map(v=>"∃ \{v}, ").join(""))
}

///|
fn offer_native(module_th : @kernel.Thm) -> Fragment raise {
  let f = std_try_spec()
  let rp = body_post("(\{f.post})")
  let p = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let keep = controls(block_old)+fast_spans+[output(wire_bytes),"arr(val(\{block_heads_ptr}),\{fast_slots})"]
  let fr = build_framed(std_ready+" && "+candidate_scan,keep)
  let original = "CONS(\{candidate_price},\{std_scratch})"
  let arg = f.params
  let proposal = checked_fragment("enc_try_proposal")
  let assigned = checked_fragment("enc_try_alphabets")
  let rule = @bool.spec_all(module_th)
  let table = @kernel.assume_rule(@basics.dest_imp(@kernel.concl(rule)).0)
  let safe = compose(proposal.safe,assigned.safe)
  let term = @logic.term_seq(@bool.mp(rule,table),proposal.safe,proposal.term,assigned.term)
  let all : Fragment = {safe,term}
  let raw = all.subst([
    (leaf_n,"LENGTH(\{fast_ts})"),(workspace_tape,candidate_tape),(std_scratch0,original),
    (as_word("saved"),as_word(candidate_price)),(as_word("v2"),as_word(arg[2])),
    (as_word("v3"),as_word(arg[3])),(as_word("v4"),as_word(arg[4])),(as_word("v5"),as_word(arg[5])),
    ("(fp : \{rty})",fr),(build_labels,"[\{rp}]"),
  ])
  let a = @basics.strip_comb(@kernel.concl(raw.term)).1.to_array()
  let rule = @bool.ispecl(@list.List(a+[tm("530000000000")]),thm("enc_uniform_cost"))
  let l = @lists.thm
  let lengths = [l("LENGTH_MAP"),l("LENGTH_APPEND"),l("LENGTH"),l("HD")]
  let expand = build_call_rules()+lengths
  let le = @tactics.prove(@basics.dest_imp(@kernel.concl(rule)).0,
    seq([@logic.beta_goal(),rw(expand),strip(),@int.asm_arith_tac]))
  let bounded : Fragment = {..raw,term:@bool.mp(@bool.mp(rule,le),raw.term)}
  let fail = seq([rw(expand),strip(),exs([as_word(zero)]),arw([]),
    exs([fast_ts,fast_pool,fast_slots,std_scratch]),take_star(),arw(lengths+star_rules())])
  let assigned_fields = candidate_fields().map(v=>"(\{v})")
  let valid = get_fact("enc_alphabets_accepted",[wp,"LENGTH(\{fast_ts})",candidate_tape,as_word(candidate_price)]+assigned_fields,
    tac=seq([arw(lengths),@int.asm_arith_tac]))
  let done = seq([rw(expand),strip(),valid,exs([fast_ts,fast_pool,fast_slots]+assigned_fields),
    take_star(),arw(lengths+star_rules())])
  let enter = seq([rw(expand),strip(),exs([fast_ts,fast_pool,fast_slots,std_scratch]),
    get_fact("enc_dest",[wp,"327744"]),take_star(),arw(lengths+[thm("arr_cons"),l("APPEND")]+star_rules()),
    strip(),arw([]),@int.asm_arith_tac])
  let checked = bounded.returns(rp,fail).post(candidate_state(),done)
  let proof = checked.hide(candidate_vars+["scratch : \{word_list}"]).pre(tm(p),enter)
  @logic.record("enc_try_candidate",@bool.gen_all(proof.safe),kind="theorem")
  @logic.record("enc_try_candidate_bound",@bool.gen_all(@bool.disch_all(proof.term)),kind="theorem")
  proof
}

///|
/// Lift the candidate and the writer together. Both reductions use
/// the same native function table as the enclosing Standard module.
fn try_candidate_link(f : FunctionSpec,lift : @kernel.Thm) -> BoundBody raise {
  let prefix = checked_fragment("enc_try_priced")
  let suffix = checked_fragment("enc_try_send")
  let first = @drule.match_mp(lift)(prefix.safe)
  let second = @drule.match_mp(lift)(suffix.safe)
  let full = compose(@equal.conv_rule(beta(),first),@equal.conv_rule(beta(),second))
  let link = lemma("enc_try_dynamic_link",f.body(),
    seq([gen(),@simp.pure_rewrite_tac(ths([thm(f.code())])),@logic.beta_goal(),@tactics.accept_tac(full)]),kind="theorem")
  let bound = (table : @kernel.Thm,ok : @kernel.Thm)=>
    @logic.term_seq(ok,first,@bool.prove_hyp(table,prefix.term),@bool.prove_hyp(table,suffix.term))
  {safe:link,bound}
}
