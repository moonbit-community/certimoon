// The successful return preserves the transmitted prefix, identifies
// the run fields written immediately after it and gives their bit count.
// Rejection requires only the original read-only arrays and frame.

///|
let check_output : String = "LENGTH(\{stream_fields}) == \{check_nr} && enc_fields_at(\{check_ws},\{check_off},fields) && packet_legal(fields) && "+
  "(∀ p : Num, field_end(fields,p) == p+\{stream_total}) && (∀ ip : \{bs}, ∀ p : Num, write_fields(fields,ip,p) → "+
  "run_stream(LENGTH(\{repeat_ls}),\{alpha_cl},ip,p,NIL,p+total,\{repeat_ls}))"

///|
let check_success : String = "(∃ total : Num, ∃ fields : \{fast_fields_ty}, rc == word(total) && total <= 14*\{check_nr} && "+
  "(\{check_keep}) && \{check_output})"

///|
fn valid_runs_spec() -> FunctionSpec {
  let f = function_spec("validate_runs",check_vars,check_arg,11,check_mem(check_initial),zero,frame,requires=check_req)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ rc : Word[32], ∃ ws : \{word_list}, args == \{values(["rc"])} && LENGTH(ws) == 384 && "+
    "(!(rc == word(0)) → \{check_success}) && \{check_data}(h)"
  {..f,post}
}

///|
fn check_pass() -> Fragment raise {
  let ops = repeat_ops()
  let first = check_fetch(ops)
  let branch = check_kind(ops)
  let limits = check_extent(ops)
  let matched = check_inner()
  let step = check_advance(ops)
  let scan = limits.then_(matched).then_(step.subst([])).hide(check_spans)
  let pick = branch.then_(scan).hide(check_pos)
  let iter = first.subst([]).then_(pick).hide(check_basis+check_temps)
  let rank_ = "\{check_nr}-\{stream_i}"
  let project = seq([strip(),arw([]),exs([rank_]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs((check_basis+check_temps).map(v=>"(\{v})")),arw([])])]))])
  let proof = iter.ranked("check_stream","r","316",check_state("i < nr"),project,project)
  @logic.record("enc_std_run_loop",@bool.gen_all(proof.safe),kind="theorem")
  std_record_bound("std_run_loop",proof)
  proof
}

///|
fn prove_valid_runs(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let ops = std_ops(f.name)
  let w = @words.thm
  let l = @lists.thm
  let n = check_nr
  let c = check_nc
  let j = repeat_j
  let ws = check_ws
  let t = stream_total
  let vars = check_params.map(v=>"∀ \{v}, ").join("")
  let first = join_state(check_arg+Array::make(11,zero),check_req,check_mem(check_initial))
  let rp = body_post("(\{f.post})")
  let start = seq([get_fact("enc_shl",["2",c]),exs(["0","0","0","0",check_initial]),
    arw([thm("enc_run_start"),@arith.thm("ADD_CLAUSES"),@arith.thm("MULT_CLAUSES")]),calc(),arw([]),@int.asm_arith_tac])
  let init = fragment("check_init",vars,check_bad,first,ops[:6].to_owned(),check_state("i < nr"),"labs",[start])
  let success = seq([get_fact("enc_run_complete",[alpha_cl,repeat_ls,check_off,n,t,ws,repeat_x],
      tac=seq([arw([l("LENGTH_APPEND")]),@int.asm_arith_tac])),
    exs([ws]),arw([]),strip(),exs([t,stream_fields]),arw([])])
  let test_ = "(wasm_bool(\{as_word("word("+j+")")} == word(\{repeat_size})) == word(0)) == !(\{j} == \{repeat_size})"
  let finish = seq([have(test_,seq([rw([thm("wasm_bool_zero"),@equal.gsym(w("VAL_EQ"))]),val_words_tac(),arw([]),@int.asm_arith_tac])),
    @tactics.pop_assum(h=>rw([h,@equal.gsym(w("WORD_ADD"))])),
    @tactics.thenl(@class.asm_cases_tac(tm("\{j} == \{repeat_size}")),@list.List([
      seq([@tactics.undisch_then(tm("\{j} == \{repeat_size}"),a=>both([a])),arw([]),success]),
      seq([exs([ws]),arw([])]),
    ]))])
  let end_ = fragment("check_done",vars,check_bad,check_state("i == nr"),ops[7:].to_owned(),rp,"labs",[finish],rules=["enc_select"]+@logic.step_rules)
  let pass = checked_fragment("enc_std_run_loop")
  let joined = init.subst([]).then_(pass).then_(end_.subst([]))
  let pre = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let proof = joined.returns(rp,seq([strip(),exs([as_word(zero),ws]),arw([])]))
    .pre(tm(pre),seq([strip(),arw([l("APPEND")])]))
  proposal_leaf(f,proof.subst([(build_labels,"[\{rp}]")]))
}
