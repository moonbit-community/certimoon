// The lookup tables are private. Only the replay witness, count and
// fixed price pass from this function to the dynamic block proposal.

///|
fn std_scan_regs() -> Array[String] {
  let regs = block_initial()
  regs[6] = "word(2)"
  regs
}

///|
fn std_scan_result(core? : Bool = false) -> String {
  let tape = tape_mem(fast_ts,fast_pool).replace_all(old=fast_tp,new=block_tape_ptr)
  let keep = if core {[]} else {controls(block_old)+[output(wire_bytes)]}
  let mem = stars(keep+fast_spans+[tape,"arr(val(\{block_heads_ptr}),\{fast_slots})",std_link_mem(std_links),
    cell("work",327744,"word(enc_price(ts))")],frame)
  state_lambda+"∃ ts : \{token_list}, ∃ pool : \{word_list}, ∃ slots : \{word_list}, ∃ links : \{word_list}, "+
    "vs == \{values(["word(LENGTH(\{fast_ts}))"])} && \{hand_scan} && "+
    "LENGTH(\{fast_ts})+LENGTH(\{fast_pool}) == 32768 && LENGTH(\{fast_slots}) == 16384 && LENGTH(\{std_links}) == 32768 && \{mem}(h)"
}

///|
fn std_scan_spec() -> FunctionSpec {
  let before = stars([cell("work",327744,"saved"),std_link_mem(std_links0)],block_start_mem())
    .replace_all(old=fast_pool,new=fast_tape0).replace_all(old=fast_slots,new=fast_heads0)
  let req = "(zfact : Bool) && \{block_stable} && \{fast_bounds} && val(\{wp})+360512 <= 4294967296 && "+
    "\{fast_space(fast_tape0,fast_heads0)} && LENGTH(\{std_links0}) == 32768"
  let f = function_spec("standard_scan",fast_args+["links0","saved"],block_initial()[:4].to_owned()+[wp],25,before,zero,frame,requires=req)
  let post = std_scan_result().replace_all(old=state_lambda,new="(vs : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (zfact : Bool) && (")+")"
  {..f,post}
}

///|
let chain_vars : String = fast_span_vars+"∀ work : Word[32], ∀ saved : Word[32], ∀ slots : \{word_list}, "+
  "∀ pool : \{word_list}, ∀ data : \{bs}, ∀ labs : List[\{sassn}], ∀ fp : \{rty}, "

///|
let chain_workspace = "val(\{wp})+360512 <= 4294967296"

///|
fn chain_local() -> Array[String] {
  let lc = block_initial()[:4].to_owned()+[wp]+Array::make(25,zero)
  lc[23] = std_link_ptr
  lc[24] = block_tape_ptr
  lc[28] = block_heads_ptr
  lc
}

///|
fn chain_tools() -> Array[(String,String)] {
  [(chain_ptr,as_word(std_link_ptr)),(fast_tp,as_word(block_tape_ptr)),(fast_heads,as_word(block_heads_ptr))]
}

///|
fn chain_workspace_mem(heads : String,words : String) -> String {
  stars(fast_spans+["arr(val(\{block_heads_ptr}),\{heads})","pts(val(\{std_link_ptr}),\{chain_data})",
    "arr(val(\{block_tape_ptr}),\{words})",cell("work",327744,"saved")],frame)
}

///|
fn chain_finish() -> Fragment raise {
  let lc = chain_local()
  lc[5] = "word(\{chunk})"
  lc[25] = "v25"
  lc[14] = candidate_price
  lc[15] = "word(LENGTH(\{fast_ts}))"
  for j in chain_tape_temps {lc[j]="v\{j}"}
  let mem = stars([cell("work",327744,"saved")],stars(fast_spans+[
    "arr(val(\{block_heads_ptr}),\{fast_slots})","pts(val(\{std_link_ptr}),\{chain_data})",
    "arr(val(\{block_tape_ptr}),\{candidate_tape})"],frame))
  let req = "\{chain_workspace} && \{hand_scan} && LENGTH(\{fast_ts})+LENGTH(\{fast_pool}) == 32768 && "+
    "LENGTH(\{fast_slots}) == 16384 && LENGTH(\{chain_data}) == 131072"
  let hidden = ["ts : \{token_list}","pool : \{word_list}"]+chain_tape_temps.map(j=>"v\{j} : Word[32]")
  let vars = chain_vars+"∀ v25 : Word[32], ∀ ts : \{token_list}, "+chain_tape_temps.map(j=>"∀ v\{j} : Word[32], ").join("")
  let done = seq([get_fact("crc_pack_dirty",["32768",chain_data]),
    exs([fast_ts,fast_pool,fast_slots,"(ys : \{word_list})"]),take_star(),both([thm("arr")]+star_rules()),arw([])])
  let result = std_scan_result(core=true)
  fragment("chain_save",vars,result,join_state(lc,req,mem),chain_ops()[21:].to_owned(),result,"labs",[done],rules=store_rules).hide(hidden)
}

///|
fn chain_run() -> Fragment raise {
  let lc = chain_local()
  let temps = [5,9,10,11,25]
  for j in temps {lc[j]="v\{j}"}
  let vars = chain_vars+temps.map(j=>"∀ v\{j} : Word[32], ").join("")
  let req = "\{fast_bounds} && \{chain_workspace} && LENGTH(\{fast_pool}) == 32768 && LENGTH(\{fast_slots}) == 16384 && LENGTH(\{chain_data}) == 131072"
  let mem = chain_workspace_mem(fast_slots,fast_pool)
  let pre = join_state(lc,req,mem)
  lc[5] = zero
  lc[14] = "word(10)"
  let ready = join_state(lc,req,mem)
  let rp = std_scan_result(core=true)
  let init = fragment("chain_price_init",vars,rp,pre,chain_ops()[16:20].to_owned(),ready,"labs",[arw([])])
  let keep = region("(h : \{heap}) => (\{chain_workspace} && LENGTH(\{fast_slots}) == 16384) && "+
    stars(["arr(val(\{block_heads_ptr}),\{fast_slots})",cell("work",327744,"saved")],frame)+"(h)")
  let main = checked_fragment("enc_chain_tokenize").subst(only_registers(lc)+chain_tools()+[
    ("(rp : \{sassn})",rp),("(fp : \{rty})",keep)])
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let enter = seq([rw(norm),strip(),get_fact("enc_dest",[wp,"64"]),get_fact("enc_dest",[wp,"196672"]),
    arw([]),exs(["0","(NIL : \{token_list})",fast_pool]+chain_tape_temps.map(j=>as_word(lc[j]))),take_star(),
    arw([thm("enc_scan_init"),thm("enc_price_nil"),@lists.thm("MAP"),@lists.thm("APPEND"),
      @lists.thm("LENGTH"),@arith.thm("ADD_CLAUSES")]+star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let exit = seq([rw(norm),strip(),@logic.subst_only("i"),
    exs([fast_ts,fast_pool]+chain_tape_temps.map(j=>as_word("t\{j}"))),both(star_rules()),arw([])])
  let tail = chain_finish().pre(@logic.triple_l_terms(@kernel.concl(main.safe)).2,exit)
  init.then_(main.pre(tm(ready),enter)).then_(tail)
    .hide(["slots : \{word_list}","data : \{bs}"]+temps.map(j=>"v\{j} : Word[32]"))
}

///|
fn std_scan_code() -> Fragment raise {
  let regs = block_initial()[:4].to_owned()+[wp]+Array::make(25,zero)
  let req = "\{fast_bounds} && \{chain_workspace} && LENGTH(\{fast_pool}) == 32768 && LENGTH(\{fast_slots}) == 16384 && LENGTH(\{chain_data}) == 131072"
  let before = join_state(regs,req,chain_workspace_mem(fast_slots,fast_pool))
  let zeroes = "REPLICATE(16384,(word(0) : Word[32]))"
  let ready = join_state(chain_local(),req,chain_workspace_mem(zeroes,fast_pool))
  let rp = std_scan_result(core=true)
  let clear = seq([get_fact("enc_dest",[wp,"131136"]),arw([]),@int.asm_arith_tac])
  let init = fragment("chain_clear",chain_vars,rp,before,chain_ops()[:15].to_owned(),ready,"labs",
    [clear,rw([tape_address()])],rules=["enc_clear_heads"]+store_rules)
  let keep = region("(h : \{heap}) => (\{chain_workspace} && LENGTH(\{fast_pool}) == 32768) && "+
    stars(["arr(val(\{block_tape_ptr}),\{fast_pool})",cell("work",327744,"saved")],frame)+"(h)")
  let seed = checked_fragment("enc_chain_seed").subst(only_registers(chain_local())+chain_tools()+[
    ("(rp : \{sassn})",rp),("(fp : \{rty})",keep)])
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let begin = seq([rw(norm),strip(),get_fact("enc_dest",[wp,"131136"]),get_fact("enc_dest",[wp,"196672"]),
    arw([]),exs(["0",zeroes,chain_data]+chain_seed_temps.map(_=>as_word(zero))),take_star(),
    arw([@lists.thm("LENGTH_REPLICATE")]+star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let hand = seq([rw(norm),strip(),exs([fast_slots,chain_data,as_word("word(\{scan_i})")]+chain_seed_temps.map(j=>as_word("t\{j}"))),
    both(star_rules()),arw([])])
  let run = chain_run().pre(@logic.triple_l_terms(@kernel.concl(seed.safe)).2,hand)
  init.then_(seed.pre(tm(ready),begin)).then_(run)
}

///|
fn prove_std_scan(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let q = body_post("(\{f.post})")
  let p = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let extra = region("(h : \{heap}) => (zfact : Bool) && "+stars(controls(block_old)+[output(wire_bytes)],frame)+"(h)")
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let proof = std_scan_code().subst([
    (chain_data,"words_bytes(\{std_links0})"),(fast_pool,fast_tape0),(fast_slots,fast_heads0),("(fp : \{rty})",extra),
    ("(labs : List[\{sassn}])","[\{q}]"),
  ])
  let entry = seq([rw(norm),strip(),both([thm("arr")]+star_rules()),arw([@lists.thm("APPEND"),thm("length_words_bytes")]+star_rules()),strip(),arw([]),@int.asm_arith_tac])
  let finish = seq([rw(norm),strip(),arw([]),exs([fast_ts,fast_pool,fast_slots,std_links]),both(star_rules()),arw([])])
  let body = proof.pre(tm(p),entry).returns(q,finish).post(q,finish).subst([("(G : \{@logic.specs_ty})","\{f.scope}_spec(\{inst})")])
  std_leaf(f,body)
}

///|
fn std_leaf(f : FunctionSpec,body : Fragment) -> (@kernel.Thm,Fragment) raise {
  let named = link_body(f,body.safe)
  let args = @basics.strip_comb(@kernel.concl(@bool.spec_all(named))).1.to_array()
  let term = @basics.strip_comb(@kernel.concl(body.term)).1.to_array()
  term[3] = args[5]
  let exact = @basics.list_mk_icomb("sl_term",@list.List(term))
  (named,{..body,term:@kernel.eq_mp(@equal.sym(beta()(exact)),body.term)})
}
