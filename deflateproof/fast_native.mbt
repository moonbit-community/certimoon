// The second contract of encode_block carries the matcher witness out
// to blocks. Its frame can include the unused part of both input spans.

///|
let fast_tape0 = "(tape0 : \{word_list})"

///|
let fast_heads0 = "(heads0 : \{word_list})"

///|
fn fast_private(tape : String,slots : String) -> Array[String] {
  ["arr(val(\{block_tape_ptr}),\{tape})","arr(val(\{block_heads_ptr}),\{slots})"]
}

///|
fn fast_space(tape : String,slots : String) -> String {
  "LENGTH(\{tape}) == 32768 && LENGTH(\{slots}) == 16384"
}

///|
let fast_args : Array[String] = ["hp","hist","src","xs","dst","buf","work","stop","wire","carry","rembits",
  "tape0","heads0","m0","m1","m4","m5","zfact"]

///|
let fast_block_result = "(if \{block_room} { word(\{block_charge}) } else { \{full} })"

///|
fn fast_block_spec() -> FunctionSpec {
  let before = stars(controls(block_old)+fast_spans+[output(wire_bytes)]+fast_private(fast_tape0,fast_heads0),frame)
  let req = "(zfact : Bool) && \{block_stable} && \{fast_bounds} && val(\{wp})+196672 <= 4294967296 && \{fast_space(fast_tape0,fast_heads0)}"
  let f = function_spec("fast_encode_block",fast_args,block_initial()[:9].to_owned(),28,before,zero,frame,requires=req)
  let changed = ["word_add(m0,word(\{chunk}))","word_add(m1,word(\{block_charge}))","word(y)","word(s)",
    "word(LENGTH(\{fast_ts}))","wasm_bool(\{fast_choice})"]
  let keep = (p : String,ws : Array[String])=>stars(controls(ws)+fast_spans+[output(p)]+fast_private(workspace_tape,fast_slots),frame)
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ ts : \{token_list}, ∃ tape : \{word_list}, ∃ slots : \{word_list}, ∃ next : \{bs}, ∃ y : Num, ∃ s : Num, "+
    "args == \{values([fast_block_result])} && (zfact : Bool) && \{hand_scan} && \{fast_space(workspace_tape,fast_slots)} && "+
    "(if \{block_room} { \{fast_plan} && \{keep(packet_next,changed)}(h) } else { \{keep(wire_bytes,block_old)}(h) })"
  {..f,post}
}

///|
fn fast_native(f : FunctionSpec,i : Int) -> FunctionSpec raise {
  let g = attach({..f,name:f.native_name()})
  {..g,name:f.name,ordinal:i}
}

///|
fn fast_block_native(f : FunctionSpec) -> Fragment raise {
  let q = body_post("(\{f.post})")
  let p = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let extra = region("(h : \{heap}) => (zfact : Bool) && \{frame}(h)")
  let norm = [@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")]
  let proof = checked_fragment("enc_encode_block_fast").subst([
    (fast_pool,fast_tape0),(fast_slots,fast_heads0),("(fp : \{rty})",extra),
    ("(labs : List[\{sassn}])","[\{q}]"),
  ])
  let entry = seq([rw(norm),strip(),arw([@lists.thm("APPEND")]+star_rules())])
  let values = [fast_ts,"APPEND(MAP(enc_token_word,\{fast_ts}),\{fast_pool})",fast_slots]
  let close = (tail : Array[String])=>seq([exs(values+tail),both(star_rules()),
    arw([@lists.thm("LENGTH_APPEND"),@lists.thm("LENGTH_MAP")])])
  let exit = @tactics.thenl(seq([rw(norm),strip()]),@list.List([close([nil,"0","0"]),close([packet_next,packet_y,packet_s])]))
  proof.pre(tm(p),entry).returns(q,exit).post(q,exit).subst([("(G : \{@logic.specs_ty})","\{f.scope}_spec(\{inst})")])
}

///|
fn prove_fast_native(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  let proof = fast_block_native(f)
  let named = lemma("enc_"+f.name+"_body",f.body(),
    seq([gen(),@simp.pure_rewrite_tac(ths([thm(f.code())])),@logic.beta_goal(),@tactics.accept_tac(proof.safe)]))
  let run = block_uniform_bound(proof)
  let args = @basics.strip_comb(@kernel.concl(@bool.spec_all(named))).1.to_array()
  let term = @basics.strip_comb(@kernel.concl(run.term)).1.to_array()
  term[3] = args[5]
  let exact = @basics.list_mk_icomb("sl_term",@list.List(term))
  (named,{..run,term:@kernel.eq_mp(@equal.sym(beta()(exact)),run.term)})
}

///|
/// A per-block bound is useful also under an existential block witness.
/// Majorize it only under the actual body precondition, retaining the
/// sharper (two span lengths) bound on enc_encode_block_fast itself.
fn block_uniform_bound(proof : Fragment) -> Fragment raise {
  let mono = thm("enc_uniform_cost")
  let args = @basics.strip_comb(@kernel.concl(proof.term)).1.to_array()
  let upper = tm("1000000000000")
  let rule = @bool.ispecl(@list.List(args+[upper]),mono)
  let le = @tactics.prove(@basics.dest_imp(@kernel.concl(rule)).0,
    seq([@logic.beta_goal(),strip(),@int.asm_arith_tac]))
  {..proof,term:@bool.mp(@bool.mp(rule,le),proof.term)}
}

///|
fn uniform_cost_rule() -> Unit raise {
  let _ = lemma("enc_uniform_cost",module_vars+"∀ p : \{sassn}, ∀ ops : List[B_e], ∀ i : Num, ∀ j : Num, "+
    "(\{state_all}p(vs,lc,gs,ms,h) → i <= j) → sl_term(fs,tabs,inst,p,ops,i) → sl_term(fs,tabs,inst,p,ops,j)",
    seq([rw([thm("sl_term")]),gen(),@tactics.disch_tac,@tactics.disch_tac,gen(),@tactics.disch_tac,
      @tactics.match_mp_tac(thm("bounded_mono")),exs(["(i : Num)"]),
      @tactics.thenl(@tactics.conj_tac,@list.List([
        seq([@tactics.pop_assum(t=>@tactics.mp_tac(t)),rw(["keep","lift","star"].map(thm)),
          strip(),@meson.asm_meson_tac(ths([]))]),
        seq([@tactics.first_assum(t=>@tactics.match_mp_tac(t)),exs(["(fr : \{hprop})"]),arw([])]),
      ]))]))
}
