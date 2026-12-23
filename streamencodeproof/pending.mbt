// The machine starts writing each new block at pending[0]. Prefixing
// its local output by previously delivered bytes recovers the ordinary
// encoder's plan, without storing that prefix in the state.

///|
fn pending_rules() -> Unit raise {
  let app = @equal.gsym(@lists.thm("APPEND_ASSOC"))
  let bytes = (names : Array[String])=>names.map(v=>"∀ \{v} : \{bs}, ").join("")
  let pad = "∀ stop : Bool, ∀ y : Num, ∀ s : Num, "
  let header = "(head : \{bs})"
  let exists = (s : String)=>@tactics.exists_tac(tm(s))
  let _ = lemma("se_packet_append",bytes(["head","wire","next"])+pad+
    "∀ n : Num, ∀ x : Num, enc_packet(wire,n,x,stop,next,y,s) → "+
    "enc_packet(APPEND(head,wire),n,x,stop,APPEND(head,next),y,s)",
    seq([gen,rw([thm("enc_packet"),thm("enc_pending")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      exists("APPEND(\{header},(p : \{bs}))"),exists("(c : Num)"),exists("(r : Num)"),
      @class.asm_cases_tac(tm("(stop : Bool) && !((r : Num) == 0)")),arw([app])]))
  let vars = bytes(["head","hist","xs","wire","next"])+pad+"∀ carry : Num, ∀ rembits : Num, "
  let offer = (tag : String,rate : String,pre : String,out : String)=>
    "\{tag}plan(hist,xs,\{pre},carry,rembits,stop,\{rate},\{out},y,s)"
  let append = (tag : String,rate : String)=>offer(tag,rate,"wire","next")+" → "+
    offer(tag,rate,"APPEND(head,wire)","APPEND(head,next)")
  let packet = seq([@tactics.match_mp_tac(thm("se_packet_append")),arw([])])
  let branch = tm("fast_use_fixed((rembits : Num),LENGTH((xs : \{bs})),enc_price((ts : List[FixedToken])))")
  let _ = lemma("se_plan_append",vars+"∀ ts : List[FixedToken], "+append("enc_","ts"),
    @tactics.thenl(seq([gen,@class.asm_cases_tac(branch),arw([thm("enc_plan")]),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t))]),@list.List([
      seq([arw([]),packet]),arw([@equal.gsym(thm("enc_pad_front")),app]),
    ])),kind="theorem")
  let _ = lemma("se_std_plan_append",vars+"∀ rate : Num, "+append("enc_std_","rate"),
    @tactics.thenl(seq([gen,rw([thm("enc_std_plan")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t))]),
      @list.List([
        seq([@tactics.disj1_tac,exists("(ts : List[FixedToken])"),arw([]),
          @tactics.match_mp_tac(thm("se_plan_append")),arw([])]),
        seq([@tactics.disj2_tac,exists("(packed : Num)"),arw([]),packet]),
      ])),kind="theorem")
}

///|
fn halfword_rule() -> Unit raise {
  let nil = "(NIL : \{bs})"
  let k = "(k : Word[32])"
  let st = at("enc_store16_split",["(v : List[Value])","(l : List[Value])",
    "val(\{k})",nil,"(old : \{bs})",nil,"(fp : \{rty})",k,"0","0","(x : Word[32])"])
  let reduce = @simp.rewrite_rule(ths([@lists.thm("APPEND"),@lists.thm("APPEND_NIL"),
    @lists.thm("LENGTH"),@arith.thm("ADD_CLAUSES")]))
  @logic.record("se_store16",@bool.gen_all(reduce(st)))
  let lc = values(["p","j","x"])
  let cell = (v : String)=>region(["pts(val(word_add((p : Word[32]),(j : Word[32]))),\{v})"])
  let goal = "∀ p : Word[32], ∀ j : Word[32], ∀ x : Word[32], ∀ old : \{bs}, ∀ fp : \{rty}, "+
    "LENGTH(old) == 2 → sl_triple(st(NIL,\{lc},\{cell("old")}),se_write16_code,"+
    "st(NIL,\{lc},\{cell("store_le16(val(x))")}))"
  ignore(@logic.sym_prove("se_write16_body",goal,[],[],rules=@logic.step_rules+["se_store16"],kind="theorem"))
}
