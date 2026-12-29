// A trace contains only local block results. Each leaf sees NIL as its
// output prefix and the previous full block (or the preset dictionary)
// as its history. Neither the price nor the chosen tokens are prescribed.

///|
fn blocks() -> Unit raise {
  let x = (v : String)=>"(\{v} : \{bs})"
  let num = (v : String)=>"(\{v} : Num)"
  let bytes = (vs : Array[String])=>vs.map(v=>"∀ \{v} : \{bs}, ").join("")
  let xs = x("xs")
  let lead = x("lead")
  let seed = x("seed")
  let input = x("input")
  let next = x("piece")
  let wire = x("wire")
  let c = num("c")
  let r = num("r")
  let y = num("y")
  let s = num("s")
  let last = "LENGTH(enc_part(\{xs})) == LENGTH(\{xs})"
  let win = "enc_window(\{seed},\{lead})"
  let _ = lemma("se_slide",bytes(["seed","lead","xs"])+"!(\{last}) → "+
    "enc_window(seed,APPEND(lead,enc_part(xs))) == enc_part(xs)",
    seq([gen,@tactics.disch_tac,
      have("LENGTH(enc_part(\{xs})) == 32768",seq([
        @tactics.mp_tac(@bool.conjuncts_rule(at("enc_partition",[xs])).to_array()[3]),
        @class.cond_cases_tac,@int.asm_arith_tac])),
      arw([thm("enc_window"),@lists.thm("LENGTH_APPEND"),arith("∀ n : Num, !(n+32768 == 0)"),
        arith("∀ n : Num, n+32768-32768 == n"),thm("store_slice")])]),kind="theorem")
  for (tag,mode,name,rate_ty) in [("enc_","1","se_fast","List[FixedToken]"),("enc_std_","2","se_std","Num")] {
    let plan = tag+"plan"
    let rate = "(rate : \{rate_ty})"
    let step = "\{plan}(hist,enc_part(xs),NIL,c,r,\{last},rate,piece,y,s)"
    let path = name+"_blocks"
    let args = "hist,xs,c,r,out"
    let more = "\{path}(k,enc_part(xs),enc_rest(xs),y,s,tail)"
    let eq = "\{path}(0,\{args}) == false && \{path}(SUC(k),\{args}) == "+
      "(∃ rate : \{rate_ty}, ∃ piece : \{bs}, ∃ y : Num, ∃ s : Num, \{step} && "+
      "(if \{last} { out == piece } else { ∃ tail : \{bs}, out == APPEND(piece,tail) && \{more} }))"
    let rec = @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(eq))
    @logic.record(path,rec,kind="definition")
    let pre = "\{tag}stream(seed,input,lead,xs,wire,c,r)"
    let after = "stream_payload(\{mode},seed,input,APPEND(wire,out))"
    let vars = bytes(["seed","input","lead","xs","wire","out"])+"∀ c : Num, ∀ r : Num, "
    let prefix_rule = at(if mode=="1" {"se_plan_append"} else {"se_std_plan_append"},
      [wire,win,"enc_part(\{xs})","(NIL : \{bs})",next,last,y,s,c,r,rate])
    let extended = @simp.rewrite_rule(ths([@lists.thm("APPEND_NIL")]))(prefix_rule)
    let combined = "APPEND(\{wire},\{next})"
    let ctx = [seed,input,lead,xs,wire]
    let finish = at("se_mode_"+mode+"_payload",ctx+[combined,c,r,y,s,rate])
    let slide = at(tag+"stream_next",ctx+[c,r,rate,combined,y,s])
    let later = [seed,input,"APPEND(\{lead},enc_part(\{xs}))","enc_rest(\{xs})",combined,x("tail"),y,s]
    let apply_fact = (t : @kernel.Thm)=>seq([@tactics.mp_tac(t),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        seq([@tactics.repeat_tac(@tactics.conj_tac),@tactics.first_assum(h=>@tactics.accept_tac(h))]),
        @tactics.disch_then(h=>@tactics.strip_assume_tac(h)),
      ]))])
    let _ = lemma(path+"_sound","∀ k : Num, "+vars+
      "\{pre} && \{path}(k,\{win},xs,c,r,out) → \{after}",
      @tactics.thenl(@nums.induct_tac,@list.List([
        rw([rec]),
        @tactics.thenl(seq([gen,@simp.once_rewrite_tac(ths([rec])),
          @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),apply_fact(extended),
          @tactics.first_x_assum(t=>if @logic.head_name(@kernel.concl(t))=="COND" { @tactics.mp_tac(t) } else { @tactics.no_tac }),
          @class.cond_cases_tac,@tactics.disch_then(t=>@tactics.strip_assume_tac(t))]),@list.List([
          seq([apply_fact(finish),arw([])]),
          seq([apply_fact(slide),@tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List(later.map(tm)),t))),
            @simp.asm_simp_tac(ths([thm("se_slide"),@lists.thm("APPEND_ASSOC")]))]),
        ])),
      ])),kind="theorem")
    let _ = lemma(path+"_payload","∀ k : Num, "+bytes(["seed","input","out"])+
      "\{path}(k,enc_window(seed,NIL),input,0,0,out) → stream_payload(\{mode},seed,input,out)",
      seq([gen,@tactics.mp_tac(at(path+"_sound",[num("k"),seed,input,"(NIL : \{bs})",input,"(NIL : \{bs})",x("out"),"0","0"])),
        rw([thm(tag+"stream_init"),@lists.thm("APPEND")])]),kind="theorem")
  }
}

///|
fn trace_inverse() -> Unit raise {
  let d = "Option[\{bs}]"
  let hist = "enc_window(seed,NIL)"
  def("se_trace","se_trace((mode : Num),(seed : \{bs}),(input : \{bs}),(wire : \{bs})) == "+
    "((mode == 0 && wire == spec_store_blocks(input)) || "+
    "(mode == 1 && (∃ k : Num, se_fast_blocks(k,\{hist},input,0,0,wire))) || "+
    "(mode == 2 && (∃ k : Num, se_std_blocks(k,\{hist},input,0,0,wire))))")
  let sound = lemma("se_trace_payload","∀ mode : Num, ∀ seed : \{bs}, ∀ input : \{bs}, ∀ wire : \{bs}, "+
    "se_trace(mode,seed,input,wire) → stream_payload(mode,seed,input,wire)",
    @tactics.thenl(seq([rw([thm("se_trace")]),strip]),@list.List([
      arw([thm("stream_payload")]),
      ..["se_fast","se_std"].map(tag=>seq([
        @tactics.mp_tac(at(tag+"_blocks_payload",["(k : Num)","(seed : \{bs})","(input : \{bs})","(wire : \{bs})"])),
        arw([])])),
    ])))
  let args = ["(f : Num)","(m : Num)","(d : \{d})","(cs : List[\{bs}])",
    "(caps : (Num) -> Num)","(u : (Num) -> Num)","(v : (Num) -> Num)","(wire : \{bs})"]
  let prefix = tm("(f : Num) <= 2 && (m : Num) <= 2 && (∀ j : Num, 0 < (caps : (Num) -> Num)(j)) && "+
    "se_trace(m,stream_seed(f,(d : \{d})),stream_flat((cs : List[\{bs}])),(wire : \{bs}))")
  let p = @bool.conjuncts_rule(@kernel.assume_rule(prefix)).to_array()
  let witness = @drule.match_mp(sound)(p[3])
  let rule = at("stream_chunks_inverse",args)
  let proof = @bool.mp(rule,@bool.conj(p[0],@bool.conj(p[1],@bool.conj(p[2],witness))))
  @logic.record("se_trace_roundtrip",@bool.genl(@list.List(args.map(tm)),@bool.disch(prefix,proof)),kind="theorem",
    doc="Any complete trace of local block plans satisfies the bound and suffix-parametric inverse under every positive schedule. Relating the exported call sequence to a trace is a separate obligation.")
}
