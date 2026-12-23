// The queue occupies two adjacent 576-word regions. Node indices are in
// words in the proof and byte offsets in the binary. A proposed parent
// pointer can be unaligned, so its checked lookup uses a byte slice.

///|
let merge_base = "(queue : Word[32])"

///|
let merge_lens = "(lens : Word[32])"

///|
let merge_n = "(leaves : Num)"

///|
let merge_size = "(size : Num)"

///|
let merge_root = "(2*\{merge_n}-2)"

///|
let merge_req = "1 <= \{merge_n} && leaves <= \{merge_size} && size <= 286 && val(\{merge_base})+4608 <= 4294967296 && val(\{merge_lens})+4*size <= 4294967296"

///|
let merge_args : Array[String] = ["queue","leaves","lens","size","heads0","weights0"]

///|
fn merge_regions(q : String,w : String) -> String {
  stars(["arr(val(\{merge_base}),\{q})","arr(val(\{merge_lens}),\{w})"],frame)
}

///|
let merge_words : String = merge_regions(fast_slots,leaf_weights)

///|
let merge_fact = "\{merge_req} && LENGTH(\{fast_slots}) == 1152 && LENGTH(\{leaf_weights}) == size"

///|
fn merge_spec() -> FunctionSpec {
  let before = merge_regions(fast_heads0,"(weights0 : \{word_list})")
  let regs = ["queue","word(4*leaves)","lens","word(size)"]
  let f = function_spec("merge_queues",merge_args,regs,9,before,zero,frame,
    requires=merge_req+" && LENGTH(heads0) == 1152 && LENGTH(weights0) == size")
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "∃ outw : Word[32], ∃ slots : \{word_list}, ∃ weights : \{word_list}, "+
    "args == \{values(["outw"])} && LENGTH(slots) == 1152 && LENGTH(weights) == \{merge_size} && \{merge_words}(h)"
  {..f,post}
}

///|
fn merge_unaligned() -> Unit raise {
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let k = "(k : Word[32])"
  let old = "(old : \{bs})"
  let base = "(a : Num)"
  let bytes = "(ys : \{bs})"
  let zs = "(zs : \{bs})"
  let state = "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "vs0 == \{v} && ls == \{lc} && star(star(pts(\{base},\{bytes}),pts(a+LENGTH(ys)+4,\{zs})),\{frame},h)"
  let before = region(stars(["pts(a,APPEND(ys,APPEND(old,zs)))"],frame))
  let focus = lemma("enc_parent_focus","∀ a : Num, ∀ ys : \{bs}, ∀ old : \{bs}, ∀ zs : \{bs}, LENGTH(old) == 4 → "+
    "pts(a,APPEND(ys,APPEND(old,zs))) == star(pts(a+LENGTH(ys),old),star(pts(a,ys),pts(a+LENGTH(ys)+4,zs)))",
    seq([strip(),arw([thm("pts_split"),thm("star_left_comm")])]))
  let rule = at("sl_load_i32",[state,k,"0","2304",old])
  let part = @basics.strip_comb(@basics.dest_imp(@kernel.concl(rule)).1).1.to_array()
  let entail = seq([gen(),rw([thm("st"),thm("star_pure_r"),@class.thm("ETA_AX")]),strip(),subst_vars(),
    @tactics.try_tac(exs([v])),@tactics.mp_tac(specialize(focus,[base,bytes,old,zs])),arw([]),@tactics.disch_tac,
    take_star(),arw([thm("star_assoc"),thm("star_pure_r"),@class.thm("ETA_AX")])])
  let _ = lemma("enc_parent_split","∀ v : List[Value], ∀ l : List[Value], ∀ a : Num, ∀ ys : \{bs}, ∀ old : \{bs}, ∀ zs : \{bs}, "+
    "∀ fp : \{rty}, ∀ k : Word[32], LENGTH(old) == 4 && val(k)+2304 == a+LENGTH(ys) → "+
    "sl_triple(st(APPEND(v,\{values(["k"])}),l,\{before}),[Load(T_i32,NONE,0,2304)],"+
    "st(APPEND(v,\{values(["deserialise_i32(old)"])}),l,\{before}))",
    seq([strip(),@tactics.match_mp_tac(thm("sl_conseq")),@tactics.exists_tac(part[0]),@tactics.exists_tac(part[2]),
      @tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([solve(seq([@tactics.match_mp_tac(rule),arw([])])),entail]))]))
  let j = "(j : Word[32])"
  let q = merge_base
  let all = "words_bytes(\{fast_slots})"
  let at_ = "(val(\{j})+2304)"
  let piece = "take(4,drop(\{at_},\{all}))"
  let view = region(stars(["arr(val(\{q}),\{fast_slots})"],frame))
  let _ = lemma("enc_parent_read","∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ slots : \{word_list}, "+
    "∀ fp : \{rty}, ∀ j : Word[32], val(queue)+4608 <= 4294967296 && LENGTH(slots) == 1152 && val(j) <= 2300 → "+
    "sl_triple(st(APPEND(v,\{values(["word_add(queue,j)"])}),l,\{view}),[Load(T_i32,NONE,0,2304)],"+
    "st(APPEND(v,\{values(["deserialise_i32(\{piece})"])}),l,\{view}))",
    seq([strip(),@tactics.mp_tac(at("enc_parent_split",[v,lc,"val(\{q})","take(\{at_},\{all})",piece,
      "drop(4,drop(\{at_},\{all}))","(fp : \{rty})","word_add(\{q},\{j})"])),
      have("\{at_} <= LENGTH(\{all}) && \{at_}+4 <= LENGTH(\{all}) && val(\{q})+val(\{j}) < 4294967296",
        seq([arw([thm("length_words_bytes")]),@int.asm_arith_tac])),@logic.split_conjs(),
      asimp([thm("arr"),thm("val_add_nowrap"),thm("bulk_join"),thm("length_take"),thm("bulk_slice_length"),@arith.thm("ADD_ASSOC")])]))
}

///|
fn merge_access() -> Unit raise {
  let w = @words.thm
  let q = merge_base
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let fr = "(fp : \{rty})"
  let mem = (ws : String)=>region(stars(["arr(val(\{q}),\{ws})"],frame))
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ slots : \{word_list}, ∀ fp : \{rty}, "
  let i = "(i : Num)"
  let general = "val(queue)+4608 <= 4294967296 && LENGTH(slots) == 1152"
  for off in [0,2304] {
    for write in [false,true] {
      if off == 2304 && !write {continue}
      let extra = if write {[as_word("data")]} else {[]}
      let key = if write {"store"} else {"load"}
      let op = if write {"Store"} else {"Load"}
      let index = if off==0 {i} else {"\{i}+576"}
      let ptr = "word_add(\{q},word(4*\{i}))"
      let entry = "APPEND(v,\{values([ptr]+extra)})"
      let stack = if write {"v"} else {"APPEND(v,\{values(["EL(i,slots)"])})"}
      let out = if write {"list_update(slots,\{index},data)"} else {fast_slots}
      let step = at("st_arr_"+key+"_offset",[v,lc,q,fast_slots,fr,as_word("word(\{i})"),"0","\{off}"]+extra)
      let _ = lemma("enc_node_\{key}_\{off}",vars+"∀ i : Num, "+(if write {"∀ data : Word[32], "} else {""})+
        general+" && i < 576 → sl_triple(st(\{entry},l,\{mem(fast_slots)}),[\{op}(T_i32,NONE,0,\{off})],st(\{stack},l,\{mem(out)}))",
        seq([strip(),@tactics.mp_tac(step),val_words_tac(),arw([@class.thm("ETA_AX")]),calc(),
          asimp([thm("enc_shl"),arith("2 < 32"),@arith.thm("ADD_CLAUSES")]),calc(),
          @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,rw([])]))]))
    }
  }
  let j = "(j : Word[32])"
  let p = merge_lens
  let width = merge_size
  let keep = mem(fast_slots)
  let st = @equal.beta_rule(at("st_arr_store_offset",[v,lc,p,leaf_weights,keep,j,"0","0",as_word("data")]))
  let store = ["word_add(lens,word_jshl(j,word(2)))","data"]
  let state = (ws : String)=>region(merge_regions(fast_slots,ws))
  let args = vars+"∀ lens : Word[32], ∀ weights : \{word_list}, "
  let _ = lemma("enc_node_width",args+"∀ j : Word[32], ∀ data : Word[32], "+
    "val(lens)+4*LENGTH(weights) <= 4294967296 && val(j) < LENGTH(weights) → "+
    "sl_triple(st(APPEND(v,\{values(store)}),l,\{state(leaf_weights)}),[Store(T_i32,NONE,0,0)],"+
    "st(v,l,\{state("list_update(weights,val(j),data)")}))",
    seq([strip(),@tactics.mp_tac(st),arw([@class.thm("ETA_AX")]+star_rules()),calc(),arw([@arith.thm("ADD_CLAUSES")]+star_rules())]))
  let fill = @equal.beta_rule(at("st_memory_fill_nonempty",[p,as_word(zero),as_word("word(4*\{width})"),v,lc,
    "words_bytes(\{leaf_weights})",keep]))
  let _ = lemma("enc_node_zero",args+"∀ size : Num, 0 < size && size <= 286 && val(lens)+4*size <= 4294967296 && LENGTH(weights) == size → "+
    "sl_triple(st(APPEND(v,\{values(["lens",zero,"word_jshl(word(size),word(2))"])}),l,\{state(leaf_weights)}),"+
    "[Memory_fill],st(v,l,\{state("REPLICATE(size,word(0))")}))",
    seq([strip(),@tactics.mp_tac(fill),asimp([thm("enc_shl"),arith("2 < 32"),thm("arr"),thm("enc_zero_heads"),
      thm("length_words_bytes"),w("word_zx"),w("VAL_WORD_0"),@class.thm("ETA_AX")]+star_rules()),
      val_words_tac(),calc(),arw(star_rules()),@tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,rw([])]))]))
}

///|
let merge_vars = "∀ queue : Word[32], ∀ leaves : Num, ∀ lens : Word[32], ∀ size : Num, ∀ fp : \{rty}, ∀ labs : List[\{sassn}], "

///|
let node_regs : Array[String] = ["queue","word(4*leaves)","lens","word(size)","v4","v5","v6","v7","v8","v9","word(4*\{merge_root})","v11","v12"]

///|
let node_data = "∃ slots : \{word_list}, ∃ weights : \{word_list}, "

///|
fn node_temporaries(lc : Array[String]) -> String {
  lc.filter(x=>x.has_prefix("v")).map(x=>"∃ \{x} : Word[32], ").join("")
}

///|
fn node_witness() -> @tactics.Tactic {
  g=>{
    for (_,a) in g.0 {
      if @logic.head_name(@kernel.concl(a)) == "star" {
        let data = [merge_base,merge_lens].map(p=>@kernel.rand(@basics.find_term(t=>
          @logic.args_of(t,"arr",2) is Some(_) && @basics.aconv(@kernel.rand(@kernel.rator(t)),tm("val(\{p})")),@kernel.concl(a))))
        return seq(data.map(t=>@tactics.exists_tac(t)))(g)
      }
    }
    raise Failure("missing queue or length table")
  }
}

///|
fn node_return() -> @tactics.Tactic raise {
  let vb : @tactics.Tactic = g=>{
    let eq = @basics.dest_conj(@basics.dest_exists(g.1).1).0
    let stack = @kernel.rand(@kernel.rator(eq))
    let value = @kernel.rand(@kernel.rand(@basics.dest_list(stack).head().unwrap()))
    seq([@tactics.exists_tac(stack),rw([]),@tactics.exists_tac(value)])(g)
  }
  seq([return_value(),vb,rw([]),node_witness(),arw([thm("enc_update_length")])])
}

///|
fn walk_parent(r : String,cond : String) -> String {
  let lc = node_regs.copy()
  lc[4] = "word(4*\{r})"
  let bound = if r=="i" {"∃ i : Num, "} else {""}
  state_lambda+"vs == NIL && ("+bound+node_data+node_temporaries(lc)+
    "(\{merge_fact}) && \{r} <= 570 && (\{cond}) && lc == \{values(lc)} && \{merge_words}(h))"
}

///|
fn merge_walk(f : FunctionSpec) -> Fragment raise {
  let w = @words.thm
  let read = @equal.conv_rule(@equal.once_depth_conv(@simp.rewr_conv(w("WORD_ADD_SYM"))),thm("enc_parent_read"))
  @logic.record("enc_parent_previous",read)
  let ops = @basics.dest_list(@kernel.rand(std_ops(f.name)[23])).to_array()
  let finish = body_post("(\{f.post})")
  let before = walk_parent("r","true")
  let after = walk_parent("i","true")
  let dec = walk_parent("i","i < r")
  let flags = seq([both([thm("wasm_bool_zero"),thm("val_uge"),thm("val_ugt"),@equal.gsym(w("VAL_EQ")),
    arith("∀ a : Num, ∀ b : Num, (a > b) == (b < a)"),arith("∀ a : Num, ∀ b : Num, (a >= b) == !(a < b)")]),
    val_words_tac(),both([])])
  let bound = seq([flags,arw([thm("enc_update_length")]),@int.asm_arith_tac])
  let join = seq([node_witness(),arw([thm("enc_update_length")])])
  let sub = seq([get_fact("enc_sub",["4*\{rank}","4"]),@tactics.pop_assum(t=>both([t])),val_words_tac(),arw([thm("enc_update_length")])])
  let down = seq([flags,sub,@int.asm_arith_tac])
  let step = seq([flags,sub,exs(["\{rank}-1"]),node_witness(),have("4*(\{rank}-1) == 4*r-4",@int.asm_arith_tac),
    arw([thm("enc_update_length")]),val_words_tac(),@int.asm_arith_tac])
  let body = fragment("std_parent_body",merge_vars+"∀ r : Num, ",finish,before,ops,finish,"CONS(\{dec},labs)",
    [bound,bound,node_return(),seq([join,bound]),join,join,node_return(),seq([join,bound]),down,join,down,@int.arith_tac,step],
    rules=["enc_node_load_0","enc_node_store_2304","enc_node_width","enc_parent_read","enc_parent_previous","enc_select"]+@logic.step_rules,
    afters=[before,walk_parent("r","val(v6) < size"),walk_parent("r","0 < r")])
  let i = "(i : Num)"
  let vals = [fast_slots,leaf_weights]+[5,6,7,8,9,11,12].map(j=>as_word("v\{j}"))
  let project = seq([strip(),arw([]),exs([i]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs(vals),arw([])])]))])
  body.ranked("std_parents","r","570",after,project,project,result=true)
}

///|
let merge_e = "(e : Num)"

///|
let merge_a = "(left : Num)"

///|
let merge_b = "(right : Num)"

///|
let merge_live = "\{merge_e} <= 570 && 571-e == \{rank}"

///|
fn queue_regs() -> Array[String] {
  let lc = node_regs.copy()
  lc[5] = "word(4*e)"
  lc[7] = "word(4*right)"
  lc[12] = "word(4*left)"
  lc
}

///|
fn pop_state(cond : String, picked? : Bool = false) -> String {
  let lc = queue_regs()
  lc[6] = "word(j)"
  if picked {lc[4] = "word(4*idx)"}
  let choice = if picked {"∃ idx : Num, idx < 571 && "} else {""}
  state_lambda+"vs == NIL && (∃ left : Num, ∃ right : Num, ∃ j : Num, "+node_data+node_temporaries(lc)+choice+
    "(\{merge_fact}) && (\{merge_live}) && left <= 571 && right <= 571 && j <= 2 && (\{cond}) && lc == \{values(lc)} && \{merge_words}(h))"
}

///|
let pop_vars : String = merge_vars+"∀ e : Num, ∀ r : Num, "

///|
fn merge_active(ops : Array[@kernel.Term]) -> Array[@kernel.Term] raise {
  let body = @basics.dest_list(@kernel.rand(ops[18])).to_array()
  @basics.dest_list(@basics.strip_comb(body[3]).1.to_array()[1]).to_array()
}

///|
fn merge_pop(f : FunctionSpec) -> Fragment raise {
  let w = @words.thm
  let ops = @basics.dest_list(@kernel.rand(merge_active(std_ops(f.name))[4])).to_array()
  let finish = body_post("(\{f.post})")
  let full = pop_state("1 <= j && j == z")
  let picked = pop_state("1 <= j && j == z",picked=true)
  let left = pop_state("1 <= j && j == z && left < leaves")
  let right = pop_state("1 <= j && j == z && right < e")
  let dec = pop_state("1 <= j && j < z")
  let done = pop_state("j == 0")
  let z = "(z : Num)"
  let flags = seq([both([thm("wasm_bool_zero"),thm("val_ule"),thm("val_ugt"),
    arith("∀ n : Num, ∀ m : Num, (n > m) == (m < n)")]),val_words_tac(),arw([thm("enc_update_length")])])
  let limit = seq([flags,@int.asm_arith_tac])
  let cursors = (s : String)=>["(left\{s} : Num)","(right\{s} : Num)"]
  let keep = seq([exs(cursors("")),node_witness(),limit])
  let choose = (s : String,from_left : Bool)=>{
    let indices = cursors(s)
    let k = if from_left {0} else {1}
    let selected = indices[k]
    indices[k] = "\{selected}+1"
    seq([exs(indices),node_witness(),exs([selected]),
      have("4*(\{selected}+1) == 4*\{selected}+4",@int.asm_arith_tac),arw([@equal.gsym(w("WORD_ADD"))]),limit])
  }
  let decreases = seq([get_fact("enc_sub",[z,"1"]),@tactics.pop_assum(t=>both([t])),
    both([@equal.gsym(w("VAL_EQ"))]),val_words_tac(),arw([])])
  let again = seq([decreases,exs(cursors("'")+["\{z}-1"]),node_witness(),limit])
  let stop = seq([decreases,exs(cursors("'")),node_witness(),limit])
  let iter = fragment("std_pop_body",pop_vars+"∀ z : Num, ",finish,full,ops,done,"CONS(\{dec},labs)",
    [@int.arith_tac,keep,limit,limit,@int.arith_tac,keep,keep,keep,@int.arith_tac,
      choose("'",true),node_return(),seq([exs(cursors("'")),node_witness(),limit]),choose("''",false),limit,limit,@int.arith_tac,again,stop],
    rules=["enc_node_load_0","enc_node_store_2304"]+@logic.step_rules,afters=[picked,full,left,right])
  let j = "(j : Num)"
  let vals = [merge_a,merge_b,j,fast_slots,leaf_weights]+[4,8,9,11].map(k=>as_word("v\{k}"))
  let project = seq([strip(),arw([]),exs([j]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs(vals),arw([])])]))])
  iter.ranked("std_pop","z","2",pop_state("1 <= j"),project,project)
}

///|
let queue_temps : Array[Int] = [4,6,8,9,11]

///|
let queue_names : Array[String] = ["e : Num","left : Num","right : Num","slots : \{word_list}","weights : \{word_list}"]+
  queue_temps.map(i=>"v\{i} : Word[32]")

///|
let queue_limits = "\{merge_fact} && \{merge_e} <= 571 && \{merge_a} <= 571 && \{merge_b} <= 571"

///|
fn queue_state(extra : String) -> String {
  state_lambda+"vs == NIL && ("+queue_names.map(x=>"∃ \{x}, ").join("")+"(\{queue_limits}) && (\{extra}) && "+
    "lc == \{values(queue_regs())} && \{merge_words}(h))"
}

///|
fn queue_iteration(f : FunctionSpec, pop : Fragment) -> Fragment raise {
  let rp = body_post("(\{f.post})")
  let ops = std_ops(f.name)
  let active = merge_active(ops)
  let q = queue_state("true")
  let dec = queue_state("571-e < r")
  let labs = "CONS(\{q},CONS(\{dec},labs))"
  let inside = labs.replace_all(old=",labs)",new=",(labs : List[\{sassn}]))")
  let args = merge_vars+"∀ r : Num, "+queue_names.map(v=>"∀ \{v}, ").join("")
  let lc = queue_regs()
  let req = queue_limits+" && 571-e == r"
  let p = join_state(lc,req,merge_words)
  let init = join_state(lc,req+" && e <= 570",merge_words)
  let start = fragment("std_merge_begin",args,rp,init,active[:4].to_owned(),pop_state("1 <= j"),labs,
    [seq([exs([merge_a,merge_b,"2",fast_slots,leaf_weights]),arw([]),@int.asm_arith_tac])])
  let bump = seq([exs(["\{merge_e}+1",merge_a,merge_b]),node_witness(),
    have("4*(\{merge_e}+1) == 4*e+4",@int.asm_arith_tac),arw([thm("enc_update_length"),@equal.gsym(@words.thm("WORD_ADD"))]),@int.asm_arith_tac])
  let end_ = fragment("std_merge_node",pop_vars,rp,pop_state("j == 0"),active[5:].to_owned(),q,labs,
    [@int.asm_arith_tac,@int.arith_tac,bump],rules=["enc_node_store_0"]+@logic.step_rules)
  let yes = start.subst([]).then_(pop.subst([("(labs : List[\{sassn}])",inside)])).then_(end_.subst([]))
  let test_ = "wasm_bool(word_ule((word(4*\{merge_e}) : Word[32]),word(4*\{merge_root})))"
  let exact = "st(NIL,\{values(lc)},(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{req}) && \{merge_words}(h))"
  let enter = seq([both([thm("st"),thm("wasm_bool_zero"),thm("val_ule")]),strip(),val_words_tac(),arw([]),@int.asm_arith_tac])
  let skip = seq([rw([thm("st")]),strip(),arw([]),exs(queue_names.map(v=>"(\{v})")),arw([])])
  let arm = guarded_if(yes,yes.skip(),exact,test_,enter,skip)
  let part = @basics.dest_list(@kernel.rand(ops[18])).to_array()
  let cut = p.replace_all(old="vs == NIL",new="vs == \{values([test_])}")
  let prefix = fragment("std_merge_test",args,rp,p,part[:3].to_owned(),cut,"CONS(\{dec},labs)",[])
  let body = prefix.subst([]).then_(arm.pre(tm(cut),seq([rw([thm("st"),@lists.thm("APPEND")]),strip(),arw([])]))).hide(queue_names)
  let rank = seq([strip(),arw([]),exs(["571-\{merge_e}"]),@tactics.thenl(@tactics.conj_tac,@list.List([
    @int.asm_arith_tac,seq([exs(queue_names.map(v=>"(\{v})")),arw([])])]))])
  body.ranked("std_merge","r","571",q,rank,rank).post(q,rw([]))
}

///|
fn prove_merge(f : FunctionSpec) -> (@kernel.Thm,Fragment) raise {
  merge_unaligned()
  merge_access()
  let w = @words.thm
  let rp = body_post("(\{f.post})")
  let ops = std_ops(f.name)
  let run = queue_iteration(f,merge_pop(f))
  let parents = merge_walk(f)
  let vars = merge_vars+"∀ heads0 : \{word_list}, ∀ weights0 : \{word_list}, "
  let initial = f.params+Array::make(9,zero)
  let ls = "REPLICATE(\{merge_size},(word(0) : Word[32]))"
  let req = merge_req+" && LENGTH(\{fast_heads0}) == 1152"
  let p = join_state(initial,req+" && LENGTH((weights0 : \{word_list})) == size",merge_regions(fast_heads0,"weights0"))
  let filled = join_state(initial,req,merge_regions(fast_heads0,ls))
  let entry = queue_state("true")
  let nonempty = seq([both([thm("wasm_bool_zero"),@equal.gsym(w("VAL_EQ"))]),val_words_tac(),@int.asm_arith_tac])
  let start = seq([get_fact("enc_shl",["1","4*\{merge_n}"]),get_fact("enc_sub",["2*(4*\{merge_n})","8"]),
    have("4*\{merge_root} == 2*(4*leaves)-8",@int.asm_arith_tac),
    exs([merge_n,"0",merge_n,fast_heads0,ls]),arw([@lists.thm("LENGTH_REPLICATE")]),calc(),arw([]),@int.asm_arith_tac])
  let init = fragment("std_merge_init",vars,rp,p,ops[:18].to_owned(),entry,"labs",
    [@int.asm_arith_tac,nonempty,start],afters=[filled],rules=["enc_node_zero"]+@logic.step_rules)
  let next = seq([exs([merge_root,fast_slots,leaf_weights]),arw([]),@int.asm_arith_tac])
  let pivot = fragment("std_merge_root",merge_vars,rp,entry,ops[19:23].to_owned(),walk_parent("i","true"),"labs",[next])
  let pre = body_pre("(\{f.pre})","(args : List[Value])",f.zeros())
  let first = init.subst([]).then_(run.subst([])) catch { e => raise Failure("merge start "+e.to_string()) }
  let setup = first.then_(pivot.subst([])) catch { e => raise Failure("merge pivot "+e.to_string()) }
  let proof = setup.then_(parents.subst([])).pre(tm(pre),seq([strip(),arw([@lists.thm("APPEND")])]))
  proposal_leaf(f,proof.subst([("(labs : List[\{sassn}])","[\{rp}]")]))
}
