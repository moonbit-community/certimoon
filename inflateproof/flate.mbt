// The raw ABI publishes the consumed byte count only on success.
// The second metadata word always belongs to the caller.

///|
let stream : String = "zraw((input : \{bs}),LENGTH((buf : \{bs})),val((nw : Word[32])),32768,0)"

///|
let flate_ret : String = "zmember_ret(\{stream})"

///|
let flate_written : Array[String] = [
  "zdata(buf,zout(\{stream}))", "fcount(\{stream},(m0 : Word[32]))", "(m1 : Word[32])",
]

///|
let flate_facts : String = "\{limits} && zraw_fits(input,buf,nw,\{stream})"

///|
let flate_obs : String = "if val((nw : Word[32])) < 4096 { \{flate_ret} == word(4294967292) } else { zreported(spec_flate_into(input,LENGTH(buf)),\{flate_ret},zout(\{stream}),\{flate_written[1]}) }"

///|
fn flate_refinement() -> Unit raise {
  def("fcount","fcount(res,(m0 : Word[32])) == (if zkind(res) == 0 { word(zpos(res)) } else { m0 })")
  let reported = lemma(
    "flate_reported",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ nw : Word[32], ∀ m0 : Word[32], ∀ res : MemberResult, zraw_fits(input,buf,nw,res) && !(val(nw) < 4096) → zreported(raw_observe(res),zmember_ret(res),zout(res),fcount(res,m0))",
    seq([
      rw([thm("zraw_fits")]), strip(),
      rw(["raw_observe","zmember_ret","fcount"].map(thm)),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([thm("zreported")])])),
      arw([thm("zreported")]), @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "flate_output_size",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ nw : Word[32], ∀ res : MemberResult, zraw_fits(input,buf,nw,res) → LENGTH(zdata(buf,zout(res))) == LENGTH(buf)",
    seq([
      rw([thm("zraw_fits")]), strip(),
      asimp([thm("zdata"), @lists.thm("LENGTH_APPEND"), thm("zrest_length")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "flate_refinement",
    "∀ input : \{bs}, ∀ buf : \{bs}, ∀ nw : Word[32], ∀ m0 : Word[32], zraw_fits(input,buf,nw,\{stream}) → (\{flate_obs})",
    seq([
      strip(),
      @tactics.thenl(@class.cond_cases_tac,@list.List([
        seq([arw(["zraw","zmember_ret","zkind"].map(thm)),calc(),rw([])]),
        seq([
          have("4096 <= val((nw : Word[32]))", @int.asm_arith_tac),
          @tactics.mp_tac(at("zraw_refines_spec",[source,capacity,"val((nw : Word[32]))","32768","0"])),
          arw([thm("spec_flate_into"),arith("8*0 == 0")]),
          @tactics.disch_then(t => rw([@equal.gsym(t)])),
          @tactics.match_mp_tac(specialize(reported,[source,"(buf : \{bs})",as_word("nw"),as_word("m0"),stream])),
          arw([]),
        ]),
      ])),
    ]),
    kind="theorem",
  )
}

///|
pub fn cursor_mem(r : String) -> String {
  memory(["zdata(buf,zout(\{r}))","m0","m1"],frame,open_work=true,cursor=Some("word(zpos(\{r}))"))
}

///|
/// Rejoin the exposed cursor after the last load. The ABI hides the
/// contents of all 1022 scratch words, including the private cursor.
pub fn close_cursor(r : String, data : Array[String]) -> @tactics.Tactic raise {
  let rest = stars([
    "pts(val((src : Word[32])),(input : \{bs}))",
    "pts(val((dst : Word[32])),\{data[0]})",
    cell("work",0,data[1]),cell("work",4,data[2]),
  ] + headers(),frame)
  let put = at("zfront_put",[as_word("work"),rest,"(h : \{heap})",as_word("word(zpos(\{r}))")])
  seq([
    @tactics.mp_tac(put),
    @tactics.thenl(@tactics.ants_tac,@list.List([
      seq([take_star(),arw(star_rules())]),
      seq([arw(star_rules())]),
    ])),
  ])
}

///|
fn functions() -> Array[FunctionSpec] raise {
  let publish = function_spec(
    "publish",abi_vars,["work","word(LENGTH(zout(\{stream})))"],0,
    cursor_mem(stream),flate_ret,memory(flate_written,frame),
    requires="\{flate_facts} && zkind(\{stream}) == 0",ensures=flate_facts,
  )
  let specs = [
    length_spec(),publish,raw_spec(false),
    public_spec("inflate",0,flate_ret,flate_written,flate_facts),
    public_spec("dispatch",1,flate_ret,flate_written,flate_facts),
  ]
  let roles = flate_manifest.roles()
  specs.sort_by_key(f => roles[f.name].ordinal)
  specs.map(f => { ..f, scope: "flate", index: roles[f.name].index, ordinal: roles[f.name].ordinal })
}

///|
fn prove_publish(f : FunctionSpec) -> @kernel.Thm raise {
  let written = [flate_written[0],"word(zpos(\{stream}))",as_word("m1")]
  let finish = seq([
    both([thm("zraw_fits")]),@logic.split_conjs(),
    have("!(val((nw : Word[32])) < 4096)",@int.asm_arith_tac),
    arw(["fcount","zmember_ret","zmeta"].map(thm)),
    close_cursor(stream,written),
  ])
  sym_prove("flate_publish_body",f.body(),[],[finish],kind="lemma")
}

///|
pub fn raw_sign(r : String) -> @tactics.Tactic raise {
  seq([
    both([thm("wasm_bool_zero"),thm("zraw_fits")]),
    @logic.split_conjs(),
    have("LENGTH(zout(\{r})) < 2147483648",@int.asm_arith_tac),
    @tactics.mp_tac(at("zmember_sign",[r])),
    arw([]),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
  ])
}

///|
pub fn raw_success(r : String) -> @tactics.Tactic raise {
  seq([
    raw_sign(r),
    take_star(),
    arw(["zraw_meta","zmember_ret"].map(thm)+star_rules()),
  ])
}

///|
fn flate_calls(funcs : Array[FunctionSpec]) -> Array[(Int,Array[String])] raise {
  let f = pick(funcs,"dispatch")
  let args = ["(inst : Inst)"] + f.terms()
  length_calls(funcs) + [
    (pick(funcs,"raw").ordinal,args[:args.length()-1].to_owned()+["32768","0","true",args.last().unwrap()]),
    (pick(funcs,"publish").ordinal,args),
  ]
}

///|
fn flate_dispatch(
  funcs : Array[FunctionSpec],
  specs : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let f = pick(funcs,"dispatch")
  let fail = seq([raw_sign(stream),take_star(),arw([thm("zraw_meta"),thm("fcount")]+star_rules())])
  sym_prove("flate_dispatch_body",f.body(),[],[fail,raw_success(stream)],
    specs~,calls=flate_calls(funcs),rws=borrow_rules()+star_rules(),kind="lemma")
}

///|
pub fn programs(funcs : Array[FunctionSpec], wat : Array[String]) -> Array[@kernel.Term] raise {
  section("Release Wasm closure")
  funcs.mapi((i,f) => {
    let code = @wasm.code_of_wat(wat[i])
    ignore(program(f.code(), @term_syntax.print_term(code)))
    code
  })
}

///|
fn build_binary() -> Unit raise {
  check_closure()
  flate_refinement()
  let funcs = functions()
  let bodies = programs(funcs,flate_manifest.functions.map(f => f.wat))
  let specs = define_specs(funcs)
  let publish = prove_publish(pick(funcs,"publish"))
  let dispatch = flate_dispatch(funcs,specs)
  let entry = prove_export(funcs,specs)
  let plan : Dispatch = {
    calls: flate_calls(funcs),
    lengths: [0,1,2].map(k => (reg_vars[:2*k+1].to_owned(),-1)),
    arms: [{
      slot:3,value:flate_ret,facts:flate_facts,memory:raw_memory(stream),
      prepare:raw_success(stream),
    }],
  }
  let f = pick(funcs,"raw")
  let (scan,raw) = prove_leaf(f,prove_raw(bodies[f.ordinal],framed=false))
  let safety = funcs.map(f=>match f.name {
    "length" => sym_prove("flate_length_body",f.body(),[],[],kind="lemma")
    "publish" => publish
    "raw" => scan
    "inflate" => entry
    "dispatch" => dispatch
    _ => raise Failure("unexpected closure function")
  })
  let table = prove_module(funcs,safety)
  let call = prove_call(funcs,table,specs[pick(funcs,"inflate").ordinal])
  module_bounds(funcs,bodies,safety,specs,table,flate_manifest.bottom_up().map(f=>f.ordinal),{"raw":raw},plan)
  section("Whole memory and total binary correctness")
  let view : Observation = {scan:stream,result:flate_ret,written:flate_written,observation:flate_obs}
  prove_closed(view,funcs,call,any_layout=true)
}
