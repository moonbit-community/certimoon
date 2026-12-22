// The legacy result and expected-checksum word stay on the caller's side
// of the borrowed, read-only Adler slice.

///|
fn expected_spec() -> FunctionSpec {
  let mem = stars([cell("work",4,"tag")],frame)
  function_spec("expected",["work","tag","zfact"],["work"],0,
    mem,"tag",mem,requires="zfact",ensures="zfact")
}

///|
fn adler_plan(funcs : Array[FunctionSpec], finish : Bool) -> @inflateproof.Dispatch raise {
  let which = (name : String) => funcs.filter(f=>f.name==name)[0]
  let inst = "(inst : Inst)"
  if !finish {
    return {
      lengths:[],arms:[],
      calls:[(which("update").ordinal,[inst]+which("adler32_update").terms())],
    }
  }
  let args = [as_word("dst"),"(out : \{bs})","(upper : Num)","(zfact : Bool)"]
  let test_ = seq([
    rw([thm("wasm_bool_zero"),thm("zcheck"),@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]),
    calc(),rw([thm("adler32_seed_one")]),
    @class.cond_cases_tac,arw([]),
  ])
  {
    lengths:[(["word(4294967295)","word(LENGTH((out : \{bs})))"],-1),
      (["word(4294967295)","word(LENGTH((out : \{bs})))","word(adler32_seed_update(val((word(1) : Word[32])),out))"],-1)],
    calls:[
      (which("update").ordinal,[inst,as_word("word(1)"),as_word("dst"),as_word("word(0)")]+args+
        [region(stars([cell("work",4,"tag")],frame))]),
      (which("expected").ordinal,[inst,as_word("work"),as_word("tag"),"(zfact : Bool)",
        region(adler_mem)]),
    ],
    arms:[{slot:0,value:"",facts:"",memory:"",prepare:test_}],
  }
}

///|
fn prove_finish(funcs : Array[FunctionSpec], specs : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let f = funcs.filter(f=>f.name=="finish")[0]
  let plan = adler_plan(funcs,true)
  sym_prove("zlib_finish_body",f.body(),[],[plan.arms[0].prepare],
    specs~,calls=plan.calls,rws=call_rules(),rules=["zselect"]+@logic.step_rules,kind="lemma")
}
