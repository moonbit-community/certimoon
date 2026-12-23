// The common contracts are available to both modules. An extension
// restricts the stores satisfying specs_ok, so every previously proved
// body remains usable under the larger set of specifications.

///|
fn std_inheritance(parent : String, child : String) -> (@kernel.Thm,@kernel.Thm) raise {
  let a = "∀ a : Num, ∀ P : \{fprop}, ∀ Q : \{fprop}, "
  let spec = lemma("enc_std_inherit","∀ inst : Inst, "+a+
    "\{parent}_spec(inst,a,P,Q) → \{child}_spec(inst,a,P,Q)",
    seq([gen(),@tactics.disch_tac,@tactics.conv_tac(@simp.rewr_conv(thm(child+"_spec"))),@tactics.disj1_tac,use_hypotheses()]))
  let valid = lemma("enc_std_restrict",module_vars+"∀ n : Num, specs_ok(n,\{child}_spec(inst),fs,tabs,inst) → specs_ok(n,\{parent}_spec(inst),fs,tabs,inst)",
    seq([rw([thm("specs_ok")]),gen(),@tactics.disch_tac,gen(),@tactics.disch_tac,
      @tactics.first_assum(t=>@tactics.match_mp_tac(t)),@tactics.match_mp_tac(spec),use_hypotheses()]))
  let fields = "inst),fs,tabs,inst,rp,p,bs,q,ls)"
  let body = lemma("enc_std_inherit_body",module_vars+"∀ rp : \{sassn}, ∀ p : \{sassn}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], "+
    "sl_triple_g(\{parent}_spec("+fields+" → sl_triple_g(\{child}_spec("+fields,
    seq([rw([thm("sl_triple_g")]),gen(),@tactics.disch_tac,gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.first_assum(t=>@tactics.match_mp_tac(t)),@tactics.conj_tac,
      @tactics.try_tac(@tactics.match_mp_tac(valid)),use_hypotheses()]))
  (spec,body)
}

///|
fn std_import(rule : @kernel.Thm,proof : @kernel.Thm) -> @kernel.Thm raise {
  let (vars,_) = @basics.strip_forall(@kernel.concl(proof))
  @bool.genl(vars,@drule.match_mp(rule)(@bool.spec_all(proof)))
}

///|
fn link_standard(
  base : Array[FunctionSpec],base_specs : Array[@kernel.Thm],base_bodies : Array[@kernel.Thm],
) -> (Array[FunctionSpec],Array[@kernel.Thm],@kernel.Thm) raise {
  section("Standard calls and reduction bounds")
  let extra = []
  let (parent, child) = if base[0].scope == "enc" { ("enc","dyn") } else { ("se_base","se_blocks") }
  let add = (f : FunctionSpec)=>{
    let client = std_native(f,base.length()+extra.length())
    extra.push({..client,scope:child})
  }
  for f in [std_try_spec(),std_block_spec()] { add(f) }
  if parent == "enc" {
    add(block_loop(true).spec)
    for name in ["raw","zlib","gzip"] {
      for inner in [true,false] {add(format(name).std_spec(inner))}
    }
  }
  let funcs = base+extra
  let clauses = define_specs(extra,parent~)
  let (membership,lift) = std_inheritance(parent,child)
  let specs = base_specs.map(t=>std_import(membership,t))+clauses
  let bodies = base_bodies.map(t=>std_import(lift,t))
  let priced : Map[String,(@kernel.Thm,@kernel.Thm) -> @kernel.Thm raise] = Map([])
  for f in extra {
    let proof = match f.name {
      "std_try_dynamic" => try_candidate_link(f,lift)
      "std_encode_block" => prove_std_encode(funcs,specs)
      "std_blocks" => prove_fast_blocks(funcs,specs,standard=true)
      "std_raw_entry" => format("raw",standard=true).active_dispatch(funcs,specs)
      "std_zlib_entry" => format("zlib",standard=true).active_dispatch(funcs,specs)
      "std_gzip_entry" => format("gzip",standard=true).active_dispatch(funcs,specs)
      _ => forward_export(funcs,specs,f)
    }
    bodies.push(proof.safe)
    priced[f.name] = proof.bound
  }
  let table = prove_module(funcs,bodies,parent~)
  let order = deflate_manifest.bottom_up().fold(init=[],(indices,native)=>{
    indices+extra.filter(f=>f.index==native.index).map(f=>f.ordinal)
  })
  assert_eq(order.length(),extra.length())
  module_bounds(funcs,bodies,specs,table,order,{},custom=priced)
  (funcs,specs,table)
}

///|
/// The three Standard contracts form an independently audited root.
fn standard_link_rules() -> Unit raise {
  let active = ["deflate_raw","zlib_deflate","gzip_deflate"].map(name=>{
    let proof = thm(name+"_standard_total")
    let all = @bool.mp(thm(name+"_standard_lift"),proof)
    @logic.record(name+"_total",all,kind="theorem")
    proof
  })
  @logic.record("deflate_standard_total",@bool.conj(active[0],@bool.conj(active[1],active[2])),kind="theorem")
}
