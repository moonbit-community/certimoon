///|
using @logic {
  body_post,
  body_pre,
  call_post,
  call_pre,
  fprop,
  heap,
  hprop,
  program,
  rty,
  sassn,
  solve,
  subst_vars,
  sym_prove,
  thm,
  w32,
  def,
  lemma,
  section,
  seq,
  ths,
  tm,
  have,
  arith,
}

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @crc32.load()
  theory.val = Some(
    @logic.extend_theory("crc32proof", build, title="Slice-by-8 IEEE CRC-32"),
  )
}

///|
fn build() -> Unit raise {
  section("Eight reflected slices and public streaming (algebra.mbt)")
  algebra()
  prefix_rules()
  input_rules()
  cursor_rules()
  lookup_rules()
  layout_rules()
  section("Release Wasm closure")
  let funcs = functions()
  register_closure(funcs)
  section("Store preservation through all reachable calls (effects.mbt)")
  effects(funcs)
  section("Ranked loops and function contracts")
  rank_safety()
  let specs = define_specs(funcs)
  section("Total table initialization (fill.mbt)")
  fill_rules()
  let f = funcs[role("fill").ordinal]
  let (fill_body,fill) = prove_leaf(f,prove_fill(f))
  section("Total eight-byte and tail loops (fold.mbt)")
  let g = funcs[role("fold").ordinal]
  let (fold_body,fold) = prove_leaf(g,prove_fold(g))
  section("Exported calls and bounds (module.mbt, bounds.mbt)")
  let safety = funcs.map(f => match f.name {
    "length" => sym_prove("crc32_length_body",f.body(),[],[],kind="lemma")
    "fill" => fill_body
    "fold" => fold_body
    _ => sym_prove("crc32_"+f.name+"_body",f.body(),[],[],specs~,calls=calls(f),rws=star_rules(),kind="lemma")
  })
  let table = prove_module(funcs,safety)
  let code = crc32_manifest.functions.map(f => @wasm.code_of_wat(f.wat))
  module_bounds(funcs,code,safety,specs,table,fold,fill)
  for name in ["init","update"] {
    let call = prove_call(funcs,table,specs[role(name).ordinal],name)
    prove_closed(funcs,call,name)
  }
}

///|
pub fn names() -> Array[String] raise {
  load()
  theory.val.unwrap().names()
}

///|
pub fn listing() -> String raise {
  load()
  theory.val.unwrap().listing()
}

///|
pub fn listing_json() -> String raise {
  load()
  theory.val.unwrap().listing_json()
}

///|
pub fn dependencies() -> String raise {
  load()
  theory.val.unwrap().dependencies()
}

///|
fn rw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.rewrite_tac(ths(ts))
}

///|
fn arw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_rewrite_tac(ths(ts))
}

///|
fn at(name : String, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), @logic.thm(name))
}

///|
let bs : String = "List[Word[8]]"
