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
  @compressspec.load()
  @crc32proof.load()
  theory.val = Some(
    @logic.extend_theory("deflateproof", build, title="DEFLATE Store and Fast encoder total correctness"),
  )
}

///|
fn build() -> Unit raise {
  check_closure()
  machine_rules()
  select_rule()
  build_encoder()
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



///|
/// Define by primitive recursion only. Keep the original equations for
/// rewriting and the review listing, including constructor case splits.
#callsite(autofill(loc))
fn prim(
  name : String,
  eqs : String,
  on~ : String = "num",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let recursion = match on {
    "num" => @nums.thm("num_RECURSION")
    "list" => @ind_types.thm("list_RECURSION")
    "option" => @ind_types.thm("option_RECURSION")
    _ => @logic.thm(on + "_recursion")
  }
  let th = @recursion.new_recursive_definition(recursion)(tm(eqs)) catch {
    e => raise Failure("defining " + name + ": " + e.to_string())
  }
  @logic.record(name, th, kind="definition", doc~, loc~)
}
