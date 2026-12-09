// CompCert's backend/Unusedglob.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. IS is the positive set from lib/pset.mbt. The workset
// coercion is explicit and prog_map is a type alias. ident_eq is HOL
// equality. The filter scans reversed definitions and keeps the last
// binding of each used identifier.

///|
let unusedglob_program = "Program[Fundef[Rtl_function], Unit]"

///|
let unusedglob_set = "Ptree_tree[Unit]"

///|
let unusedglob_gd = "Globdef[Fundef[Rtl_function], Unit]"

///|
let unusedglob_map = "Ptree_tree[\{unusedglob_gd}]"

///|
let unusedglob_defs = "List[(Positive, \{unusedglob_gd})]"

///|
fn define_unusedglob() -> Unit raise {
  let set = unusedglob_set
  let prog = unusedglob_program
  let pm = unusedglob_map
  let defs = unusedglob_defs
  let w = "Unusedglob_workset"
  datatype("unusedglob_workset", "enum \{w} { Unusedglob_Mkworkset(\{set}, List[Positive]) }")
  def("unusedglob_w_seen", "unusedglob_w_seen(Unusedglob_Mkworkset(s, l)) == s")
  def("unusedglob_w_todo", "unusedglob_w_todo(Unusedglob_Mkworkset(s, l)) == l")
  def(
    "unusedglob_add_workset",
    "∀ id : Positive, ∀ w : \{w}, unusedglob_add_workset(id, w) == (if pset_mem(id, unusedglob_w_seen(w)) { w } else { Unusedglob_Mkworkset(pset_add(id, unusedglob_w_seen(w)), CONS(id, unusedglob_w_todo(w))) })",
  )
  def(
    "unusedglob_addlist_workset",
    "(unusedglob_addlist_workset : (List[Positive], \{w}) -> \{w})(NIL, w) == w && unusedglob_addlist_workset(CONS(id, l), w) == unusedglob_addlist_workset(l, unusedglob_add_workset(id, w))",
  )
  def(
    "unusedglob_ref_instruction",
    (
      #|∀ i : Rtl_instruction, unusedglob_ref_instruction(i) == (match i {
      #|  Iop(op, args, dst, next) => globals_operation(op);
      #|  Iload(chunk, addr, args, dst, next) => globals_addressing(addr);
      #|  Istore(chunk, addr, args, src, next) => globals_addressing(addr);
      #|  Icall(sg, INR(id), args, dst, next) => [id];
      #|  Itailcall(sg, INR(id), args) => [id];
      #|  Ibuiltin(ef, args, dst, next) => globals_of_builtin_args(args);
      #|  other => NIL
      #|})
    ),
  )
  def(
    "unusedglob_add_ref_instruction",
    "∀ w : \{w}, ∀ pc : Positive, ∀ i : Rtl_instruction, unusedglob_add_ref_instruction(w, pc, i) == unusedglob_addlist_workset(unusedglob_ref_instruction(i), w)",
  )
  def(
    "unusedglob_add_ref_function",
    "∀ f : Rtl_function, ∀ w : \{w}, unusedglob_add_ref_function(f, w) == ptree_fold(unusedglob_add_ref_instruction, rtl_fn_code(f), w)",
  )
  def(
    "unusedglob_add_ref_init_data",
    "∀ w : \{w}, ∀ i : Init_data, unusedglob_add_ref_init_data(w, i) == (match i { Init_addrof(id, ofs) => unusedglob_add_workset(id, w); other => w })",
  )
  def(
    "unusedglob_add_ref_globvar",
    "∀ gv : Globvar[Unit], ∀ w : \{w}, unusedglob_add_ref_globvar(gv, w) == fold_left(unusedglob_add_ref_init_data, gvar_init(gv), w)",
  )
  def(
    "unusedglob_add_ref_definition",
    "∀ pm : \{pm}, ∀ id : Positive, ∀ w : \{w}, unusedglob_add_ref_definition(pm, id, w) == (match ptree_get(id, pm) { SOME(Gfun(Internal(f))) => unusedglob_add_ref_function(f, w); SOME(Gvar(gv)) => unusedglob_add_ref_globvar(gv, w); other => w })",
  )
  def(
    "unusedglob_initial_workset",
    "∀ p : \{prog}, unusedglob_initial_workset(p) == unusedglob_add_workset(prog_main(p), fold_left((w : \{w}) => (id : Positive) => unusedglob_add_workset(id, w), prog_public(p), Unusedglob_Mkworkset(pset_empty, NIL)))",
  )
  def(
    "unusedglob_iter_step",
    "∀ pm : \{pm}, ∀ w : \{w}, unusedglob_iter_step(pm, w) == (match unusedglob_w_todo(w) { NIL => INL(unusedglob_w_seen(w)); CONS(id, pending) => INR(unusedglob_add_ref_definition(pm, id, Unusedglob_Mkworkset(unusedglob_w_seen(w), pending))) })",
  )
  def(
    "unusedglob_used_globals",
    "∀ p : \{prog}, ∀ pm : \{pm}, unusedglob_used_globals(p, pm) == primiter_iterate(unusedglob_iter_step(pm), unusedglob_initial_workset(p))",
  )
  def(
    "unusedglob_filter_globdefs",
    "(unusedglob_filter_globdefs : (\{set}, \{defs}, \{defs}) -> \{defs})(u, accu, NIL) == accu && unusedglob_filter_globdefs(u, accu, CONS(kv, defs)) == (if pset_mem(FST(kv), u) { unusedglob_filter_globdefs(pset_remove(FST(kv), u), CONS(kv, accu), defs) } else { unusedglob_filter_globdefs(u, accu, defs) })",
  )
  def(
    "unusedglob_global_defined",
    "∀ p : \{prog}, ∀ pm : \{pm}, ∀ id : Positive, unusedglob_global_defined(p, pm, id) == (match ptree_get(id, pm) { SOME(gd) => T; NONE => id == prog_main(p) })",
  )
  let fail = @lib.coq_string("Unusedglob: analysis failed")
  let undefined = @lib.coq_string("Unusedglob: reference to undefined global")
  def(
    "unusedglob_transform_program",
    "∀ p : \{prog}, unusedglob_transform_program(p) == (match unusedglob_used_globals(p, prog_defmap(p)) { NONE => Error(msg(\{fail})); SOME(u) => if pset_for_all(unusedglob_global_defined(p, prog_defmap(p)), u) { OK(Mkprogram(unusedglob_filter_globdefs(u, NIL, REVERSE(prog_defs(p))), prog_public(p), prog_main(p))) } else { Error(msg(\{undefined})) } })",
  )
}
