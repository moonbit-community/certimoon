// CompCert's backend/RTL.v (v3.18), operational semantics. The 13 rules
// retain the source equality for conditional jumps and the integer lookup
// for jump tables. Finite traces are lists, with NIL for the empty trace.
// The explicit coercion to Senv is shared by builtins and external calls.

///|
fn define_rtl_step() -> Unit raise {
  let _ = thm("external_call")
  let _ = thm("eval_builtin_args")
  let code = "ptree_get(pc, rtl_fn_code(f))"
  let st = "State(s, f, sp, pc, rs, m)"
  let frame = "State(s, f, Vptr(stk, integers_zero), pc, rs, m)"
  let ge = "genv_to_senv(ge)"
  let vals = "MAP((r : Positive) => pmap_get(r, rs), args)"
  let free = "mem_free(m, stk, int_of_num(0), rtl_fn_stacksize(f)) == SOME(m1)"
  relation(
    "rtl_step",
    "(Genv[Fundef[Rtl_function], Unit], Rtl_state, List[Event], Rtl_state) -> Bool",
    [
      "\{code} == SOME(Inop(pc1)) → rtl_step(ge, \{st}, NIL, State(s, f, sp, pc1, rs, m))",
      "\{code} == SOME(Iop(op, args, res, pc1)) && eval_operation(ge, sp, op, \{vals}, m) == SOME(v) → rtl_step(ge, \{st}, NIL, State(s, f, sp, pc1, pmap_set(res, v, rs), m))",
      "\{code} == SOME(Iload(chunk, addr, args, dst, pc1)) && eval_addressing(ge, sp, addr, \{vals}) == SOME(a) && mem_loadv(chunk, m, a) == SOME(v) → rtl_step(ge, \{st}, NIL, State(s, f, sp, pc1, pmap_set(dst, v, rs), m))",
      "\{code} == SOME(Istore(chunk, addr, args, src, pc1)) && eval_addressing(ge, sp, addr, \{vals}) == SOME(a) && mem_storev(chunk, m, a, pmap_get(src, rs)) == SOME(m1) → rtl_step(ge, \{st}, NIL, State(s, f, sp, pc1, rs, m1))",
      "\{code} == SOME(Icall(sg, ros, args, res, pc1)) && rtl_find_function(ge, ros, rs) == SOME(fd) && rtl_funsig(fd) == sg → rtl_step(ge, \{st}, NIL, Callstate(CONS(Stackframe(res, f, sp, pc1, rs), s), fd, \{vals}, m))",
      "\{code} == SOME(Itailcall(sg, ros, args)) && rtl_find_function(ge, ros, rs) == SOME(fd) && rtl_funsig(fd) == sg && \{free} → rtl_step(ge, \{frame}, NIL, Callstate(s, fd, \{vals}, m1))",
      "\{code} == SOME(Ibuiltin(ef, args, res, pc1)) && eval_builtin_args(\{ge}, (r : Positive) => pmap_get(r, rs), sp, m, args, vargs) && external_call(ef, \{ge}, vargs, m, t, vres, m1) → rtl_step(ge, \{st}, t, State(s, f, sp, pc1, regmap_setres(res, vres, rs), m1))",
      "\{code} == SOME(Icond(cond, args, ifso, ifnot)) && eval_condition(cond, \{vals}, m) == SOME(b) && pc1 == (if b { ifso } else { ifnot }) → rtl_step(ge, \{st}, NIL, State(s, f, sp, pc1, rs, m))",
      "\{code} == SOME(Ijumptable(arg, tbl)) && pmap_get(arg, rs) == Vint(n) && list_nth_z(tbl, integers_unsigned(n)) == SOME(pc1) → rtl_step(ge, \{st}, NIL, State(s, f, sp, pc1, rs, m))",
      "\{code} == SOME(Ireturn(optarg)) && \{free} → rtl_step(ge, \{frame}, NIL, Returnstate(s, regmap_optget(optarg, Vundef, rs), m1))",
      "val_has_argtype_list(args, sig_args(rtl_fn_sig(f))) && mem_alloc(m, int_of_num(0), rtl_fn_stacksize(f)) == (m1, stk) → rtl_step(ge, Callstate(s, Internal(f), args, m), NIL, State(s, f, Vptr(stk, integers_zero), rtl_fn_entrypoint(f), rtl_init_regs(args, rtl_fn_params(f)), m1))",
      "external_call(ef, \{ge}, args, m, t, res, m1) → rtl_step(ge, Callstate(s, External(ef), args, m), t, Returnstate(s, res, m1))",
      "rtl_step(ge, Returnstate(CONS(Stackframe(res, f, sp, pc, rs), s), vres, m), NIL, State(s, f, sp, pc, pmap_set(res, vres, rs), m))",
    ],
  )
}

///|
fn define_rtl_semantics() -> Unit raise {
  def(
    "rtl_semantics", "∀ p : Program[Fundef[Rtl_function], Unit], rtl_semantics(p) == smallstep_semantics(rtl_step, rtl_initial_state(p), rtl_final_state, genv_globalenv(p))",
  )
}
