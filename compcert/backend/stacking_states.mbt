// CompCert v3.18, backend/Stackingproof.v, by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// A running state owns one extra frame. A call pushes that frame on the
// stack and a return pops it. In all three cases the stack is disjoint
// from the injected Linear blocks.

///|
let stacking_rao_type : String = "(Mach_function, Mach_code, Word[64]) -> Bool"

///|
let stacking_offsets : String = (
  $|∀ rao : \{stacking_rao_type},
  #|(∀ f : Mach_function, ∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ∀ c : Mach_code,
  #| is_tail(CONS(Mach_Mcall(sg, ros), c), mach_fn_code(f)) → (∃ ofs : Word[64], rao(f, c, ofs))) →
)

///|
fn define_stacking_states() -> Unit raise {
  let envs = "∀ ge : Linear_genv, ∀ tge : Mach_genv, "
  let mem = "sepconj(stacking_stack_contents(j, s, ts), sepconj(minjection(j, m), globalenv_inject(ge, j)))"
  let match_states = "stacking_match_states(ge, tge, "
  let sp = "Vptr(stk, integers_zero)"
  let tsp = "Vptr(tstk, integers_zero)"
  relation("stacking_match_states", "(Linear_genv, Mach_genv, Linear_state, Mach_state) -> Bool", [
    envs + (
      #|∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ stk : Positive, ∀ c : Linear_code,
      #|∀ rs : Linear_locset, ∀ m : Mem, ∀ ts : List[Mach_stackframe], ∀ fb : Positive,
      $|∀ tstk : Positive, ∀ tr : Mach_regset, ∀ tm' : Mem, ∀ j : \{op_injection_type}, ∀ tf : Mach_function,
      #|stacking_match_stacks(tge, j, s, ts, linear_fn_sig(f)) &&
      #|stacking_transf_function(f) == OK(tf) &&
      #|genv_find_funct_ptr(tge, fb) == SOME(Internal(tf)) &&
      #|stacking_agree_regs(j, rs, tr) && stacking_agree_locs(f, rs, linear_parent_locset(s)) &&
      $|j(stk) == SOME((tstk, fe_stack_data(\{stacking_env}))) && is_tail(c, linear_fn_code(f)) &&
      #|m_pred(sepconj(stacking_frame_contents(f, j, tstk, rs, linear_parent_locset(s),
      $|  mach_parent_sp(ts), mach_parent_ra(ts)), \{mem}), tm') →
      $|\{match_states}Linear_State(s, f, \{sp}, c, rs, m),
      $|  Mach_State(ts, fb, \{tsp}, stacking_transl_code(\{stacking_env}, c), tr, tm'))
    ),
    envs + (
      #|∀ s : List[Linear_stackframe], ∀ fd : Linear_fundef, ∀ rs : Linear_locset, ∀ m : Mem,
      #|∀ ts : List[Mach_stackframe], ∀ fb : Positive, ∀ tr : Mach_regset, ∀ tm' : Mem,
      $|∀ j : \{op_injection_type}, ∀ tfd : Mach_fundef,
      #|stacking_match_stacks(tge, j, s, ts, linear_funsig(fd)) && stacking_transf_fundef(fd) == OK(tfd) &&
      #|genv_find_funct_ptr(tge, fb) == SOME(tfd) && stacking_agree_regs(j, rs, tr) &&
      $|m_pred(\{mem}, tm') →
      $|\{match_states}Linear_Callstate(s, fd, rs, m), Mach_Callstate(ts, fb, tr, tm'))
    ),
    envs + (
      #|∀ s : List[Linear_stackframe], ∀ rs : Linear_locset, ∀ m : Mem,
      #|∀ ts : List[Mach_stackframe], ∀ tr : Mach_regset, ∀ tm' : Mem,
      $|∀ j : \{op_injection_type}, ∀ sg : Signature,
      #|stacking_match_stacks(tge, j, s, ts, sg) && stacking_agree_regs(j, rs, tr) &&
      $|m_pred(\{mem}, tm') →
      $|\{match_states}Linear_Returnstate(s, rs, m), Mach_Returnstate(ts, tr, tm'))
    ),
  ])
}
