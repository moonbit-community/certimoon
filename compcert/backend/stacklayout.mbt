// CompCert's riscV/Stacklayout.v (v3.18), by Xavier Leroy (INRIA).
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// Only fe_ofs_arg, the outgoing argument offset used by Mach and Asm,
// is needed here. The rest of Stacklayout.v needs Bounds and Separation
// and waits for Stacking: make_env, frame_env_separated, frame_env_range
// and frame_env_aligned. Scope and opacity directives are Coq-only.

///|
fn define_stacklayout() -> Unit raise {
  def("fe_ofs_arg", "fe_ofs_arg == int_of_num(0)")
}
