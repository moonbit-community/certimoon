// CompCert's riscV/Archi.v (v3.18), the parts that common/ uses. Archi.v is
// dual-licensed like common/ (see CompCert's LICENSE), so it is here rather
// than in the INRIA-licensed backend.
//
// Differences from Coq:
// - Archi.x is archi_x. ptr64, a Parameter in Coq (RISC-V is 32 or 64 bits),
//   is fixed to true: the port targets RV64, as Ptrofs (Word[64], see
//   lib/integers.mbt) does.
// - Only ptr64, big_endian, align_int64, align_float64 and splitlong
//   (with splitlong_ptr32) are ported; the float settings (default NaNs, fma and
//   float conversion behaviour) wait for float arithmetic (PLAN.md,
//   decision 4).

///|
fn define_archi() -> Unit raise {
  let _ = def("archi_ptr64", "archi_ptr64 == T")
  let _ = def("archi_big_endian", "archi_big_endian == F")
  let _ = def("archi_align_int64", "archi_align_int64 == int_of_num(8)")
  let _ = def("archi_align_float64", "archi_align_float64 == int_of_num(8)")
  let _ = def("archi_splitlong", "archi_splitlong == !archi_ptr64")
}

///|
fn prove_archi() -> Unit raise {
  let _ = lemma(
    "archi_splitlong_ptr32",
    "archi_splitlong → !archi_ptr64",
    rw([thm("archi_splitlong")]),
  )
}
