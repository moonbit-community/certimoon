// RISC-V Op.v, constraints on builtin arguments. See op.mbt.

///|
fn define_builtin_arg_ok() -> Unit raise {
  def("builtin_arg_ok_1", (
    #|∀ ba : Builtin_arg[A], ∀ c : Builtin_arg_constraint,
    #|builtin_arg_ok_1(ba, c) == (match (c, ba) {
    #|  (OK_all, arg) => T;
    #|  (OK_const, BA_int(n)) => T;
    #|  (OK_const, BA_long(l)) => T;
    #|  (OK_const, BA_float(f)) => T;
    #|  (OK_const, BA_single(s)) => T;
    #|  (OK_addrstack, BA_addrstack(ofs)) => T;
    #|  (OK_addressing, BA_addrstack(ofs)) => T;
    #|  (OK_addressing, BA_addptr(BA(a), BA_int(n))) => T;
    #|  (OK_addressing, BA_addptr(BA(a), BA_long(l))) => T;
    #|  other => F
    #|})
  ))
  def("builtin_arg_ok", (
    #|∀ ba : Builtin_arg[A], ∀ c : Builtin_arg_constraint,
    #|builtin_arg_ok(ba, c) == (match ba {
    #|  BA(a) => T;
    #|  BA_splitlong(BA(a), BA(b)) => T;
    #|  other => builtin_arg_ok_1(ba, c)
    #|})
  ))
}
