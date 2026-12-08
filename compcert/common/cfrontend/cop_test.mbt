// Evaluate closed applications of Cop's semantics in the HOL kernel.

///|
fn cop_eval(extra? : Array[@kernel.Thm] = []) -> @equal.Conv raise {
  @cfrontend.load()
  let rules = [
    "cop_sem_binary_operation", "cop_classify_add", "cop_sem_add", "cop_sem_add_ptr_int",
    "cop_classify_binarith", "cop_binarith_type", "cop_sem_binarith", "cop_ptrofs_of_int",
    "cop_classify_cast", "cop_sem_cast", "cop_cast_int_int",
    "cop_classify_cmp", "cop_sem_cmp", "cop_classify_bool", "cop_bool_val",
    "cop_classify_switch", "cop_sem_switch_arg",
    "ctypes_type_int32s", "ctypes_typeconv", "ctypes_remove_attributes", "ctypes_change_attributes",
    "archi_ptr64", "ptrofs_of_ints", "integers_repr", "integers_sign_ext",
    "integers_unsigned", "integers_signed_ival", "integers_eq", "integers_zero_word",
    "integers_add_word", "integers_mul_word", "integers_cmp", "integers_lt",
    "val_of_bool", "vtrue", "vfalse", "integers_one_word",
    "zsign_ext", "zzero_ext", "two_p", "two_power_nat", "zdiv", "zmod",
  ].map(@cfrontend.thm)
  cfrontend_eval(extra + rules + [
    @ind_types.distinctness("ctypes_intsize"),
    @int.thm("NUM_OF_INT_OF_NUM"),
  ])
}

///|
test "Cop casts int 300 to signed char 44" {
  cfrontend_assert_eval(
    cop_eval(),
    "cop_sem_cast(Vint(word(300)), ctypes_type_int32s, Ctypes_Tint(Ctypes_I8, Ctypes_Signed, ctypes_noattr), mem_empty)",
    "SOME(Vint(word(44)))",
  )
}

///|
test "Cop adds two int values" {
  cfrontend_assert_eval(
    cop_eval(),
    "cop_sem_binary_operation(ptree_empty, Cop_Oadd, Vint(word(19)), ctypes_type_int32s, Vint(word(23)), ctypes_type_int32s, mem_empty)",
    "SOME(Vint(word(42)))",
  )
}

///|
test "Cop pointer addition scales by the size of the Ctypes char/int struct" {
  @cfrontend.load()
  let fixture = ctypes_struct_fixture()
  let pty = "Ctypes_Tpointer(\{fixture.ty}, ctypes_noattr)"
  cfrontend_assert_eval(
    cop_eval(extra=fixture.rules),
    "cop_sem_binary_operation(\{fixture.env}, Cop_Oadd, Vptr(XH, word(4)), \{pty}, Vint(word(3)), ctypes_type_int32s, mem_empty)",
    "SOME(Vptr(XH, word(28)))",
  )
}

///|
test "Cop interprets a nonzero int as true" {
  cfrontend_assert_eval(
    cop_eval(),
    "cop_bool_val(Vint(word(7)), ctypes_type_int32s, mem_empty)",
    "SOME(T)",
  )
}

///|
test "Cop takes the unsigned value of an int switch argument" {
  cfrontend_assert_eval(
    cop_eval(),
    "cop_sem_switch_arg(Vint(word(4294967295)), ctypes_type_int32s)",
    "SOME(int_of_num(4294967295))",
  )
}

///|
test "Cop int less-than returns Vint of the C truth value" {
  cfrontend_assert_eval(
    cop_eval(),
    "cop_sem_binary_operation(ptree_empty, Cop_Olt, Vint(word(4294967295)), ctypes_type_int32s, Vint(word(7)), ctypes_type_int32s, mem_empty)",
    "SOME(Vint(word(1)))",
  )
}
