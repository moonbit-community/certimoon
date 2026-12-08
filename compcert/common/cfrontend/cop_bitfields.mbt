// Cop.v, carriers and relational semantics of bit-field accesses.
// See cop.mbt for the license and deferred declarations.

///|
fn define_cop_bitfields() -> Unit raise {
  def(
    "cop_chunk_for_carrier",
    (
      #|cop_chunk_for_carrier(Ctypes_I8) == Mint8unsigned &&
      #|cop_chunk_for_carrier(Ctypes_IBool) == Mint8unsigned &&
      #|cop_chunk_for_carrier(Ctypes_I16) == Mint16unsigned &&
      #|cop_chunk_for_carrier(Ctypes_I32) == Mint32
    ),
  )
  def(
    "cop_bitsize_carrier",
    (
      #|cop_bitsize_carrier(Ctypes_I8) == int_of_num(8) &&
      #|cop_bitsize_carrier(Ctypes_IBool) == int_of_num(8) &&
      #|cop_bitsize_carrier(Ctypes_I16) == int_of_num(16) &&
      #|cop_bitsize_carrier(Ctypes_I32) == int_of_num(32)
    ),
  )
  def(
    "cop_first_bit",
    (
      #|∀ sz : Ctypes_intsize, ∀ pos : Int, ∀ width : Int,
      #|cop_first_bit(sz, pos, width) == (if archi_big_endian { cop_bitsize_carrier(sz) - pos - width } else { pos })
    ),
  )
  def(
    "cop_bitfield_extract",
    (
      #|∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ pos : Int, ∀ width : Int, ∀ c : Word[32],
      #|cop_bitfield_extract(sz, sg, pos, width, c) ==
      #|  (if sz == Ctypes_IBool || sg == Ctypes_Unsigned {
      #|    integers_unsigned_bitfield_extract(cop_first_bit(sz, pos, width), width, c)
      #|  } else {
      #|    integers_signed_bitfield_extract(cop_first_bit(sz, pos, width), width, c)
      #|  })
    ),
  )
  def(
    "cop_bitfield_normalize",
    (
      #|∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ width : Int, ∀ n : Word[32],
      #|cop_bitfield_normalize(sz, sg, width, n) ==
      #|  (if sz == Ctypes_IBool || sg == Ctypes_Unsigned { integers_zero_ext(width, n) }
      #|   else { integers_sign_ext(width, n) })
    ),
  )

  let index = "Ctypes_type, Ctypes_intsize, Ctypes_signedness, Int, Int, Mem, Val"
  let args = "∀ sz : Ctypes_intsize, ∀ sg1 : Ctypes_signedness, ∀ attr : Ctypes_attr, ∀ sg : Ctypes_signedness, ∀ pos : Int, ∀ width : Int, ∀ m : Mem, ∀ addr : Val, ∀ c : Word[32]"
  let premises =
    #|int_of_num(0) <= pos && int_of_num(0) < width && width <= ctypes_bitsize_intsize(sz) &&
    #|pos + width <= cop_bitsize_carrier(sz) &&
    #|sg1 == (if width < ctypes_bitsize_intsize(sz) { Ctypes_Signed } else { sg }) &&
    #|mem_loadv(cop_chunk_for_carrier(sz), m, addr) == SOME(Vint(c))
  let load_rule =
    $|(cop_load_bitfield : (\{index}, Val) -> Bool) => (\{args},
    $|  \{premises} →
    $|  cop_load_bitfield(Ctypes_Tint(sz, sg1, attr), sz, sg, pos, width, m, addr,
    $|    Vint(cop_bitfield_extract(sz, sg, pos, width, c))))
  let store_rule =
    $|(cop_store_bitfield : (\{index}, Val, Mem, Val) -> Bool) => (\{args}, ∀ n : Word[32], ∀ m' : Mem,
    $|  \{premises} &&
    $|  mem_storev(cop_chunk_for_carrier(sz), m, addr,
    $|    Vint(integers_bitfield_insert(cop_first_bit(sz, pos, width), width, c, n))) == SOME(m') →
    $|  cop_store_bitfield(Ctypes_Tint(sz, sg1, attr), sz, sg, pos, width, m, addr,
    $|    Vint(n), m', Vint(cop_bitfield_normalize(sz, sg, width, n))))
  for (name, rule) in [("cop_load_bitfield", load_rule), ("cop_store_bitfield", store_rule)] {
    // The relation variable stays free in the inductive specification.
    let (_, body) = @kernel.dest_abs(tm(rule))
    let (intro, induct, cases) = @ind_defs.new_inductive_definition(body)
    record(name + "_rules", intro, "relation")
    record(name + "_induct", induct, "relation", listed=false)
    record(name + "_cases", cases, "relation", listed=false)
  }
}
