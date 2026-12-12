// CompCert's common/Switch.v (v3.18), multi-way branch tables.
//
// Original: Xavier Leroy, INRIA Paris-Rocquencourt. Copyright Institut
// National de Recherche en Informatique et en Automatique. Distributed
// under the GNU Lesser General Public License, version 2.1 or later (and,
// by CompCert, under the INRIA Non-Commercial License Agreement).
//
// The alias table is switch_table, and switch_target uses HOL equality
// for zeq. Int.unsigned and Int64.unsigned share integers_unsigned.
// switch_tree.mbt and switch_proof.mbt cover the rest of Switch.v,
// through validate_switch_correct. wf_comptree uses equivalent recursive
// equations over comparison trees. The validator checks a supplied tree
// independently of the external code that constructs it.

///|
fn define_switch() -> Unit raise {
  @preterm.new_type_abbrev("switch_table", @term_syntax.parse_type("List[(Int, Num)]"))
  let _ = def(
    "switch_target",
    (
      #|(switch_target : (Int, Num, Switch_table) -> Num)(n, dfl, NIL) == dfl &&
      #|switch_target(n, dfl, CONS(entry, rest)) ==
      #|  (if n == FST(entry) { SND(entry) } else { switch_target(n, dfl, rest) })
    ),
  )
  let _ = inductive(
    "switch_argument",
    [("switch_argument", "(Bool, Val, Int) -> Bool")],
    [
      // switch_argument_32
      "switch_argument(false, Vint(i), integers_unsigned(i))",
      // switch_argument_64
      "switch_argument(true, Vlong(i), integers_unsigned(i))",
    ],
  )
}
