// CompCert v3.18, SelectDiv.vp. See selectdiv.mbt for the license.
// size is the value of Compopts.optim_for_size. Factor the immediate
// cases out of the four inlined RV64 functions as well. They retain the
// original divisor expression b for fallback, as in SelectDiv.

///|
fn selectdiv_power(long : Bool, mask : Bool) -> String {
  if long && !mask { "int64_is_power2'" } else { "integers_is_power2" }
}

///|
fn define_selectdiv_immediate() -> Unit raise {
  for (div, width, signed) in selectdiv_ops {
    let long = width == 64
    let (prefix, suffix, word, _, _) = selectop_width(long)
    let divisor = if long { "b" } else { selectdiv_literal("n") }
    let arg = if long { "∀ b : Cminorsel_expr, " } else { "" }
    let params = "∀ size : Bool, ∀ a : Cminorsel_expr, " + arg + "∀ n : \{word}, "
    let args = if long { "size, a, b, n" } else { "size, a, n" }
    let read = if signed { "integers_signed" } else { "integers_unsigned" }
    let search = "selectdiv_\{div}_mul_params(\{read}(n))"
    let quot = "selectdiv_\{div}_mul\{suffix}(p, k)"
    let rem = (q : String) => "selectdiv_mod\{suffix}_from_div\{suffix}(\{q}, n)"
    let op = "mod" + suffix + (if signed { "s" } else { "u" })
    for remainder in [false, true] {
      let name = if remainder { op } else { div }
      let base = "\{prefix}\{name}_base(a, \{divisor})"
      let body = if remainder { rem(quot) } else { quot }
      let power = selectdiv_power(long, remainder && !signed)
      let fast = if signed {
        // The sign bit denotes a negative divisor. Only smaller
        // powers admit the shift with rounding toward zero.
        let shrx = prefix + "shrx" + suffix + "imm"
        let q = "\{shrx}(CminorSel_Eletvar(0), l)"
        let shift = if remainder { "CminorSel_Elet(a, \{rem(q)})" } else { "\{shrx}(a, l)" }
        "if integers_ltu(l, integers_repr(int_of_num(\{width - 1}))) { \{shift} } else { \{base} }"
      } else if remainder {
        let mask = "integers_sub(n, integers_one)"
        if long { "selectlong_andl(a, selectlong_longconst(\{mask}))" } else {
          "selectop_andimm(\{mask}, a)"
        }
      } else { "\{prefix}shr\{suffix}uimm(a, l)" }
      let fn_name = "selectdiv_" + name + "imm"
      def(fn_name, params + (
        $|\{fn_name}(\{args}) == (match \{power}(n) {
        $|  SOME(l) => \{fast};
        $|  other => if size { \{base} } else { match \{search} {
        $|    SOME((p, k)) => CminorSel_Elet(a, \{body});
        $|    rest => \{base}
        #|  } }
        #|})
      ))
    }
  }
}
