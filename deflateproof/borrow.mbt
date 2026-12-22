// Length calls borrow a read-only header. Two pointers to the same
// static empty object describe one header across all four arguments.

///|
let header_ty = "(Num,List[Word[8]])"

///|
fn define_headers() -> Unit raise {
  let vars = ["a", "b", "c"]
  let args = vars.map(x => "(\{x} : \{header_ty})").join(",")
  let unless = (cond : String, x : String) => {
    "(if \{cond} { (0,NIL) } else { \{x} })"
  }
  let last = unless("a == c || b == c", "c")
  let others = [
    [unless("a == b", "b"), last],
    [unless("a == b", "a"), last],
    [unless("a == c", "a"), unless("a == b || b == c", "b")],
  ]
  def(
    "enc_header_regions",
    "enc_header_regions(\{args}) == [a,\{others[0].join(",")}]",
    doc="Keep one copy of each distinct length header. Repeated headers contribute empty byte lists.",
  )
  def("enc_headers", "enc_headers(\{args}) == region_cells(enc_header_regions(a,b,c),emp)")
  let all = vars.map(x => "∀ \{x} : \{header_ty}, ").join("") + "∀ fr : \{hprop}, "
  let emp_r = lemma(
    "enc_star_emp",
    "∀ p : \{hprop}, star(p,emp) == p",
    rw([@class.thm("FUN_EQ_THM"), thm("star_emp_r")]),
  )
  let unfold = [thm("enc_headers"), thm("enc_header_regions"), thm("region_cons"),
    @pair.thm("FST"), @pair.thm("SND"), thm("pts_nil"), thm("star_emp_l"), emp_r]
  let _ = lemma(
    "enc_headers_frame",
    "\{all}region_cells(enc_header_regions(a,b,c),fr) == star(enc_headers(a,b,c),fr)",
    rw(unfold + [thm("star_assoc")]),
  )
  for i, v in vars {
    let name = "enc_borrow\{i}"
    def(
      name,
      "\{name}(\{args},(fr : \{hprop})) == region_cells([\{others[i].join(",")}],fr)",
    )
    let _ = lemma(
      "enc_header_read\{i}",
      "\{all}star(pts(FST(\{v}),SND(\{v})),\{name}(a,b,c,fr)) == star(enc_headers(a,b,c),fr)",
      seq([
        gen(),
        @class.asm_cases_tac(tm("(a : \{header_ty}) == (b : \{header_ty})")),
        @class.asm_cases_tac(tm("(a : \{header_ty}) == (c : \{header_ty})")),
        @class.asm_cases_tac(tm("(b : \{header_ty}) == (c : \{header_ty})")),
        arw(unfold + [thm(name)] + star_rules()),
        subst_vars(),
        arw(star_rules()),
        @meson.asm_meson_tac(ths([])),
      ]),
    )
  }
  let four = args + ",(d : " + header_ty + ")"
  def("enc_extra","enc_extra(\{four}) == (if d == a || d == b || d == c { emp } else { pts(FST(d),SND(d)) })")
  def(
    "enc_borrow3",
    "enc_borrow3(\{four},(fr : \{hprop})) == (if d == a { enc_borrow0(a,b,c,fr) } else if d == b { enc_borrow1(a,b,c,fr) } else if d == c { enc_borrow2(a,b,c,fr) } else { star(enc_headers(a,b,c),fr) })",
  )
  let _ = lemma(
    "enc_header_read3",
    "\{all}∀ d : \{header_ty}, star(pts(FST(d),SND(d)),enc_borrow3(a,b,c,d,fr)) == star(enc_headers(a,b,c),star(enc_extra(a,b,c,d),fr))",
    seq([
      gen(),
      @class.asm_cases_tac(tm("(d : \{header_ty}) == (a : \{header_ty})")),
      @class.asm_cases_tac(tm("(d : \{header_ty}) == (b : \{header_ty})")),
      @class.asm_cases_tac(tm("(d : \{header_ty}) == (c : \{header_ty})")),
      arw(["enc_borrow3","enc_extra","star_emp_l","enc_header_read0","enc_header_read1","enc_header_read2"].map(thm)),
      subst_vars(),rw(["enc_header_read0","enc_header_read1","enc_header_read2"].map(thm)+star_rules()),
    ]),
  )
}

///|
/// Specialize the projections so the symbolic executor can match the
/// actual address and serialized length in each call's precondition.
fn borrow_rules() -> Array[@kernel.Thm] raise {
  [0,1,2,3].map(i => {
    let names = ["a","b","c"].map(v => {
      "((\{v} : Num),(\{v}_bytes : \{bs}))"
    })
    if i == 3 {
      names.push("(fr : \{hprop})")
      names.push("((d : Num),(d_bytes : \{bs}))")
    }
    let rule = at("enc_header_read\{i}",names)
    @simp.rewrite_rule(ths([@pair.thm("FST"), @pair.thm("SND")]))(rule)
  })
}


