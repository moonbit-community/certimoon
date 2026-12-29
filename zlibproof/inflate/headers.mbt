// Length calls borrow a read-only header. Two pointers to the same
// static empty object describe one header, even across three calls.

///|
let header_ty = "(Num,List[Word[8]])"

///|
pub fn header_args() -> String {
  [0, 2, 4].map(i => {
    let p = as_word(reg_vars[i])
    let n = as_word(reg_vars[i+1])
    "(val(word_sub(\{p},word(4))),serialise_i32(\{n}))"
  }).join(",")
}

///|
pub fn headers() -> Array[String] {
  ["zheaders(\{header_args()})"]
}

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
    "zheader_regions",
    "zheader_regions(\{args}) == [a,\{others[0].join(",")}]",
    doc="Keep one copy of each distinct length header. Repeated headers contribute empty byte lists.",
  )
  def("zheaders", "zheaders(\{args}) == region_cells(zheader_regions(a,b,c),emp)")
  let all = vars.map(x => "∀ \{x} : \{header_ty}, ").join("") + "∀ fr : \{hprop}, "
  let emp_r = lemma(
    "zstar_emp",
    "∀ p : \{hprop}, star(p,emp) == p",
    rw([@class.thm("FUN_EQ_THM"), thm("star_emp_r")]),
  )
  let unfold = [thm("zheaders"), thm("zheader_regions"), thm("region_cons"),
    @pair.thm("FST"), @pair.thm("SND"), thm("pts_nil"), thm("star_emp_l"), emp_r]
  let _ = lemma(
    "zheaders_frame",
    "\{all}region_cells(zheader_regions(a,b,c),fr) == star(zheaders(a,b,c),fr)",
    rw(unfold + [thm("star_assoc")]),
  )
  for i, v in vars {
    let name = "zborrow\{i}"
    def(
      name,
      "\{name}(\{args},(fr : \{hprop})) == region_cells([\{others[i].join(",")}],fr)",
    )
    let _ = lemma(
      "zheader_read\{i}",
      "\{all}star(pts(FST(\{v}),SND(\{v})),\{name}(a,b,c,fr)) == star(zheaders(a,b,c),fr)",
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
  def("zextra","zextra(\{four}) == (if d == a || d == b || d == c { emp } else { pts(FST(d),SND(d)) })")
  def(
    "zborrow3",
    "zborrow3(\{four},(fr : \{hprop})) == (if d == a { zborrow0(a,b,c,fr) } else if d == b { zborrow1(a,b,c,fr) } else if d == c { zborrow2(a,b,c,fr) } else { star(zheaders(a,b,c),fr) })",
  )
  let _ = lemma(
    "zheader_read3",
    "\{all}∀ d : \{header_ty}, star(pts(FST(d),SND(d)),zborrow3(a,b,c,d,fr)) == star(zheaders(a,b,c),star(zextra(a,b,c,d),fr))",
    seq([
      gen(),
      @class.asm_cases_tac(tm("(d : \{header_ty}) == (a : \{header_ty})")),
      @class.asm_cases_tac(tm("(d : \{header_ty}) == (b : \{header_ty})")),
      @class.asm_cases_tac(tm("(d : \{header_ty}) == (c : \{header_ty})")),
      arw(["zborrow3","zextra","star_emp_l","zheader_read0","zheader_read1","zheader_read2"].map(thm)),
      subst_vars(),rw(["zheader_read0","zheader_read1","zheader_read2"].map(thm)+star_rules()),
    ]),
  )
}

///|
/// Specialize the projections so the symbolic executor can match the
/// actual address and serialized length in each call's precondition.
pub fn borrow_rules() -> Array[@kernel.Thm] raise {
  [0,1,2,3].map(i => {
    let names = ["a","b","c"].map(v => {
      "((\{v} : Num),(\{v}_bytes : \{bs}))"
    })
    if i == 3 {
      names.push("(fr : \{hprop})")
      names.push("((d : Num),(d_bytes : \{bs}))")
    }
    let rule = at("zheader_read\{i}",names)
    @simp.rewrite_rule(ths([@pair.thm("FST"), @pair.thm("SND")]))(rule)
  })
}

///|
pub let dict_regs : Array[String] = reg_vars[:4].to_owned() +
  ["dp","word(LENGTH((seed : \{bs})))"] + reg_vars[4:].to_owned()

///|
pub fn dict_headers() -> String {
  "\{header_args()},(val(word_sub(\{as_word("dp")},word(4))),serialise_i32(\{as_word(dict_regs[5])}))"
}

///|
pub fn dict_frame(fr : String) -> String {
  stars(["pts(val((dp : Word[32])),(seed : \{bs}))","zextra(\{dict_headers()})"],fr)
}
