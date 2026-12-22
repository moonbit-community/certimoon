///|
let run_args = "\{dyn_args},nll,nd,tree,lens,t"

///|
let needed = "nll+nd-LENGTH(lens)"

///|
fn expansion_rules() -> Unit raise {
  let a = "seed,win,input,cap,fuel,start,hist,last"
  let args = "\{a},nll,nd,tree,lens,t"
  def(
    "zprev",
    "zprev((lens : \{ns})) == (if LENGTH(lens) == 0 { 0 } else { LAST(lens) })",
  )
  def(
    "zrun",
    "zrun(\{args},tok) == ((run : (Num,Num,Num)) => if FST(SND(run)) == 0 || nll+nd < LENGTH(lens)+FST(SND(run)) { MemberResultOf(1,0,hist) } else { zexpanded(\{a},nll,expand(t,nll+nd,tree,input,FST(run),APPEND(lens,REPLICATE(FST(SND(run)),SND(SND(run)))))) })(read_run(input,lens,tok))",
  )
  let vars = "∀ seed : \{bs}, ∀ win : Num, ∀ input : \{bs}, ∀ cap : Num, ∀ fuel : Num, ∀ start : Num, ∀ hist : \{bs}, ∀ last : Num, ∀ nll : Num, ∀ nd : Num, ∀ tree : \{ns}, ∀ lens : \{ns}, ∀ t : Num, "
  let result = "zexpanded(\{a},nll,expand(SUC(t),nll+nd,tree,input,p,lens))"
  let _ = lemma(
    "zrun_invalid",
    vars + "zrun(\{args},(0,0)) == MemberResultOf(1,0,hist)",
    rw(
      ["zrun", "read_run", "length_run"].map(thm) +
      [@pair.thm("FST"), @pair.thm("SND")],
    ),
  )
  let _ = lemma(
    "zrun_next",
    vars +
    "∀ p : Num, LENGTH(lens) < nll+nd → \{result} == zrun(\{args},zsearch7(input,p,tree,0,0))",
    seq([
      strip(),
      have(
        "!(LENGTH((lens : \{ns})) == (nll : Num)+(nd : Num))",
        @int.asm_arith_tac,
      ),
      arw([thm("expand"), thm("zrun"), thm("zsearch7_start")]),
      @class.cond_cases_tac,
      arw(
        ["zexpanded", "dynamic_trees", "ztrees", "dynamic_command"].map(thm) +
        commit_rules(),
      ),
    ]),
  )
}

///|
fn run_registers(
  extra : Array[String],
  facts : String,
  regs : Array[(Int32, String)],
) -> String {
  registers(
    ["start", "nll", "nd", "tree", "lens", "t"] + extra,
    "\{dy_prior} && \{sizes_ok} && start <= p && LENGTH(tree) == 19 && ztable(ws,340,tree,7) && ALL((x : Num) => x <= 15,lens) && zlens(ws,0,lens) && LENGTH(lens) < nll+nd && \{needed} <= SUC(t) && \{facts}",
    [(19, "nll"), (24, "nd"), (10, "LENGTH(lens)"), (23, "2")] + regs,
  )
}

///|
fn expanding(test_ : String) -> String {
  run_registers(
    [],
    "b < 8 && zexpanded(\{dyn_args},nll,expand(SUC(t),nll+nd,tree,input,p,lens)) == \{res} && \{test_}",
    [(25, "zprev(lens)")],
  )
}

///|
fn expand_labels() -> Array[String] {
  [expanding("\{needed} < s_rank")] + dyn_labels()
}
