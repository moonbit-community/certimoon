// Typed counterparts of the string builders in tactics.mbt. Construct these
// only after loading the theories that supply the constants and Wasm types.

///|
using @kernel {type Term}

///|
pub fn app(name : String, args : Array[Term]) -> Term raise {
  @basics.list_mk_icomb(name, @list.List(args))
}

///|
pub fn nat(n : Int32) -> Term raise {
  @nums.mk_small_numeral(n.to_int64())
}

///|
/// The result width of word cannot be inferred from its natural argument.
pub fn word32(n : Term) -> Term raise {
  let (w32, _) = @basics.dest_fun_ty(@kernel.get_const_type("ConstInt32"))
  let num = @kernel.mk_type("num", @list.List([]))
  @kernel.mk_comb(@basics.mk_mconst("word", @basics.mk_fun_ty(num, w32)), n)
}

///|
pub fn i32_term(x : Term) -> Term raise {
  app("V_num", [app("ConstInt32", [x])])
}

///|
pub fn v128_term(v : Term) -> Term raise {
  app("V_vec", [app("ConstVec128", [v])])
}

///|
pub fn value_list(items : Array[Term]) -> Term raise {
  @lists.mk_list(@list.List(items), @quote.elab_type(@quote.qty("Value")))
}

///|
pub fn values_term(xs : Array[Term]) -> Term raise {
  value_list(xs.map(i32_term))
}

///|
pub fn frame_term(fp : Term, gs : Term, ms : Term) -> Term raise {
  @basics.list_mk_comb(fp, @list.List([gs, ms]))
}

///|
pub fn star_term(p : Term, rest : Term) -> Term raise {
  app("star", [p, rest])
}

///|
pub fn stars_term(parts : Array[Term], tail : Term) -> Term raise {
  parts.rev_fold(init=tail, (rest, p) => star_term(p, rest))
}

///|
pub fn pts_term(addr : Term, bytes : Term) -> Term raise {
  app("pts", [addr, bytes])
}

///|
pub fn cell_term(p : Term, off : Int32, x : Term) -> Term raise {
  let addr = app("val", [p])
  pts_term(
    if off == 0 {
      addr
    } else {
      app("+", [addr, nat(off)])
    },
    app("serialise_i32", [x]),
  )
}

///|
pub fn region_term(gs : Term, ms : Term, mem : Term) -> Term raise {
  @basics.list_mk_abs(@list.List([gs, ms]), mem)
}

///|
pub fn region_parts_term(
  gs : Term,
  ms : Term,
  parts : Array[Term],
  fp : Term,
) -> Term raise {
  region_term(gs, ms, stars_term(parts, frame_term(fp, gs, ms)))
}
