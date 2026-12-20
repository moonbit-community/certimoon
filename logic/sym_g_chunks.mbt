///|
/// Use identical specialization and unfolding for the structure scan and
/// for matching the complete triple at execution time.
fn chunk_terms(
  original : @kernel.Thm,
  avoid : @list.List[@kernel.Term],
  general : Bool,
) -> (@kernel.Thm, Array[@kernel.Term])? raise {
  let triple = (th : @kernel.Thm) => {
    let c = @kernel.concl(th)
    let tr = if @basics.is_imp(c) { @basics.dest_imp(c).1 } else { c }
    if general {
      args_of(tr, "sl_triple_g", 9)
    } else {
      args_of(tr, "sl_triple", 3)
    }
  }
  let fresh = fresh_spec(original, avoid)
  guard triple(fresh) is Some(a) else { return None }
  let k = if general { 6 } else { 1 }
  let defs = match program_def(a[k]) {
    Some(d) => [d]
    None => []
  }
  let rws = ths(defs + [@class.thm("ETA_AX")])
  let th = if general {
    @simp.pure_rewrite_rule(rws)(fresh)
  } else {
    @simp.rewrite_rule(rws)(fresh)
  }
  guard triple(th) is Some(args) && @basics.is_list(args[k]) else {
    return None
  }
  Some((th, args))
}

///|
/// A fragment cannot cross a list boundary or match the empty prefix.
fn chunk_prefix(
  instructions : Array[@kernel.Term],
  start : Int32,
  count : Int32,
) -> @kernel.Term? raise {
  if count < 1 || count > instructions.length() - start {
    return None
  }
  Some(
    @lists.mk_list(
      @list.List(instructions[start:start + count].to_owned()),
      @kernel.type_of(instructions[start]),
    ),
  )
}

// General triples can be composed as exact fragments too. Their environment,
// return assertion and label assertions must match the enclosing proof.

///|
fn g_chunk_step(
  sym : Sym,
  pos : SymPos,
  p : @kernel.Term,
  instructions : Array[@kernel.Term],
  goal : @kernel.Term,
  avoid : @list.List[@kernel.Term],
) -> @tactics.Tactic? raise {
  guard args_of(goal, "sl_triple_g", 9) is Some(ga) else { return None }
  let key = (a : Array[@kernel.Term], pre : @kernel.Term, bs : @kernel.Term) => {
    let mut t = @pair.mk_pair((pre, bs))
    for i in [0, 1, 2, 3, 4, 8] {
      t = @pair.mk_pair((a[i], t))
    }
    t
  }
  for original in sym.chunks {
    guard chunk_terms(original, avoid, true) is Some((th, a)) else { continue }
    let count = @basics.dest_list(a[6]).length()
    guard chunk_prefix(instructions, 0, count) is Some(prefix) else { continue }
    guard (Some(
        @drule.term_match(
          @list.List([]),
          key(a, a[5], a[6]),
          key(ga, p, prefix),
        ),
      ) catch {
        _ => None
      })
      is Some(matching) else {
      continue
    }
    let th = @drule.instantiate_rule(matching, th)
    let rest = @lists.mk_list(
      @list.List(instructions[count:].to_owned()),
      @kernel.type_of(instructions[0]),
    )
    let apply = (closed : @kernel.Thm) => {
      let a = args_of(@kernel.concl(closed), "sl_triple_g", 9).unwrap()
      let app = @basics.mk_icomb(@basics.mk_icomb(tm("APPEND"), prefix), rest)
      let eq = @simp.rewrite_conv(ths([@lists.thm("APPEND")]))(app)
      seq([
        @tactics.subst1_tac(@equal.gsym(eq)),
        @tactics.match_mp_tac(thm("sl_seq_g")),
        @tactics.exists_tac(a[7]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @tactics.accept_tac(closed),
            sym_tac(sym, pos.advance(count)),
          ]),
        ),
      ])
    }
    return Some(
      if @basics.is_imp(@kernel.concl(th)) {
        @tactics.subgoal_then(@basics.dest_imp(@kernel.concl(th)).0, hth => {
          apply(@bool.mp(th, hth))
        })
      } else {
        apply(th)
      },
    )
  }
  None
}
