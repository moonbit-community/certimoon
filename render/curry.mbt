///|
/// Curried display of a constant application by argument group sizes.
/// For example, `groups=[3, 5]` displays `st(v, l, r, vs, lc, gs, ms, h)` as
/// `st(v, l, r)(vs, lc, gs, ms, h)`.
pub struct Curry {
  constant : @kernel.Term
  groups : Array[Int32]
}

///|
fn type_arity(ty : @kernel.HolType) -> Int32 {
  let mut n = 0
  let mut cur = ty
  while cur is Tyapp("fun", args) && args.to_array() is [_, ret] {
    n += 1
    cur = ret
  }
  n
}

///|
/// Split applications of this exact typed constant into parenthesized groups
/// of `groups` arguments once more than `groups[0]` arguments are supplied.
/// Trailing arguments beyond `sum(groups)` form a final group.
pub fn Curry::new(
  constant : @kernel.Term,
  groups~ : Array[Int32],
) -> Curry raise {
  guard constant is Const(_, _) else {
    raise Failure("curry notation requires a constant")
  }
  guard !groups.is_empty() else {
    raise Failure("curry notation requires at least one group size")
  }
  let mut total = 0
  for g in groups {
    guard g > 0 else { raise Failure("curry group sizes must be positive") }
    total += g
  }
  let arity = type_arity(@kernel.type_of(constant))
  guard arity > groups[0] && total <= arity else {
    raise Failure("curry groups exceed constant arity")
  }
  { constant, groups: groups.copy(), }
}

///|
fn split_groups(
  args : Array[@kernel.Term],
  groups : Array[Int32],
) -> Array[Array[@kernel.Term]] {
  let out : Array[Array[@kernel.Term]] = []
  let mut idx = 0
  for g in groups {
    if idx >= args.length() {
      break
    }
    let end = if idx + g < args.length() { idx + g } else { args.length() }
    out.push(args[idx:end].to_owned())
    idx = end
  }
  if idx < args.length() {
    out.push(args[idx:].to_owned())
  }
  out
}
