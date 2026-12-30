// Link the two verified streaming checksum kernels:
// - CRC-32 (funcs 12 & 36) directly from crc32proof::fold_proof()
// - SIMD Adler-32 (func 13) directly from adlerproof::update_proof()

///|
fn sd_adler_machine_rules() -> Unit raise {
  let w = @words.thm
  let _ = lemma(
    "zval",
    "∀ m : Num, m < 4294967296 → val((word(m) : Word[32])) == m",
    seq([
      strip,
      rw([w("VAL_WORD"), w("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
}

///|
fn sd_crc32_raw_contract() -> Contract raise {
  let (pre, post, _, _) = @crc32proof.fold_proof()
  {
    name: "crc32_update_raw",
    index: 14,
    vars: [
      "c : Word[32]",
      "src : Word[32]",
      "off : Word[32]",
      "n : Word[32]",
      "t : Word[32]",
      "input : " + bs,
      "fp : " + rty,
    ],
    pre,
    post,
  }
}

///|
fn sd_crc32_contract() -> Contract raise {
  let f = sd_crc32_raw_contract()
  { ..f, name: "crc32_update", index: 40 }
}

///|
fn sd_crc32_raw_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let (_, _, raw_safe, raw_term) = @crc32proof.fold_proof()
  let (_, goal) = @basics.strip_forall(tm(f.goal()))
  let a = parts(goal)
  let g = tm("sd_spec(\{inst})")
  let rp = a[4]
  let sub = @list.List([
    (g, tm("(G : \{@logic.specs_ty})")),
    (rp, tm("(rp : \{@logic.sassn})")),
  ])
  let safe = normal(@kernel.inst_rule(sub, @bool.spec_all(raw_safe)))
  let term = normal(@kernel.inst_rule(sub, @bool.spec_all(raw_term)))
  let body = Piece::{ safe, term }
  ctx.finish(f, body)
}

///|
fn sd_crc32_wrapper_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let regs = ["c", "src", "off", "n", "t"].map(word)
  let call = ctx.call(body, "crc32_update_raw", f.terms(), regs)
  let args = scalar_piece(
    "crc32_wrap_args",
    body,
    a[5],
    ins[:5].to_owned(),
    call.entry(),
    rws=sd_exp_rws(),
  )
  let end_ = scalar_piece(
    "crc32_wrap_ret",
    body,
    call.exit_(),
    [],
    a[7],
    rws=sd_exp_rws(),
  )
  ctx.finish(f, args.then_(call).then_(end_))
}

///|
fn sd_adler32_contract() -> Contract raise {
  let (pre, post, _, _) = @adlerproof.update_proof()
  {
    name: "adler32_update",
    index: 15,
    vars: [
      "adler : Word[32]",
      "src : Word[32]",
      "off : Word[32]",
      "dst : Word[32]",
      "out : " + bs,
      "upper : Num",
      "zfact : Bool",
      "fp : " + rty,
    ],
    pre,
    post,
  }
}

///|
fn sd_adler32_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let (_, _, raw_safe, raw_term) = @adlerproof.update_proof()
  let (_, goal) = @basics.strip_forall(tm(f.goal()))
  let a = parts(goal)
  let g = tm("sd_spec(\{inst})")
  let rp = a[4]
  let sub = @list.List([
    (g, tm("(G : \{@logic.specs_ty})")),
    (rp, tm("(rp : \{@logic.sassn})")),
  ])
  let safe = normal(@kernel.inst_rule(sub, @bool.spec_all(raw_safe)))
  let term = normal(@kernel.inst_rule(sub, @bool.spec_all(raw_term)))
  let body = Piece::{ safe, term }
  ctx.finish(f, body)
}
