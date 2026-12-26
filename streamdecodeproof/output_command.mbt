// Recover the witnesses needed by each output rule from the old
// residual. An emission can never be in the middle of a reader.

///|
fn sd_output_mode(path : String, view : String) -> String {
  let ph = "sd_at(\{view},12)"
  if path == "literal" {
    "\{ph} == 8 && sd_at(\{view},108) == 1"
  } else if path == "stored" {
    "\{ph} == 4"
  } else {
    "\{ph} == 9"
  }
}

///|
fn sd_output_command(path : String) -> Unit raise {
  let lit = path == "literal"
  let stored = path == "stored"
  let s = sd_state
  let seed = "(seed : \{bs})"
  let t = "(t : StreamDecState)"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let dd = "(dd : \{sd_ns})"
  let ll = "(ll : \{sd_ns})"
  let h = "(h : \{bs})"
  let part = "(part : \{bs})"
  let p = "(p : Num)"
  let q = "dec_bits(\{t})"
  let ph = if stored {
    "Header"
  } else {
    "Tokens(sd_at(\{s},16) == 1,\{ll},\{dd})"
  }
  let prefix = if stored {
    "sd_header_prefix(state,c,p,\{q},part)"
  } else {
    "sd_token_prefix(state,c,seed,h,\{if lit {"NIL"} else {"part"}},p,\{q},dd,ll)"
  }
  let vars = [p, h] +
    (if lit { [] } else { [part] }) +
    (if stored { [] } else { [ll, dd] })
  let data = "sd_boundary(\{t},\{seed},sd_at(state,44),\{c},\{out},\{h},\{p},\{ph}) && \{prefix} && " +
    (if lit { "out == h" } else { "out == APPEND(h,\{part})" }) +
    (if stored { "" } else { " && sd_alphabets(state,ll,dd)" })
  let ready = "sd_residual(\{s},\{t},\{seed},\{c},\{out}) && \{sd_output_mode(path,s)}"
  let clean = "sd_at(\{s},104) == 0 && sd_at(state,68) == 0 && sd_at(state,76) == 0" +
    (if lit { "" } else { " && sd_at(state,108) == 0" })
  let stmt = @bool.mk_imp(
    tm(ready),
    @bool.mk_conj(
      tm(clean),
      @bool.list_mk_exists(@list.List(vars.map(tm)), tm(data)),
    ),
  )
  let token = "sd_token_prefix(\{s},\{c},\{seed},\{h},\{part},\{p},\{q},\{dd},\{ll})"
  let header = "sd_header_prefix(\{s},\{c},\{p},\{q},\{part})"
  let unfold = (tok : Bool) => {
    let defs = if tok {
      ["sd_token_prefix", "sd_distance_prefix"]
    } else {
      ["sd_header_prefix", "sd_dynamic_prefix", "sd_stored_prefix"]
    }
    let key = tm(if tok { token } else { header })
    let norm = @simp.rewrite_rule(
      ths(
        defs.map(thm) +
        sd_fields(@kernel.assume_rule(tm(sd_output_mode(path, s)))),
      ),
    )(@kernel.assume_rule(key))
    @tactics.strip_assume_tac(
      @simp.rewrite_rule(ths([]))(
        @equal.conv_rule(@calc_num.num_reduce_conv, norm),
      ),
    )
  }
  let yes = seq([
    @logic.subst_only("phase"),
    @logic.have(
      clean + (if lit { " && \{part} == NIL" } else { "" }),
      seq([unfold(!stored), arw([]), @int.asm_arith_tac]),
    ),
    @logic.split_conjs(),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        arw([]),
        seq([
          sd_witness(vars),
          if lit {
            @logic.subst_only("part")
          } else {
            @tactics.all_tac
          },
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(
            @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
          ),
          @tactics.try_tac(@logic.solve(arw([@lists.thm("APPEND_NIL")]))),
          @tactics.first_assum(u => {
            guard @logic.head_name(@kernel.concl(u)) == "sd_token_prefix" else {
              return @tactics.no_tac
            }
            @tactics.accept_tac(
              @bool.conjunct1(
                @simp.pure_once_rewrite_rule(ths([thm("sd_token_prefix")]))(u),
              ),
            )
          }),
        ]),
      ]),
    ),
  ])
  let no = seq([unfold(stored), @int.asm_arith_tac])
  let _ = @logic.lemma_term(
    "sd_output_command_" + path,
    @bool.list_mk_forall(@list.List([s, t, seed, c, out].map(tm)), stmt),
    seq([
      gen,
      rw([thm("sd_residual"), thm("sd_command")]),
      @tactics.thenl(
        @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
        @list.List(if stored { [yes, no] } else { [no, yes] }),
      ),
    ]),
  )
}

///|
fn sd_literal_source() -> Unit raise {
  sd_output_command("literal")
}

///|
fn sd_match_source() -> Unit raise {
  sd_output_command("match")
}

///|
fn sd_stored_source() -> Unit raise {
  sd_output_command("stored")
}
