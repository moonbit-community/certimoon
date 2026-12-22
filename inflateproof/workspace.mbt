///|
pub let ws_ty = "List[Word[32]]"

///|
fn workspace_rules() -> Unit raise {
  let _ = lemma(
    "zroom_star",
    "∀ work : Word[32], ∀ rest : \{hprop}, ∀ h : \{heap}, star(zroom(work),rest,h) == (∃ ws : \{ws_ty}, LENGTH(ws) == 1022 && star(arr(val(work)+8,ws),rest,h))",
    seq([rw([thm("star"), thm("zroom")]), @meson.meson_tac(ths([]))]),
  )
  let _ = lemma(
    "zroom_open",
    "∀ a : \{hprop}, ∀ b : \{hprop}, ∀ c : \{hprop}, ∀ d : \{hprop}, ∀ work : Word[32], ∀ rest : \{hprop}, ∀ h : \{heap}, star(a,star(b,star(c,star(d,star(zroom(work),rest)))),h) == (∃ ws : \{ws_ty}, LENGTH(ws) == 1022 && star(a,star(b,star(c,star(d,star(arr(val(work)+8,ws),rest)))),h))",
    seq([
      gen(),
      @tactics.conv_tac(@equal.once_depth_conv(@logic.focus_region(4))),
      rw([thm("zroom_star")]),
      rw(star_rules()),
    ]),
  )
}

///|
/// The release compiler keeps the constant part of each array address
/// as the load/store immediate. The first two words belong to the ABI.
fn workspace_access() -> Unit raise {
  let addr = lemma(
    "zscratch_address",
    "∀ P : Word[32], ∀ J : Word[32], ∀ off : Num, val(P)+4096 <= 4294967296 && 8 <= off && MOD(off,4) == 0 && DIV(off,4)-2+val(J) < 1022 → val(word_add(P,word_jshl(J,word(2))))+off == val(P)+8+4*(DIV(off,4)-2+val(J))",
    seq([
      strip(),
      @tactics.mp_tac(
        at("array_offset_addr", [
          "(P : Word[32])", "(J : Word[32])", "1024", "(off : Num)",
        ]),
      ),
      @tactics.mp_tac(specialize(@arith.thm("DIVISION"), ["(off : Num)", "4"])),
      calc(),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let ix = "DIV((off : Num),4)-2+val((J : Word[32]))"
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ P : Word[32], ∀ xs : \{ws_ty}, ∀ fp : \{rty}, ∀ J : Word[32], ∀ off : Num, "
  let cond = "val(P)+4096 <= 4294967296 && LENGTH(xs) == 1022 && 8 <= off && MOD(off,4) == 0 && \{ix} < 1022 → "
  let mem = (xs : String) => {
    region(
      "(h : \{heap}) => star(arr(val((P : Word[32]))+8,\{xs}),(fp : \{rty})(gs,ms),h)",
    )
  }
  let front = i32("word_add(P,word_jshl(J,word(2)))")
  let split = "LENGTH((vi : \{ws_ty})) == \{ix}"
  let eq = "(xs : \{ws_ty}) == APPEND((vi : \{ws_ty}),CONS(EL(\{ix},xs),(tail : \{ws_ty})))"
  for store in [false, true] {
    let op = if store { "store" } else { "load" }
    let goal = if store {
      "∀ x : Word[32], \{cond}sl_triple(st(APPEND(v,[\{front},\{i32("x")}]),l,\{mem("xs")}),[Store(T_i32,NONE,0,off)],st(v,l,\{mem("list_update(xs,\{ix},x)")}))"
    } else {
      "\{cond}sl_triple(st(APPEND(v,[\{front}]),l,\{mem("xs")}),[Load(T_i32,NONE,0,off)],st(APPEND(v,[\{i32("EL(\{ix},xs)")}]),l,\{mem("xs")}))"
    }
    let rule = lemma(
      "zarray_" + op,
      vars + goal,
      seq([
        strip(),
        have(
          "∃ vi : \{ws_ty}, ∃ tail : \{ws_ty}, \{split} && \{eq}",
          seq([@tactics.match_mp_tac(thm("split_at")), arw([])]),
        ),
        @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
        @tactics.undisch_then(tm(eq), t => @simp.once_rewrite_tac(ths([t]))),
        @tactics.undisch_then(tm(split), t => {
          seq([
            @tactics.assume_tac(t),
            rw([@equal.gsym(t), thm("el_split"), thm("list_update_split")]),
          ])
        }),
        @tactics.match_mp_tac(thm("st_arr_" + op)),
        asimp([addr]),
      ]),
    )
    let parts = ["a", "b", "c", "d"].map(x => "(" + x + " : " + hprop + ")")
    let focus = @equal.once_depth_conv(@logic.focus_region(4))
    // Move the four preceding regions past the array, maintaining order.
    let args = [
        "(v : List[Value])",
        "(l : List[Value])",
        "(P : Word[32])",
        "(xs : \{ws_ty})",
        region(stars(parts, frame)),
        "(J : Word[32])",
        "(off : Num)",
      ] +
      (if store { ["(x : Word[32])"] } else { [] })
    let step = @equal.beta_rule(specialize(rule, args))
    let pull = @equal.once_depth_conv(t => {
      guard @logic.args_of(t, "star", 2) is Some([a, rest]) &&
        @logic.head_name(a) == "arr" else {
        raise Failure("scratch")
      }
      let mut dest = rest
      let above = []
      for _ in 0..<4 {
        let pair = @basics.strip_comb(dest).1.to_array()
        above.push(pair[0])
        dest = pair[1]
      }
      above.push(a)
      for j = 4; j >= 0; j = j - 1 {
        dest = @basics.list_mk_icomb("star", @list.List([above[j], dest]))
      }
      @equal.sym(focus(dest))
    })
    let step = @equal.conv_rule(
      @equal.rand_conv(
        @equal.thenc(@equal.rator_conv(pull), @equal.rand_conv(pull)),
      ),
      step,
    )
    @logic.record(
      "zws_" + op,
      @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(step)),
    )
    if !store {
      for k in [1, 256] {
        let fixed = @bool.spec(
          tm("(word(\{k}) : Word[32])"),
          @bool.gen(tm("(J : Word[32])"), step),
        )
        @logic.record(
          "zws_const_\{k}",
          @bool.gen_all(@equal.conv_rule(@words.word_reduce_conv, fixed)),
        )
      }
    }
  }
}
