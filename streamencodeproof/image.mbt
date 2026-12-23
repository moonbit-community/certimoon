// Recover the array extents directly from ownership. An empty dictionary
// owns no payload bytes, but the four bytes before its address are live.

///|
let se_mem_ty = "(Limit_t,\{bs})"

///|
fn se_expand_image() -> Array[@kernel.Thm] raise {
  [
    @equal.gsym(thm("region_whole")),
    thm("region_cons"),
    @pair.thm("FST"),
    @pair.thm("SND"),
  ]
}

// Extract the byte limits for one call, including an empty payload.
// Its length cell still ends at the base address.

///|
fn se_owned_range(
  owned : @kernel.Thm,
  count : Int32,
  m : @kernel.Term,
) -> @kernel.Thm raise {
  let mut t = parts(@kernel.concl(owned))
  let prefix = []
  for _ in 0..<count {
    prefix.push(t[0])
    t = parts(t[1])
  }
  let mut tail = t[1]
  for x in prefix.rev() {
    tail = @basics.list_mk_icomb("star", @list.List([x, tail]))
  }
  let fact = @bool.ispecl(
    @list.List(parts(t[0]) + [tail, m]),
    thm("bulk_inside"),
  )
  let need = @basics.dest_imp(@kernel.concl(fact)).0
  let view = @tactics.prove(
    @bool.mk_imp(@kernel.concl(owned), need),
    rw(se_stars()),
  )
  @bool.mp(fact, @bool.mp(view, owned))
}

///|
fn se_array_bounds() -> Unit raise {
  let p = word("p")
  let m = "(m : \{se_mem_ty})"
  let end = "val(word_sub(\{p},word(4)))+4"
  let _ = lemma(
    "se_header_end",
    "∀ p : Word[32], 4 <= val(p) → \{end} == val(p)",
    seq([
      strip,
      rw([@words.thm("VAL_WORD_SUB_CASES")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.asm_arith_tac,
    ]),
  )
  let base = "∀ p : Word[32], ∀ dict : Word[32], ∀ dirty : \{bs}, ∀ data : \{bs}, ∀ outside : \{heap}, ∀ m : \{se_mem_ty}, "
  let image = "region_image([" +
    abi_bytes("p", "dirty") +
    "," +
    abi_bytes("dict", "data") +
    "],outside,m)"
  let list = "(data : \{bs})"
  let _ = lemma(
    "se_array_extents",
    base +
    "4 <= val(dict) && 0 < LENGTH(dirty) && " +
    image +
    " → val(p)+LENGTH(dirty) <= mem_length(m) && val(dict)+LENGTH(data) <= mem_length(m)",
    seq([
      rw(se_expand_image()),
      gen,
      @tactics.disch_then(h => {
        let a = se_fields(h)
        let owned = a[2]
        let expose = (count : Int32) => se_owned_range(owned, count, tm(m))
        let header = @simp.rewrite_rule(
          ths([
            thm("serialise_i32_length"),
            arith("0 < 4"),
            @bool.mp(at("se_header_end", [word("dict")]), a[0]),
          ]),
        )(expose(2))
        seq([
          @tactics.mp_tac(expose(3)),
          @tactics.mp_tac(header),
          @tactics.mp_tac(@bool.mp(expose(1), a[1])),
          @class.asm_cases_tac(tm("LENGTH(\{list}) == 0")),
          @int.asm_arith_tac,
        ])
      }),
    ]),
  )
}

///|
fn se_start_valid() -> Unit raise {
  let small = thm("enc_std_small")
  let _ = lemma(
    "se_abi_sizes",
    "∀ n : Num, ∀ mode : Num, mode <= 2 && se_required(mode) <= n && n < 2147483648 → " +
    "98656 <= n && !word_ilt((word(n) : Word[32]),word(98656)) && !se_small_mode(word(mode),word(n))",
    seq([
      gen,
      rw([thm("se_required"), thm("se_small_mode"), @words.thm("WORD_ILT")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @tactics.disch_tac,
      @logic.split_conjs(),
      have("(mode : Num) < 4294967296", @int.asm_arith_tac),
      @simp.asm_simp_tac(
        ths([small, thm("enc_test"), arith("1 < 4294967296 && 2 < 4294967296")]),
      ),
      @tactics.conv_tac(@words.word_reduce_conv),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "se_abi_config",
    "∀ fmt : Num, ∀ mode : Num, ∀ has : Word[32], " +
    "fmt <= 2 && mode <= 2 && (fmt == 2 → has == word(0)) → !se_bad_config(word(fmt),word(mode),has)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      have(
        "(mode : Num) < 4294967296 && (fmt : Num) < 4294967296", @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      rw([thm("se_bad_config"), thm("val_ugt")]),
      @simp.asm_simp_tac(
        ths([thm("zval"), thm("enc_test"), arith("2 < 4294967296")]),
      ),
      @class.asm_cases_tac(tm("(fmt : Num) == 2")),
      @simp.asm_simp_tac(ths([])),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn se_repacking() -> Unit raise {
  let vars = "∀ idx : Num, ∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, " +
    "∀ outside : \{heap}, ∀ stack : \{vals}, ∀ args : \{vals}, ∀ pre : \{regions}, ∀ post : \{regions}, " +
    "∀ rc : Word[32], ∀ budget : Num, "
  let run = (rs : String) => {
    "se_execution(idx,fs,inst,s,f,j,outside,stack,args," +
    "(status : Word[32]) => (after : \{regions}) => status == rc && after == \{rs},budget)"
  }
  let _ = lemma(
    "se_execution_repack",
    vars +
    "(∀ m : \{se_mem_ty}, region_image(pre,outside,m) == region_image(post,outside,m)) → " +
    "(\{run("pre")} == \{run("post")})",
    seq([
      gen,
      @tactics.disch_tac,
      rw([thm("se_execution")]),
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
      arw([]),
    ]),
  )
}

///|
fn se_join_bytes(xs : Array[String]) -> String {
  if xs.is_empty() {
    return "(NIL : " + bs + ")"
  }
  let i = xs.length() - 1
  xs[:i].to_owned().rev_fold(init=xs[i], (tail, x) => "APPEND(\{x},\{tail})")
}

///|
let image_slots : Array[String] = [
  "header", "leading", "priorhist", "rawslot", "staging", "available", "work", "remaining",
]

///|
fn se_assembled() -> Unit raise {
  let l = @lists.thm
  let _ = lemma(
    "se_put_middle",
    "∀ pre : \{bs}, ∀ old : \{bs}, ∀ tail : \{bs}, ∀ news : \{bs}, ∀ i : Num, " +
    "LENGTH(pre) == i && LENGTH(old) == LENGTH(news) → " +
    "se_put(APPEND(pre,APPEND(old,tail)),i,news) == APPEND(pre,APPEND(news,tail))",
    seq([
      gen,
      @tactics.disch_then(h => {
        let start = @equal.sym(@bool.conjunct1(h))
        let size = @equal.sym(@bool.conjunct2(h))
        rw([
          thm("se_put"),
          start,
          size,
          @equal.gsym(thm("crc_drop_more")),
          thm("store_slice"),
        ])
      }),
    ]),
  )
  let slots = image_slots.map(v => "(\{v} : \{bs})")
  let fmt = "(fmt : Num)"
  let mode = "(mode : Num)"
  let d = "(preset : Option[\{bs}])"
  let hist = "se_history(\{d})"
  let head = "se_header(\{fmt},\{d})"
  let pre = se_join_bytes(slots)
  let rules = []
  for
    (index, pos, now) in [
      (6, "98592", zero_bytes(24)),
      (2, "33024-LENGTH(\{hist})", hist),
      (4, "65792", head),
      (0, "0", "se_initial_header(\{fmt},\{mode},\{d})"),
    ] {
    let args = [
      se_join_bytes(slots[:index].to_owned()),
      slots[index],
      se_join_bytes(slots[index + 1:].to_owned()),
      now,
      pos,
    ]
    let rule = @simp.pure_rewrite_rule(
      ths([@equal.gsym(l("APPEND_ASSOC")), l("APPEND")]),
    )(at("se_put_middle", args))
    rules.push(
      seq([
        @tactics.mp_tac(rule),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([
              rw([
                l("LENGTH_APPEND"),
                l("LENGTH_REPLICATE"),
                l("LENGTH"),
                thm("se_initial_header_length"),
              ]),
              @int.asm_arith_tac,
            ]),
            @tactics.disch_tac,
          ]),
        ),
      ]),
    )
    slots[index] = now
  }
  let vars = image_slots.map(v => "∀ \{v} : \{bs}, ").join("")
  let sizes = "LENGTH(header) == 256 && LENGTH(leading)+LENGTH(priorhist) == 32768 && " +
    "LENGTH(priorhist) == LENGTH(se_history(preset)) && LENGTH(rawslot) == 32768 && " +
    "LENGTH(staging) == LENGTH(se_header(fmt,preset)) && LENGTH(staging)+LENGTH(available) == 32800 && LENGTH(work) == 24"
  let _ = lemma(
    "se_assembled_initial",
    abi_types +
    vars +
    sizes +
    " → " +
    "se_initial(\{pre},fmt,mode,preset) == " +
    se_join_bytes(slots),
    seq([strip] + rules + [arw([thm("se_initial")])]),
    kind="theorem",
  )
}

///|
fn se_cut_parts() -> Unit raise {
  let l = @lists.thm
  let _ = lemma(
    "se_cut_head",
    "∀ xs : \{bs}, ∀ n : Num, n <= LENGTH(xs) → " +
    "(∃ a : \{bs}, ∃ b : \{bs}, xs == APPEND(a,b) && LENGTH(a) == n && LENGTH(b) == LENGTH(xs)-n)",
    seq([
      strip,
      se_witness([
        "take((n : Num),(xs : \{bs}))",
        "drop((n : Num),(xs : \{bs}))",
      ]),
      @simp.asm_simp_tac(
        ths([thm("length_take"), thm("length_drop"), thm("bulk_join")]),
      ),
    ]),
  )
  let lens = [
    "256", "32768-(nh : Num)", "(nh : Num)", "32768", "(np : Num)", "32800-(np : Num)",
    "24",
  ]
  let vars = image_slots.map(v => "(\{v} : \{bs})")
  let sizes = lens.mapi((i, n) => "LENGTH(" + vars[i] + ") == " + n)
  let _ = lemma(
    "se_cut_state",
    "∀ dirty : \{bs}, ∀ nh : Num, ∀ np : Num, 98656 <= LENGTH(dirty) && nh <= 32768 && np <= 32800 → (" +
    image_slots.map(v => "∃ \{v} : \{bs}, ").join("") +
    "dirty == " +
    se_join_bytes(vars) +
    " && " +
    sizes.join(" && ") +
    ")",
    seq(
      [strip] +
      se_cut_steps("(dirty : \{bs})", vars, lens) +
      [se_witness(vars), arw([])],
    ),
  )
  for n in [0, 2, 6, 10] {
    let cuts = if n == 6 {
      ["2", "4"]
    } else if n == 10 {
      ["4", "4", "2"]
    } else if n == 2 {
      ["2"]
    } else {
      []
    }
    let pieces = cuts.mapi((i, k) => {
      if k == "2" {
        "old16"
      } else if n == 6 {
        "oldid"
      } else {
        "prior" + i.to_string()
      }
    })
    let names = pieces.map(x => {
      if x == "old16" {
        x + " : " + bs
      } else {
        x + " : Word[32]"
      }
    })
    let parts = pieces.map(x => {
      if x == "old16" {
        x
      } else {
        "serialise_i32(" + x + ")"
      }
    })
    let extra = if n == 0 { "" } else { " && LENGTH(old16) == 2" }
    let bound = "∀ staging : \{bs}, LENGTH(staging) == \{n} → (" +
      names.map(x => "∃ " + x + ", ").join("") +
      "staging == " +
      se_join_bytes(parts) +
      extra +
      ")"
    let raw = cuts.mapi((i, _) => "(block_\{i} : \{bs})") + ["(unused : \{bs})"]
    let take = cuts.mapi((i, k) => {
      if k == "2" {
        raw[i]
      } else {
        "deserialise_i32(" + raw[i] + ")"
      }
    })
    let empty = if n == 0 { "(staging : \{bs})" } else { "(unused : \{bs})" }
    let _ = lemma(
      "se_cut_pending_\{n}",
      bound,
      seq(
        [strip] +
        se_cut_steps("(staging : \{bs})", raw, cuts) +
        [
          have("LENGTH(\{empty}) == 0", @int.asm_arith_tac),
          @tactics.first_assum(h => {
            @tactics.assume_tac(
              @kernel.eq_mp(@bool.ispec(tm(empty), l("LENGTH_EQ_NIL")), h),
            )
          }),
          se_witness(take),
          @simp.asm_simp_tac(ths([thm("crc_pack_four"), l("APPEND_NIL")])),
        ],
      ),
    )
  }
}

///|
fn se_cut_steps(
  source : String,
  names : Array[String],
  sizes : Array[String],
) -> Array[@tactics.Tactic] raise {
  let cuts = []
  let mut current = source
  for i, k in sizes {
    let tail = if i + 1 == sizes.length() {
      names[i + 1]
    } else {
      "(rest_\{i} : \{bs})"
    }
    cuts.push(
      seq([
        @tactics.mp_tac(at("se_cut_head", [current, k])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @int.asm_arith_tac,
            @tactics.disch_then(
              se_open([names[i], tail], h => @tactics.strip_assume_tac(h)),
            ),
          ]),
        ),
      ]),
    )
    current = tail
  }
  cuts
}
