// Verified streaming fast token loop (`fast_loop`, func 3) and its
// dispatcher (`fast_tokens`, func 25).
//
// `fast_loop` is proved in 7 small straight-line/branch fragments inside
// its single outer loop (ranked by `val(cap) - val(out)`).
// `fast_tokens` composes 5 header reads, 2 `fast_root_entry` calls, and
// 1 `fast_loop` call.

///|
let sd_fl_params : Array[String] = ["p", "src", "i", "n", "dst", "off", "cap"]

///|
let sd_fl_cells : Array[Int32] = [0, 4, 40, 44, 48, 52, 56, 60]

///|
let sd_fl_cnames : Array[String] = [
  "c0", "c4", "c40", "c44", "c48", "c52", "c56", "c60",
]

///|
let sd_fl_sbase = "word_add(\{word("src")},\{word("i")})"

///|
let sd_fl_dbase = "word_add(\{word("dst")},\{word("off")})"

///|
let sd_fl_llroot = "word_add(\{word("p")},word(2048))"

///|
let sd_fl_droot = "word_add(\{word("p")},word(3072))"

///|
let sd_fl_ring = "word_add(\{word("p")},word(8192))"

///|
fn sd_fl_mem(
  cs : Array[String],
  ring : String,
  buf : String,
  llroot~ : String = "(llroot : \{bs})",
  droot~ : String = "(droot : \{bs})",
) -> String {
  let cargs = cs.map(word).join(",")
  region([
    "pts(val(\{sd_fl_sbase}),(input : \{bs}))",
    "pts(val(\{sd_fl_llroot}),\{llroot})",
    "pts(val(\{sd_fl_droot}),\{droot})",
    "pts(val(\{sd_fl_ring}),\{ring})",
    "pts(val(\{sd_fl_dbase}),\{buf})",
    "sd_fl_cells_only(\{word("p")},\{cargs})",
  ])
}

///|
fn sd_fl_cells_front(
  cs : Array[String],
  ring : String,
  buf : String,
  llroot~ : String = "(llroot : \{bs})",
  droot~ : String = "(droot : \{bs})",
) -> String {
  let parts_ = sd_fl_cells.mapi((idx, off) => {
      "pts(val(\{word("p")})+\{off},serialise_i32(\{word(cs[idx])}))"
    }) +
    [
      "sd_fl_bufs_only(\{word("p")},\{word("src")},\{word("i")},\{word("dst")},\{word("off")}, (input : \{bs}),\{llroot},\{droot},\{ring},\{buf})",
    ]
  region(parts_)
}

///|
let sd_fl_guard : String = "val(\{word("c0")}) <= val(\{word("n")}) && val(\{word("c4")}) <= val(\{word("cap")}) && " +
  "val(\{word("c52")}) < 8 && val(\{word("c56")}) <= 32768 && val(\{word("c60")}) < 32768 && val(\{word("c44")}) <= 32768 && " +
  "LENGTH((input : \{bs})) == val(n) && LENGTH((buf : \{bs})) == val(cap) && LENGTH((ring : \{bs})) == 32768 && " +
  "val(\{word("p")})+40960 <= 4294967296 && val(\{word("src")})+val(\{word("i")})+val(n) <= 4294967296 && " +
  "val(\{word("dst")})+val(\{word("off")})+val(cap) <= 4294967296 && " +
  "(q0 : Num)+val(c52) == 8*(LENGTH((base : \{bs}))+val(c0)) && " +
  "val(\{word("c48")}) == le_bits(APPEND(base,input),q0,val(c52)) && " +
  "sd_root_valid((llroot : \{bs}),(ll : \{sd_ns}),9) && sd_root_valid((droot : \{bs}),(dd : \{sd_ns}),6)"

///|
fn sd_fl_post_body(llroot : String, droot : String) -> String {
  let zero = "(args == \{values(["word(0)"])} && (\{sd_fl_mem(sd_fl_cnames, "(ring : \{bs})", "(buf : \{bs})", llroot~, droot~)})(gs,ms,h))"
  let cs1 = ["u1", "o1", "word_add(c40,word_sub(o1,c4))", "c44", "h1", "n1", "hi1", "p1"]
  let one = "(args == \{values(["word(1)"])} && " +
    "(∃ k : Num, ∃ u1 : Word[32], ∃ o1 : Word[32], ∃ h1 : Word[32], ∃ n1 : Word[32], ∃ hi1 : Word[32], ∃ p1 : Word[32], ∃ q1 : Num, ∃ r1 : \{bs}, ∃ b1 : \{bs}, " +
    "0 < k && val(c0) <= val(u1) && val(u1) <= val(n) && val(c4) < val(o1) && val(o1) <= val(cap) && " +
    "val(n1) < 8 && val(hi1) <= 32768 && val(p1) < 32768 && (q0 : Num) < q1 && " +
    "q1+val(n1) == 8*(LENGTH((base : \{bs}))+val(u1)) && val(h1) == le_bits(APPEND(base,input),q1,val(n1)) && " +
    "sd_fast_trace(k,(ll : \{sd_ns}),(dd : \{sd_ns}),APPEND(base,input),val(c44),q0,val(c56),val(c60),val(c4),(ring : \{bs}),(buf : \{bs}),q1,val(hi1),val(p1),val(o1),r1,b1) && " +
    "(\{sd_fl_mem(cs1, "r1", "b1", llroot~, droot~)})(gs,ms,h)))"
  "(\{zero}) || (\{one})"
}

///|
fn sd_fast_loop_contract() -> Contract {
  let vars = (sd_fl_params + sd_fl_cnames).map(v => v + " : Word[32]") +
    [
      "base : " + bs,
      "input : " + bs,
      "buf : " + bs,
      "llroot : " + bs,
      "droot : " + bs,
      "ring : " + bs,
      "ll : " + sd_ns,
      "dd : " + sd_ns,
      "q0 : Num",
      "fp : " + rty,
    ]
  let pre = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "args == \{values(sd_fl_params)} && (\{sd_fl_guard}) && (\{sd_fl_mem(sd_fl_cnames, "(ring : \{bs})", "(buf : \{bs})")})(gs,ms,h)"
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    sd_fl_post_body("(llroot : \{bs})", "(droot : \{bs})")
  { name: "fast_loop", index: 3, vars, pre, post }
}

///|
/// Derived memory.copy rules for in-ring disjoint doubling copy and ring->dst copy.
fn sd_fl_copy_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let ring = "(ring : \{bs})"
  let buf = "(buf : \{bs})"
  let base = word("base")
  let cur = word("cur")
  let rpos = word("rpos")
  let k = word("k")
  let v = "(v : List[Value])"
  let lc = "(lc : List[Value])"
  // 1. Disjoint self-copy inside `ring`: copy `val(k)` bytes from `src_off` to `dst_off`
  //    where `src_off + val(k) <= dst_off` and `dst_off + val(k) <= LENGTH(ring)`.
  let src_off = "(so : Num)"
  let dst_off = "(do_ : Num)"
  let spliced = "APPEND(take(\{dst_off},\{ring}),APPEND(take(val(\{k}),drop(\{src_off},\{ring})),drop(val(k),drop(do_,ring))))"
  let pre_m = region(["pts(val(\{base}),\{ring})"])
  let post_m = region(["pts(val(\{base}),\{spliced})"])
  let mid = "take(\{dst_off}-(\{src_off}+val(\{k})),drop(\{src_off}+val(k),\{ring}))"
  let sdata = "take(val(\{k}),drop(\{src_off},\{ring}))"
  let ddata = "take(val(\{k}),drop(\{dst_off},\{ring}))"
  let head = "take(\{src_off},\{ring})"
  let tail = "drop(val(\{k}),drop(\{dst_off},\{ring}))"
  let side = region([
    "pts(val(\{base}),\{head})",
    "pts(val(\{base})+\{src_off}+val(\{k}),\{mid})",
    "pts(val(\{base})+\{dst_off}+val(\{k}),\{tail})",
  ])
  let _ = lemma(
    "sd_fl_ring_copy",
    "∀ v : List[Value], ∀ lc : List[Value], ∀ base : Word[32], ∀ cur : Word[32], ∀ rpos : Word[32], ∀ k : Word[32], ∀ ring : \{bs}, ∀ so : Num, ∀ do_ : Num, ∀ fp : \{rty}, " +
    "0 < val(k) && so+val(k) <= do_ && do_+val(k) <= LENGTH(ring) && val(base)+LENGTH(ring) <= 4294967296 && " +
    "val(rpos) == val(base)+so && val(cur) == val(base)+do_ → " +
    "sl_triple(st(APPEND(v,\{values(["cur","rpos","k"])}),lc,\{pre_m}),[Memory_copy],st(v,lc,\{post_m}))",
    seq([
      strip,
      @tactics.mp_tac(
        at("st_memory_copy_nonempty", [cur, rpos, k, v, lc, ddata, sdata, side]),
      ),
      @logic.have(
        "LENGTH(\{sdata}) == val(\{k}) && LENGTH(\{ddata}) == val(k) && LENGTH(\{head}) == \{src_off} && LENGTH(\{mid}) == \{dst_off}-(so+val(k))",
        seq([
          sd_fact("length_take", ["drop(\{src_off},\{ring})", "val(\{k})"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
          sd_fact("length_take", ["drop(\{dst_off},\{ring})", "val(\{k})"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
          sd_fact("length_take", [ring, src_off], @int.asm_arith_tac),
          sd_fact("length_take", ["drop(\{src_off}+val(\{k}),\{ring})", "\{dst_off}-(\{src_off}+val(\{k}))"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
          arw([]),
        ]),
      ),
      @logic.have(
        "\{ring} == APPEND(\{head},APPEND(\{sdata},APPEND(\{mid},APPEND(\{ddata},\{tail})))) && " +
        "\{spliced} == APPEND(\{head},APPEND(\{sdata},APPEND(\{mid},APPEND(\{sdata},\{tail}))))",
        seq([
          sd_fact("length_take", [ring, dst_off], @int.asm_arith_tac),
          @logic.have(
            "take(\{src_off},take(\{dst_off},\{ring})) == \{head}",
            seq([
              rw([l("LIST_EQ")]),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  seq([
                    sd_fact("length_take", ["take(\{dst_off},\{ring})", src_off], @int.asm_arith_tac),
                    arw([]),
                  ]),
                  seq([
                    @tactics.x_gen_tac(tm("(i : Num)")),
                    @tactics.disch_tac,
                    sd_fact("el_take", ["take(\{dst_off},\{ring})", src_off, "(i : Num)"], @int.asm_arith_tac),
                    sd_fact("el_take", [ring, dst_off, "(i : Num)"], @int.asm_arith_tac),
                    sd_fact("el_take", [ring, src_off, "(i : Num)"], @int.asm_arith_tac),
                    arw([]),
                  ]),
                ]),
              ),
            ]),
          ),
          @logic.have(
            "take(val(\{k}),drop(\{src_off},take(\{dst_off},\{ring}))) == \{sdata}",
            seq([
              rw([l("LIST_EQ")]),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  seq([
                    sd_fact("length_take", ["drop(\{src_off},take(\{dst_off},\{ring}))", "val(\{k})"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                    arw([]),
                  ]),
                  seq([
                    @tactics.x_gen_tac(tm("(i : Num)")),
                    @tactics.disch_tac,
                    sd_fact("el_take", ["drop(\{src_off},take(\{dst_off},\{ring}))", "val(\{k})", "(i : Num)"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                    sd_fact("el_drop", ["take(\{dst_off},\{ring})", src_off, "(i : Num)"], @int.asm_arith_tac),
                    sd_fact("el_take", [ring, dst_off, "\{src_off}+(i : Num)"], @int.asm_arith_tac),
                    sd_fact("el_take", ["drop(\{src_off},\{ring})", "val(\{k})", "(i : Num)"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                    sd_fact("el_drop", [ring, src_off, "(i : Num)"], @int.asm_arith_tac),
                    arw([]),
                  ]),
                ]),
              ),
            ]),
          ),
          @logic.have(
            "drop(val(\{k}),drop(\{src_off},take(\{dst_off},\{ring}))) == \{mid}",
            seq([
              rw([l("LIST_EQ")]),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
                  seq([
                    @tactics.x_gen_tac(tm("(i : Num)")),
                    @tactics.disch_tac,
                    sd_fact("el_drop", ["drop(\{src_off},take(\{dst_off},\{ring}))", "val(\{k})", "(i : Num)"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                    sd_fact("el_drop", ["take(\{dst_off},\{ring})", src_off, "val(\{k})+(i : Num)"], @int.asm_arith_tac),
                    sd_fact("el_take", [ring, dst_off, "\{src_off}+(val(\{k})+(i : Num))"], @int.asm_arith_tac),
                    sd_fact("el_take", ["drop(\{src_off}+val(\{k}),\{ring})", "\{dst_off}-(\{src_off}+val(\{k}))", "(i : Num)"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                    sd_fact("el_drop", [ring, "\{src_off}+val(\{k})", "(i : Num)"], @int.asm_arith_tac),
                    @logic.have("\{src_off}+(val(\{k})+(i : Num)) == (\{src_off}+val(k))+i", @int.arith_tac),
                    arw([]),
                  ]),
                ]),
              ),
            ]),
          ),
          @logic.have(
            "take(\{dst_off},\{ring}) == APPEND(\{head},APPEND(\{sdata},\{mid}))",
            seq([
              @tactics.mp_tac(at("bulk_join", ["take(\{dst_off},\{ring})", src_off])),
              @tactics.mp_tac(at("bulk_join", ["drop(\{src_off},take(\{dst_off},\{ring}))", "val(\{k})"])),
              @tactics.disch_then(j4 => {
                @tactics.disch_then(j3 => {
                  seq([
                    @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([@equal.sym(j3)])))),
                    @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.pure_once_rewrite_conv(ths([@equal.sym(j4)]))))),
                    arw([]),
                  ])
                })
              }),
            ]),
          ),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              seq([
                @tactics.mp_tac(at("bulk_join", [ring, dst_off])),
                @tactics.mp_tac(at("bulk_join", ["drop(\{dst_off},\{ring})", "val(\{k})"])),
                @tactics.disch_then(j2 => {
                  @tactics.disch_then(j1 => {
                    seq([
                      @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([@equal.sym(j1)])))),
                      @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.pure_once_rewrite_conv(ths([@equal.sym(j2)]))))),
                      arw([l("APPEND_ASSOC")]),
                    ])
                  })
                }),
              ]),
              arw([l("APPEND_ASSOC")]),
            ]),
          ),
        ]),
      ),
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
      ),
      @logic.have(
        "val(\{base})+\{src_off}+val(\{k})+(\{dst_off}-(so+val(k))) == val(base)+do_ && " +
        "val(base)+so+val(k)+(do_-(so+val(k)))+val(k) == val(base)+do_+val(k)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @logic.have(
        "(\{pre_m}) == ((gs : List[Value]) => (ms : Num) => star(pts(val(\{cur}),\{ddata}),star(pts(val(\{rpos}),\{sdata}),(\{side})(gs,ms)))) && " +
        "(\{post_m}) == ((gs : List[Value]) => (ms : Num) => star(pts(val(\{cur}),\{sdata}),star(pts(val(\{rpos}),\{sdata}),(\{side})(gs,ms))))",
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              @tactics.undisch_tac(
                tm("\{ring} == APPEND(\{head},APPEND(\{sdata},APPEND(\{mid},APPEND(\{ddata},\{tail}))))"),
              ),
              @tactics.disch_then(req => {
                seq([
                  rw([@class.thm("FUN_EQ_THM")]),
                  gen,
                  @tactics.conv_tac(sd_beta()),
                  @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([req])))),
                  arw([thm("pts_split"), a("ADD_ASSOC")]),
                  @simp.simp_tac(ths(sd_stars())),
                ])
              }),
            ]),
            seq([
              @tactics.undisch_tac(
                tm("\{spliced} == APPEND(\{head},APPEND(\{sdata},APPEND(\{mid},APPEND(\{sdata},\{tail}))))"),
              ),
              @tactics.disch_then(seq_ => {
                seq([
                  rw([@class.thm("FUN_EQ_THM")]),
                  gen,
                  @tactics.conv_tac(sd_beta()),
                  @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([seq_])))),
                  arw([thm("pts_split"), a("ADD_ASSOC")]),
                  @simp.simp_tac(ths(sd_stars())),
                ])
              }),
            ]),
          ]),
        ),
      ),
      @tactics.pop_assum(eqs => seq([
        @simp.pure_once_rewrite_tac(ths([@bool.conjunct1(eqs), @bool.conjunct2(eqs)])),
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ])),
    ]),
  )
  // 2. Ring -> dst slice copy: copy `val(k)` bytes from `ring + pos` to `dbase + out`.
  let dbase = word("dbase")
  let dp = word("dp")
  let sp = word("sp")
  let pos = "(pos : Num)"
  let out = "(out : Num)"
  let buf_next = "APPEND(take(\{out},\{buf}),APPEND(take(val(\{k}),drop(\{pos},\{ring})),drop(val(k),drop(out,buf))))"
  let pre2 = region(["pts(val(\{base}),\{ring})", "pts(val(\{dbase}),\{buf})"])
  let post2 = region(["pts(val(\{base}),\{ring})", "pts(val(\{dbase}),\{buf_next})"])
  let sdata2 = "take(val(\{k}),drop(\{pos},\{ring}))"
  let ddata2 = "take(val(\{k}),drop(\{out},\{buf}))"
  let r_side = region([
    "pts(val(\{base}),take(\{pos},\{ring}))",
    "pts(val(\{base})+\{pos}+val(\{k}),drop(val(k),drop(pos,ring)))",
    "pts(val(\{dbase}),take(\{out},\{buf}))",
    "pts(val(\{dbase})+\{out}+val(\{k}),drop(val(k),drop(out,buf)))",
  ])
  let _ = lemma(
    "sd_fl_dst_copy",
    "∀ v : List[Value], ∀ lc : List[Value], ∀ base : Word[32], ∀ dbase : Word[32], ∀ dp : Word[32], ∀ sp : Word[32], ∀ k : Word[32], ∀ ring : \{bs}, ∀ buf : \{bs}, ∀ pos : Num, ∀ out : Num, ∀ fp : \{rty}, " +
    "0 < val(k) && pos+val(k) <= LENGTH(ring) && out+val(k) <= LENGTH(buf) && " +
    "val(base)+LENGTH(ring) <= 4294967296 && val(dbase)+LENGTH(buf) <= 4294967296 && " +
    "val(sp) == val(base)+pos && val(dp) == val(dbase)+out → " +
    "sl_triple(st(APPEND(v,\{values(["dp","sp","k"])}),lc,\{pre2}),[Memory_copy],st(v,lc,\{post2}))",
    seq([
      strip,
      @tactics.mp_tac(
        at("st_memory_copy_nonempty", [dp, sp, k, v, lc, ddata2, sdata2, r_side]),
      ),
      @logic.have(
        "LENGTH(\{sdata2}) == val(\{k}) && LENGTH(\{ddata2}) == val(k)",
        seq([
          @tactics.conj_tac,
          @tactics.match_mp_tac(thm("length_take")),
          rw([thm("length_drop")]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
      ),
      sd_fact("bulk_focus", ["val(\{base})", ring, pos, "val(\{k})"], @int.asm_arith_tac),
      sd_fact("bulk_focus", ["val(\{dbase})", buf, out, "val(\{k})"], @int.asm_arith_tac),
      sd_fact("bulk_splice", ["val(\{dbase})", buf, out, "val(\{k})", sdata2], @int.asm_arith_tac),
      @logic.have(
        "(\{pre2}) == ((gs : List[Value]) => (ms : Num) => star(pts(val(\{dp}),\{ddata2}),star(pts(val(\{sp}),\{sdata2}),(\{r_side})(gs,ms)))) && " +
        "(\{post2}) == ((gs : List[Value]) => (ms : Num) => star(pts(val(\{dp}),\{sdata2}),star(pts(val(\{sp}),\{sdata2}),(\{r_side})(gs,ms))))",
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              @tactics.undisch_tac(tm("pts(val(\{base}),\{ring}) == star(pts(val(\{base})+\{pos},\{sdata2}),star(pts(val(\{base}),take(\{pos},\{ring})),pts(val(\{base})+\{pos}+val(\{k}),drop(val(\{k}),drop(\{pos},\{ring})))))")),
              @tactics.undisch_tac(tm("pts(val(\{dbase}),\{buf}) == star(pts(val(\{dbase})+\{out},\{ddata2}),star(pts(val(\{dbase}),take(\{out},\{buf})),pts(val(\{dbase})+\{out}+val(\{k}),drop(val(\{k}),drop(\{out},\{buf})))))")),
              @tactics.disch_then(bf2 => {
                @tactics.disch_then(bf1 => {
                  seq([
                    rw([@class.thm("FUN_EQ_THM")]),
                    gen,
                    @tactics.conv_tac(sd_beta()),
                    @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([bf1])))),
                    @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([bf2])))),
                    arw([a("ADD_ASSOC")]),
                    @simp.simp_tac(ths(sd_stars())),
                  ])
                })
              }),
            ]),
            seq([
              @tactics.undisch_tac(tm("pts(val(\{base}),\{ring}) == star(pts(val(\{base})+\{pos},\{sdata2}),star(pts(val(\{base}),take(\{pos},\{ring})),pts(val(\{base})+\{pos}+val(\{k}),drop(val(\{k}),drop(\{pos},\{ring})))))")),
              @tactics.undisch_tac(tm("pts(val(\{dbase}),\{buf_next}) == star(pts(val(\{dbase})+\{out},\{sdata2}),star(pts(val(\{dbase}),take(\{out},\{buf})),pts(val(\{dbase})+\{out}+val(\{k}),drop(val(\{k}),drop(\{out},\{buf})))))")),
              @tactics.disch_then(bs2 => {
                @tactics.disch_then(bf1 => {
                  seq([
                    rw([@class.thm("FUN_EQ_THM")]),
                    gen,
                    @tactics.conv_tac(sd_beta()),
                    @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([bf1])))),
                    @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([bs2])))),
                    arw([a("ADD_ASSOC")]),
                    @simp.simp_tac(ths(sd_stars())),
                  ])
                })
              }),
            ]),
          ]),
        ),
      ),
      @tactics.pop_assum(eqs => seq([
        @simp.pure_once_rewrite_tac(ths([@bool.conjunct1(eqs), @bool.conjunct2(eqs)])),
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ])),
    ]),
  )
  // General left-frame wrapper for positioning extra_rules at arbitrary `star` slots.
  let _ = lemma(
    "sd_wrap_star",
    "∀ v : List[Value], ∀ l : List[Value], ∀ v1 : List[Value], ∀ l1 : List[Value], ∀ bs : List[B_e], ∀ m : \{rty}, ∀ m1 : \{rty}, ∀ q : (\{heap}) -> Bool, " +
    "sl_triple(st(v,l,m),bs,st(v1,l1,m1)) → " +
    "sl_triple(st(v,l,(gs : List[Value]) => (ms : Num) => star(q,m(gs,ms))),bs,st(v1,l1,(gs : List[Value]) => (ms : Num) => star(q,m1(gs,ms))))",
    seq([
      strip,
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm("st((v : List[Value]),(l : List[Value]),(m : \{rty}))"),
            tm("(bs : List[B_e])"),
            tm("st((v1 : List[Value]),(l1 : List[Value]),(m1 : \{rty}))"),
            tm("(q : (\{heap}) -> Bool)"),
          ]),
          thm("sl_frame"),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@tactics.first_assum(t => @tactics.accept_tac(t)), @tactics.disch_tac]),
      ),
      @logic.have(
        "st((v : List[Value]),(l : List[Value]),(gs : List[Value]) => (ms : Num) => star((q : (\{heap}) -> Bool),(m : \{rty})(gs,ms))) == " +
        "((vs : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => star(st(v,l,m,vs,ls,gs,ms),q)) && " +
        "st((v1 : List[Value]),(l1 : List[Value]),(gs : List[Value]) => (ms : Num) => star(q,(m1 : \{rty})(gs,ms))) == " +
        "((vs : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => star(st(v1,l1,m1,vs,ls,gs,ms),q))",
        seq([
          @tactics.conj_tac,
          rw([@class.thm("FUN_EQ_THM")]),
          @tactics.x_gen_tac(tm("(vs : List[Value])")),
          @tactics.x_gen_tac(tm("(ls : List[Value])")),
          @tactics.x_gen_tac(tm("(gs : List[Value])")),
          @tactics.x_gen_tac(tm("(ms : Num)")),
          @tactics.x_gen_tac(tm("(h : \{heap})")),
          @tactics.conv_tac(sd_beta()),
          @logic.have(
            "∀ vv : List[Value], ∀ ll : List[Value], ∀ mm : \{rty}, st(vv,ll,mm,vs,ls,gs,ms) == ((h1 : \{heap}) => vs == vv && ls == ll && mm(gs,ms,h1))",
            rw([@class.thm("FUN_EQ_THM"), thm("st")]),
          ),
          arw([thm("st"), thm("star_pure"), @class.thm("ETA_AX")]),
          @simp.simp_tac(ths([thm("star_comm")])),
        ]),
      ),
      arw([]),
    ]),
  )
  let wrap_slot = (name : String, n : Int, base_rule : @kernel.Thm) => {
    let th0 = @bool.spec_all(base_rule)
    let c = @kernel.concl(th0)
    let (has_hyp, hyp_t, body0) = if @basics.is_imp(c) {
      let (h, _) = @basics.dest_imp(c)
      (true, h, @bool.undisch(th0))
    } else {
      (false, tm("true"), th0)
    }
    let mut body_th = body0
    for idx = 0; idx < n; idx = idx + 1 {
      let q = tm("(q_sl_\{idx} : (\{heap}) -> Bool)")
      let pa = parts(@kernel.concl(body_th))
      let pre_a = parts(pa[0])
      let post_a = parts(pa[2])
      let step = @bool.ispecl(
        @list.List([pre_a[0], pre_a[1], post_a[0], post_a[1], pa[1], pre_a[2], post_a[2], q]),
        thm("sd_wrap_star"),
      )
      body_th = normal(@bool.mp(step, body_th))
    }
    let wrapped = if has_hyp { @bool.disch(hyp_t, body_th) } else { body_th }
    @logic.record(name, @bool.gen_all(wrapped))
  }
  for pair in [(32767, 15, "sd_fl_and32767"), (511, 9, "sd_fl_and511"), (63, 6, "sd_fl_and63"), (15, 4, "sd_fl_and15"), (7, 3, "sd_fl_and7")] {
    let (m, k_, nm) = pair
    let _ = lemma(
      nm,
      "∀ x : Word[32], val(word_and(x,word(\{m}))) == MOD(val(x),EXP(2,\{k_}))",
      seq([
        gen,
        @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@equal.rand_conv(@simp.pure_once_rewrite_conv(ths([@equal.sym(arith("EXP(2,\{k_})-1 == \{m}"))])))))),
        rw([thm("val_low_mask")]),
      ]),
    )
  }
  let _ = lemma(
    "sd_fl_zx8",
    "∀ b : Word[8], (word_zx((word_zx(b) : Word[32])) : Word[8]) == b",
    seq([
      gen,
      @tactics.accept_tac(
        @words.bitblast_rule(
          tm("(word_zx((word_zx((b : Word[8])) : Word[32])) : Word[8]) == b"),
        ),
      ),
    ]),
  )
  let _ = lemma(
    "sd_fl_ring_copy_u",
    "∀ v : List[Value], ∀ lc : List[Value], ∀ base : Word[32], ∀ cur : Word[32], ∀ rpos : Word[32], ∀ k : Word[32], ∀ ring : \{bs}, ∀ fp : \{rty}, " +
    "0 < val(k) && val(base) <= val(rpos) && val(rpos)+val(k) <= val(cur) && val(cur)+val(k) <= val(base)+LENGTH(ring) && val(base)+LENGTH(ring) <= 4294967296 → " +
    "sl_triple(st(APPEND(v,\{values(["cur","rpos","k"])}),lc,\{pre_m}),[Memory_copy],st(v,lc,\{region(["pts(val(\{base}),APPEND(take(val(\{cur})-val(\{base}),\{ring}),APPEND(take(val(\{k}),drop(val(\{rpos})-val(\{base}),\{ring})),drop(val(k),drop(val(cur)-val(base),ring)))))"])}))",
    seq([
      strip,
      @tactics.mp_tac(
        at("sd_fl_ring_copy", [
          v, lc, base, cur, rpos, k, ring,
          "val(\{rpos})-val(\{base})", "val(\{cur})-val(\{base})", "(fp : \{rty})",
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.accept_tac(t))]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_fl_dst_copy_u",
    "∀ v : List[Value], ∀ lc : List[Value], ∀ base : Word[32], ∀ dbase : Word[32], ∀ dp : Word[32], ∀ sp : Word[32], ∀ k : Word[32], ∀ ring : \{bs}, ∀ buf : \{bs}, ∀ fp : \{rty}, " +
    "0 < val(k) && val(base) <= val(sp) && val(sp)+val(k) <= val(base)+LENGTH(ring) && val(dbase) <= val(dp) && val(dp)+val(k) <= val(dbase)+LENGTH(buf) && val(base)+LENGTH(ring) <= 4294967296 && val(dbase)+LENGTH(buf) <= 4294967296 → " +
    "sl_triple(st(APPEND(v,\{values(["dp","sp","k"])}),lc,\{pre2}),[Memory_copy],st(v,lc,\{region(["pts(val(\{base}),\{ring})", "pts(val(\{dbase}),APPEND(take(val(\{dp})-val(\{dbase}),\{buf}),APPEND(take(val(\{k}),drop(val(\{sp})-val(\{base}),\{ring})),drop(val(k),drop(val(dp)-val(dbase),buf)))))"])}))",
    seq([
      strip,
      @tactics.mp_tac(
        at("sd_fl_dst_copy", [
          v, lc, base, dbase, dp, sp, k, ring, buf,
          "val(\{sp})-val(\{base})", "val(\{dp})-val(\{dbase})", "(fp : \{rty})",
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.accept_tac(t))]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_fl_ring_mod",
    "∀ p : Num, p < 32768 → ring_next(p) == MOD(p+1,32768)",
    seq([
      strip,
      rw([thm("ring_next")]),
      @class.cond_cases_tac,
      @tactics.first(
        @list.List([
          @logic.solve(seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm("(p : Num)+1"), tm("32768")]), @arith.thm("MOD_LT"))), @int.asm_arith_tac])),
          @logic.solve(seq([@logic.have("(p : Num)+1 == 32768", @int.asm_arith_tac), arw([]), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([])])),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_fl_emit1",
    "∀ o : Word[32], ∀ p : Word[32], ∀ x : Word[32], ∀ r : \{bs}, ∀ b : \{bs}, " +
    "sd_emit_run(1,o,p,word(0),x,r,b) == (list_update(r,val(p),word_zx(x)),list_update(b,val(o),word_zx(x)))",
    seq([
      gen,
      @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([arith("1 == SUC(0)")])))),
      rw([thm("sd_emit_run"), thm("sd_emit_byte")]),
    ]),
  )
  let _ = lemma(
    "sd_fl_emit_run_x",
    "∀ k : Num, ∀ o : Word[32], ∀ p : Word[32], ∀ d : Word[32], ∀ x : Word[32], ∀ y : Word[32], ∀ r : \{bs}, ∀ b : \{bs}, " +
    "!(d == word(0)) → sd_emit_run(k,o,p,d,x,r,b) == sd_emit_run(k,o,p,d,y,r,b)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([strip, rw([thm("sd_emit_run")])]),
        seq([strip, arw([thm("sd_emit_run"), thm("sd_emit_byte")])]),
      ]),
    ),
  )
  let swap_add = (rule : @kernel.Thm) => {
    let swap = @words.word_rule(
      tm("word_add((p : Word[32]),(j : Word[32])) == word_add(j,p)"),
    )
    @equal.conv_rule(@equal.once_depth_conv(@simp.rewr_conv(swap)), rule)
  }
  @logic.record("sd_fl_in_load16_c", swap_add(thm("sd_table_load16")))
  @logic.record("sd_fl_in_load32_c", swap_add(thm("sd_table_load32")))
  wrap_slot("sd_fl_ll_load16", 1, thm("sd_table_load16"))
  wrap_slot("sd_fl_dd_load16", 2, thm("sd_table_load16"))
  wrap_slot("sd_fl_ring_load8", 3, thm("st_load_byte_at"))
  wrap_slot("sd_fl_ring_store8", 3, thm("st_store_byte_at"))
  wrap_slot("sd_fl_ring_store8_c", 3, swap_add(thm("st_store_byte_at")))
  wrap_slot("sd_fl_ring_copy3", 3, thm("sd_fl_ring_copy_u"))
  wrap_slot("sd_fl_dst_copy3", 3, thm("sd_fl_dst_copy_u"))
  wrap_slot("sd_fl_dst_store8", 4, thm("st_store_byte_at"))
  wrap_slot("sd_fl_dst_store8_c", 4, swap_add(thm("st_store_byte_at")))
}

fn fl_view(
  locs : Array[String],
  fact : String,
  stack~ : Array[String] = [],
  r~ : String = "(r1 : \{bs})",
  b~ : String = "(b1 : \{bs})",
) -> String {
  let mem = sd_fl_mem(sd_fl_cnames, r, b)
  "\{state_lambda}((\{sd_fl_guard}) && (\{fact})) && st(\{values(stack)},\{values(locs)},\{mem})(vs,lc,gs,ms,h)"
}

fn fl_st(
  locs : Array[String],
  fact : String,
  r~ : String = "(r1 : \{bs})",
  b~ : String = "(b1 : \{bs})",
) -> String {
  let mem = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "((\{sd_fl_guard}) && (\{fact})) && (\{sd_fl_mem(sd_fl_cnames, r, b)})(gs,ms,h)"
  "st(NIL,\{values(locs)},\{mem})"
}

///|
fn sd_sc_type(n : Int) -> String {
  if n == 1 {
    "Word[32]"
  } else {
    let m = n / 2
    "(\{sd_sc_type(m)},\{sd_sc_type(n - m)})"
  }
}

///|
fn sd_sc_pack(xs : Array[String]) -> String {
  if xs.length() == 1 {
    word(xs[0])
  } else {
    let m = xs.length() / 2
    "(\{sd_sc_pack(xs[:m].to_owned())},\{sd_sc_pack(xs[m:].to_owned())})"
  }
}

///|
fn sd_sc_proj(root : String, n : Int, idx : Int) -> String {
  if n == 1 {
    root
  } else {
    let m = n / 2
    if idx < m {
      sd_sc_proj("FST(\{root})", m, idx)
    } else {
      sd_sc_proj("SND(\{root})", n - m, idx - m)
    }
  }
}

///|
/// Register the 7-fragment proof of `fast_loop` (func 3).
fn sd_fast_loop_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  sd_fl_copy_rules()
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let tok_loop = ins[42]
  assert_eq(@logic.head_name(tok_loop), "Loop")
  let tok_block = @basics.dest_list(@kernel.rand(tok_loop)).to_array()[0]
  assert_eq(@logic.head_name(tok_block), "Block")
  let blk = @basics.dest_list(@kernel.rand(tok_block)).to_array()
  // Locals 7..36 (30 locals):
  //  7:nbits 8:pos 9:sym 10:out 11:hist 12:bitbuf 13:used 14:mlen 15:w 16:mdist
  //  17:rem 18:ring_ptr 19:ent 20:dsym 21:tot 22:avail 23:dbase 24:peek 25:cur
  //  26:chunk 27:out0 28:sbase 29:lk 30:dk 31:win 32:llroot 33:droot 34:nextw
  //  35:d 36:rpos
  let sc_ty = sd_sc_type(17)
  let sc_var = "(sc : \{sc_ty})"
  let sc_at = (idx : Int) => sd_sc_proj(sc_var, 17, idx)
  let (s_sym, s_mlen, s_w, s_mdist, s_remw, s_ent, s_dsym, s_tot, s_avail, s_peek, s_cur, s_chunk, s_lk, s_dk, s_nextw, s_d_, s_rpos) = (
    sc_at(0), sc_at(1), sc_at(2), sc_at(3), sc_at(4), sc_at(5), sc_at(6), sc_at(7),
    sc_at(8), sc_at(9), sc_at(10), sc_at(11), sc_at(12), sc_at(13), sc_at(14), sc_at(15), sc_at(16),
  )
  let sc_all = Array::makei(17, sc_at)
  let sc_with = (updates : Array[(Int, String)]) => {
    let arr = sc_all.copy()
    for u in updates {
      arr[u.0] = u.1
    }
    sd_sc_pack(arr)
  }
  let fl_state_vars = [
    "k : Num",
    "q1 : Num",
    "r1 : " + bs,
    "b1 : " + bs,
    "nbits : Word[32]",
    "pos : Word[32]",
    "out : Word[32]",
    "hist : Word[32]",
    "bitbuf : Word[32]",
    "used : Word[32]",
    "sc : " + sc_ty,
  ]
  let fl_state_terms = fl_state_vars.map(v => "(\{v})")
  let mk_locs = (
    nbits : String,
    pos : String,
    sym : String,
    out : String,
    hist : String,
    bitbuf : String,
    used : String,
    mlen : String,
    w : String,
    mdist : String,
    rem : String,
    ent : String,
    dsym : String,
    tot : String,
    avail : String,
    peek : String,
    cur : String,
    chunk : String,
    lk : String,
    dk : String,
    nextw : String,
    d_ : String,
    rpos : String,
  ) => {
    sd_fl_params +
    [
      nbits, pos, sym, out, hist, bitbuf, used, mlen, w, mdist, rem, sd_fl_ring,
      ent, dsym, tot, avail, sd_fl_dbase, peek, cur, chunk, "c4", sd_fl_sbase,
      lk, dk, "c44", sd_fl_llroot, sd_fl_droot, nextw, d_, rpos,
    ]
  }
  let std_locs = mk_locs(
    "nbits", "pos", s_sym, "out", "hist", "bitbuf", "used", s_mlen, s_w, s_mdist,
    s_remw, s_ent, s_dsym, s_tot, s_avail, s_peek, s_cur, s_chunk, s_lk, s_dk,
    s_nextw, s_d_, s_rpos,
  )
  let _ = (sc_with, s_sym, s_mlen, s_w, s_mdist, s_remw, s_ent, s_dsym, s_tot, s_avail, s_peek, s_cur, s_chunk, s_lk, s_dk, s_nextw, s_d_, s_rpos)
  let fl_inv_fact = "val(used) <= val(n) && val(c4) <= val(out) && val(out) <= val(cap) && " +
    "val(nbits) <= 31 && val(hist) <= 32768 && val(pos) < 32768 && " +
    "(q1 : Num)+val(nbits) == 8*(LENGTH((base : \{bs}))+val(used)) && " +
    "val(bitbuf) == le_bits(APPEND(base,input),q1,val(nbits)) && " +
    "LENGTH((r1 : \{bs})) == 32768 && LENGTH((b1 : \{bs})) == val(cap) && " +
    "sd_fast_trace((k : Num),(ll : \{sd_ns}),(dd : \{sd_ns}),APPEND(base,input),val(c44),(q0 : Num),val(c56),val(c60),val(c4),(ring : \{bs}),(buf : \{bs}),q1,val(hist),val(pos),val(out),r1,b1)"
  let fl_ex = (fact : String) => {
    let mem = sd_fl_mem(sd_fl_cnames, "(r1 : \{bs})", "(b1 : \{bs})")
    let qs = fl_state_vars.map(x => "∃ \{x}, ").join("")
    "\{state_lambda}\{qs}((\{sd_fl_guard}) && (\{fact})) && st(NIL,\{values(std_locs)},\{mem})(vs,lc,gs,ms,h)"
  }
  let fl_rws = [
    thm("sd_fl_ring_sub"),
    thm("sd_shl1_val"),
    thm("sd_shl_1"),
    thm("wasm_bool_zero"),
    thm("val_add_nowrap"),
    thm("val_sub_nowrap"),
    @words.thm("WORD_VAL"),
    @words.thm("VAL_WORD_0"),
    @words.thm("VAL_WORD_1"),
    @arith.thm("ADD_CLAUSES"),
    @arith.thm("MULT_CLAUSES"),
  ]
  let fl_rules = [
    "sd_table_load32", "sd_fl_in_load32_c", "sd_table_load16", "sd_fl_in_load16_c",
    "sd_fl_ll_load16", "sd_fl_dd_load16",
    "sd_fl_ring_load8", "sd_fl_ring_store8", "sd_fl_ring_store8_c",
    "sd_fl_dst_store8", "sd_fl_dst_store8_c",
    "sd_fl_ring_copy3", "sd_fl_dst_copy3",
  ]
  // A. Prologue ins[0..41]: load cursors from state -> loop entry
  let loop_enter = fl_ex(fl_inv_fact)
  let loop_back = fl_ex("\{fl_inv_fact} && val(cap)-val(out) < (trank : Num)")
  let loop_exit = fl_ex(fl_inv_fact)
  let pro_pre = tm(
    "\{state_lambda}(\{sd_fl_guard}) && st(NIL,\{values(sd_fl_params + Array::make(30, "word(0)"))},\{sd_fl_cells_front(sd_fl_cnames, "(ring : \{bs})", "(buf : \{bs})")})(vs,lc,gs,ms,h)",
  )
  let pro_post_ex = {
    let mem = sd_fl_cells_front(sd_fl_cnames, "(r1 : \{bs})", "(b1 : \{bs})")
    let qs = fl_state_vars.map(x => "∃ \{x}, ").join("")
    tm("\{state_lambda}\{qs}((\{sd_fl_guard}) && (\{fl_inv_fact})) && st(NIL,\{values(std_locs)},\{mem})(vs,lc,gs,ms,h)")
  }
  let pro_raw = scalar_piece(
    "fl_prologue",
    body,
    pro_pre,
    ins[:42].to_owned(),
    pro_post_ex,
    rws=fl_rws,
    vcs=[
      seq([
        sd_witness(["0", "(q0 : Num)", "(ring : \{bs})", "(buf : \{bs})", sd_sc_pack(Array::make(17, "word(0)"))]),
        arw([@pair.thm("FST"), @pair.thm("SND"), thm("sd_fast_trace"), thm("sd_fl_ring_sub")]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let pro_ent = @tactics.prove(
    @basics.list_mk_icomb("sd_entails", @list.List([a[5], pro_pre])),
    seq([
      rw([thm("sd_entails"), thm("st")]),
      @tactics.conv_tac(sd_beta()),
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      arw([@lists.thm("APPEND"), @equal.gsym(thm("sd_fl_mem_swap"))]),
    ]),
  )
  let pro_post_ent = @tactics.prove(
    @basics.list_mk_icomb("sd_entails", @list.List([pro_post_ex, tm(loop_enter)])),
    seq([
      rw([thm("sd_entails")]),
      @tactics.conv_tac(sd_beta()),
      rw([thm("sd_fl_mem_swap")]),
    ]),
  )
  let prologue_term = sd_with_pre(@logic.total_g(pro_raw.safe, pro_raw.term), pro_ent).term
  let prologue = {
    let pa = parts(@kernel.concl(pro_raw.safe))
    let pre_ok = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(pro_ent)
    let post_ok = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(pro_post_ent)
    let safe_pre = @bool.mp(
      @bool.ispecl(
        @list.List(pa[:6].to_owned() + [a[5]] + pa[6:9].to_owned()),
        thm("sl_pre_g"),
      ),
      @bool.conj(pre_ok, pro_raw.safe),
    )
    let sa = parts(@kernel.concl(safe_pre))
    let conseq = @bool.ispecl(
      @list.List(sa[:6].to_owned() + [sa[5], sa[6], sa[7], tm(loop_enter), sa[8], sa[8]]),
      thm("sl_conseq_g"),
    )
    let need = @basics.dest_imp(@kernel.concl(conseq)).0
    let c = @basics.conjuncts(need).to_array()
    let id_pre = @tactics.prove(c[0], rw([]))
    let len_ok = @tactics.prove(c[3], rw([]))
    let lab_ok = @tactics.prove(c[4], seq([gen, @tactics.disch_tac, arw([])]))
    let safe = @bool.mp(
      conseq,
      @bool.conj(id_pre, @bool.conj(safe_pre, @bool.conj(post_ok, @bool.conj(len_ok, lab_ok)))),
    )
    { safe, term: prologue_term }
  }
  // B. Loop body: Loop([Block(blk)]) with rank `val(cap) - val(out)`.
  let loop_ctx = sd_fr_goal_with(body, fl_state_vars, loop_back, "trank")
  let blk_ctx = sd_with_lab(loop_ctx, tm(loop_exit))
  // Fragment 1: blk[0..16] — headroom checks (br_if 0) + 2-byte refill (if nbits < 16)
  // Resulting state has: val(n) - val(used) >= 6, val(cap) - val(out) >= 258, 16 <= val(nbits) <= 31!
  let after_refill_fact = "\{fl_inv_fact} && val(cap)-val(out) == (trank : Num) && " +
    "val(used)+6 <= val(n) && val(out)+258 <= val(cap) && 16 <= val(nbits)"
  let after_refill = fl_ex(after_refill_fact)
  // Split blk[0..16] into headroom check (0..12) + refill if (12..16):
  let headroom_ok_fact = "\{fl_inv_fact} && val(cap)-val(out) == (trank : Num) && " +
    "val(used)+8 <= val(n) && val(out)+258 <= val(cap)"
  fn build_proj(root : @kernel.Term, n : Int, idx : Int) -> @kernel.Term raise {
    if n == 1 {
      root
    } else {
      let m = n / 2
      if idx < m {
        build_proj(@basics.list_mk_icomb("FST", @list.List([root])), m, idx)
      } else {
        build_proj(@basics.list_mk_icomb("SND", @list.List([root])), n - m, idx - m)
      }
    }
  }
  fn pack_t(xs : Array[@kernel.Term]) -> @kernel.Term raise {
    if xs.length() == 1 {
      xs[0]
    } else {
      let m = xs.length() / 2
      @pair.mk_pair((pack_t(xs[:m].to_owned()), pack_t(xs[m:].to_owned())))
    }
  }
  let fl_pack_sc_tac = (g : @tactics.Goal) => {
    let (sc_v, body_t) = @basics.dest_exists(g.1)
    let conjs = @basics.conjuncts(body_t).to_array()
    let by_rhs : Map[String, @kernel.Term] = Map([])
    for c in conjs {
      if @basics.is_eq(c) {
        let (lhs, rhs) = @basics.dest_binary("=", c)
        if @kernel.vfree_in(sc_v, rhs) && !@kernel.vfree_in(sc_v, lhs) {
          by_rhs[@logic.show(rhs)] = lhs
        }
      }
    }
    let slots : Array[@kernel.Term] = []
    for idx = 0; idx < 17; idx = idx + 1 {
      let key = @logic.show(build_proj(sc_v, 17, idx))
      match by_rhs.get(key) {
        Some(v) => slots.push(v)
        None => slots.push(tm("word(0)"))
      }
    }
    @tactics.exists_tac(pack_t(slots))(g)
  }
  let fl_exit_vc = seq([
    sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        rw([@lists.thm("APPEND")]),
        seq([
          sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})"]),
          fl_pack_sc_tac,
          arw([@pair.thm("FST"), @pair.thm("SND")]),
        ]),
      ]),
    ),
  ])
  let frag_head = scalar_piece(
    "fl_headroom",
    blk_ctx,
    tm(fl_view(std_locs, "\{fl_inv_fact} && val(cap)-val(out) == (trank : Num)")),
    blk[:12].to_owned(),
    tm(fl_view(std_locs, headroom_ok_fact)),
    rws=fl_rws,
    vcs=[
      fl_exit_vc,
      fl_exit_vc,
      seq([
        sd_fact("val_sub_nowrap", [word("n"), word("used")], @int.asm_arith_tac),
        sd_fact("val_sub_nowrap", [word("cap"), word("out")], @int.asm_arith_tac),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(
            ths([thm("val_ult"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
          ),
        ),
        @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let refill_if = blk[15]
  let refill_cond = "wasm_bool(word_ult(\{word("nbits")},word(16)))"
  let refill_yes = scalar_piece(
    "fl_refill_yes",
    sd_with_lab(blk_ctx, tm(after_refill)),
    tm(fl_view(std_locs, "\{headroom_ok_fact} && !(\{refill_cond} == word(0))")),
    sd_arms(refill_if, 1),
    tm(after_refill),
    extra_rules=fl_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: sd_table_load16 side-condition on input
      seq([
        sd_fact("val_add_nowrap", [word("src"), word("i")], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
      // VC 2: after_refill postcondition
      seq([
        @logic.have(
          "val(\{word("nbits")}) < 16",
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.show(@kernel.concl(t)).contains("word_ult") else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            rw([thm("wasm_bool_zero"), thm("val_ult"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        @logic.have(
          "val(\{word("word(le_bits((input : \{bs}),8*val(\{word("used")}),16))")}) == le_bits((input : \{bs}),8*val(\{word("used")}),16)",
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @tactics.mp_tac(at("le_bits_bound", ["16", "(input : \{bs})", "8*val(\{word("used")})"])),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        sd_fact(
          "sd_fl_refill",
          [
            "(base : \{bs})", "(input : \{bs})", "(q1 : Num)",
            word("bitbuf"), word("nbits"), word("used"),
            word("word(le_bits((input : \{bs}),8*val(\{word("used")}),16))"),
          ],
          @int.asm_arith_tac,
        ),
        sd_fact("val_add_nowrap", [word("nbits"), word("word(16)")], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
        sd_fact("val_add_nowrap", [word("used"), word("word(2)")], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]))),
        @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
        sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_var]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(seq([arw([]), @int.asm_arith_tac])),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  )
  let refill_no = scalar_piece(
    "fl_refill_no",
    sd_with_lab(blk_ctx, tm(after_refill)),
    tm(fl_view(std_locs, "\{headroom_ok_fact} && \{refill_cond} == word(0)")),
    sd_arms(refill_if, 2),
    tm(after_refill),
    rws=fl_rws,
    vcs=[
      seq([
        @logic.have(
          "16 <= val(\{word("nbits")})",
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.show(@kernel.concl(t)).contains("word_ult") else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            rw([thm("wasm_bool_zero"), thm("val_ult"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_var]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  )
  let refill_br = sd_fr_branch(
    refill_if,
    refill_cond,
    refill_yes,
    refill_no,
    tm(fl_st(std_locs, headroom_ok_fact)),
  )
  let frag_refill = scalar_piece(
    "fl_refill_cmp",
    blk_ctx,
    tm(fl_view(std_locs, headroom_ok_fact)),
    blk[12:15].to_owned(),
    refill_br.entry(),
    rws=fl_rws,
  ).then_(refill_br)
  // Fragment 2+3: LL root lookup + literal branch (blk[16..38])
  let ll_hit_fact = "\{after_refill_fact} && 1 <= val(\{s_w}) && val(\{s_w}) <= 9 && val(\{s_sym}) < LENGTH(ll) && " +
    "(∀ z : \{bs}, decode_symbol(APPEND(APPEND(base,input),z),q1,ll,15) == (val(\{s_sym}),q1+val(\{s_w})))"
  let after_lit_fact = "\{ll_hit_fact} && 256 <= val(\{s_sym})"
  let after_lit = fl_ex(after_lit_fact)
  let lit_if = blk[37]
  let lit_cond = "wasm_bool(word_ult(\{s_sym},word(256)))"
  // Literal branch (blk[37]): emits 1 byte to dst and ring, updates out/pos/hist, br 2 -> loop_back!
  let lit_yes_ops = sd_arms(lit_if, 1)
  let lit_yes_arm_vc = seq([
      @logic.have(
        "val(\{s_sym}) < 256",
        seq([
          @tactics.first_x_assum(t => {
            guard @logic.show(@kernel.concl(t)).contains("word_ult") else { return @tactics.no_tac }
            @tactics.mp_tac(t)
          }),
          rw([thm("wasm_bool_zero"), thm("val_ult"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact(
        "sd_fl_shift",
        ["APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)", word("bitbuf"), "val(\{word("nbits")})", s_w],
        @int.asm_arith_tac,
      ),
      sd_fact("sd_ring_advance", [word("pos")], @int.asm_arith_tac),
      sd_fact("sd_fl_ring_mod", ["val(\{word("pos")})"], @int.asm_arith_tac),
      @tactics.assume_tac(
        @bool.conjunct2(
          @bool.mp(
            @bool.ispecl(
              @list.List([tm("val(\{word("pos")})+1"), tm("32768")]),
              @arith.thm("DIVISION"),
            ),
            arith("!(32768 == 0)"),
          ),
        ),
      ),
      sd_fact("val_sub_nowrap", [word("nbits"), s_w], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [word("out"), word("word(1)")], seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac])),
      sd_fact("val_add_nowrap", [word("hist"), word("word(1)")], seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac])),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([thm("wasm_bool_zero"), thm("val_ugt"), @words.thm("VAL_WORD_1"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        ),
      ),
      @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
      sd_witness([
        "SUC((k : Num))",
        "(q1 : Num)+val(\{s_w})",
        "list_update((r1 : \{bs}),val(\{word("pos")}),word_zx(\{s_sym}))",
        "list_update((b1 : \{bs}),val(\{word("out")}),word_zx(\{s_sym}))",
        sc_var,
      ]),
      @tactics.repeat_tac(@tactics.conj_tac),
      (g) => {
        if @logic.head_name(g.1) == "sd_fast_trace" {
          seq([
            rw([thm("sd_fast_trace")]),
            @tactics.exists_tac(tm("(q1 : Num)")),
            @tactics.exists_tac(tm("val(\{word("hist")})")),
            @tactics.exists_tac(tm("val(\{word("pos")})")),
            @tactics.exists_tac(tm("val(\{word("out")})")),
            @tactics.exists_tac(tm("(r1 : \{bs})")),
            @tactics.exists_tac(tm("(b1 : \{bs})")),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @tactics.first_assum(t => @tactics.accept_tac(t)),
                seq([
                  rw([thm("sd_fast_step")]),
                  @tactics.exists_tac(tm("val(\{s_sym})")),
                  @tactics.exists_tac(tm("val(\{s_w})")),
                  @tactics.repeat_tac(@tactics.conj_tac),
                  (g2) => {
                    if @basics.is_disj(g2.1) {
                      seq([
                        @tactics.disj1_tac,
                        rw([@words.thm("WORD_VAL")]),
                        arw([thm("sd_fl_emit1"), @pair.thm("PAIR_EQ"), @words.thm("VAL_WORD_1"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
                        @tactics.conv_tac(@calc_num.num_reduce_conv),
                        @tactics.repeat_tac(@tactics.conj_tac),
                        @tactics.try_tac(@class.cond_cases_tac),
                        @int.asm_arith_tac,
                      ])(g2)
                    } else {
                      @tactics.first(
                        @list.List([
                          @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                          @logic.solve(seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac])),
                        ]),
                      )(g2)
                    }
                  },
                ]),
              ]),
            ),
          ])(g)
        } else {
          @tactics.first(
            @list.List([
              @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
              @logic.solve(seq([arw([thm("ring_next"), thm("length_list_update"), @words.thm("VAL_WORD_1"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
            ]),
          )(g)
        }
      },
    ])
  let lit_yes_body = scalar_piece(
    "fl_lit_yes_body",
    sd_with_lab(blk_ctx, tm(after_lit)),
    tm(fl_view(std_locs, "\{ll_hit_fact} && !(\{lit_cond} == word(0))")),
    lit_yes_ops[:35].to_owned(),
    tm(loop_back),
    extra_rules=fl_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: dst store8 side condition
      seq([
        sd_fact("val_add_nowrap", [word("dst"), word("off")], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
      // VC 2: ring store8 side condition
      seq([
        sd_fact("val_add_nowrap", [word("p"), word("word(8192)")], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
        arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @int.asm_arith_tac,
      ]),
      // VC 3: then arm of hist > 32768
      lit_yes_arm_vc,
      // VC 4: else arm of hist > 32768
      lit_yes_arm_vc,
    ],
  )
  let lit_yes_br = scalar_piece(
    "fl_lit_yes_br",
    sd_with_lab(blk_ctx, tm(after_lit)),
    tm(fl_view(std_locs, "\{fl_inv_fact} && val(cap)-val(out) < (trank : Num)")),
    lit_yes_ops[35:].to_owned(),
    tm(after_lit),
    rws=fl_rws,
    vcs=[fl_exit_vc],
  ).hide_vars(fl_state_vars)
  let lit_yes = lit_yes_body.then_(lit_yes_br)
  let lit_no = scalar_piece(
    "fl_lit_no",
    sd_with_lab(blk_ctx, tm(after_lit)),
    tm(fl_view(std_locs, "\{ll_hit_fact} && \{lit_cond} == word(0)")),
    sd_arms(lit_if, 2),
    tm(after_lit),
    rws=fl_rws,
    vcs=[
      seq([
        @logic.have(
          "256 <= val(\{s_sym})",
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.show(@kernel.concl(t)).contains("word_ult") else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            rw([thm("wasm_bool_zero"), thm("val_ult"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_var]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  )
  let lit_br_h = sd_fr_branch(
    lit_if,
    lit_cond,
    lit_yes,
    lit_no,
    tm(fl_st(std_locs, ll_hit_fact)),
  ).hide_vars(fl_state_vars)
  let ll_ent_e = word("word(le_bits((llroot : \{bs}),8*val(word_jshl(word_and(\{word("bitbuf")},word(511)),word(1))),16))")
  let ll_w_e = "word_and(\{ll_ent_e},word(15))"
  let ll_sym_e = "word_jushr(\{ll_ent_e},word(4))"
  let frag_ll = scalar_piece(
    "fl_ll_lookup",
    blk_ctx,
    tm(fl_view(std_locs, after_refill_fact)),
    blk[16:37].to_owned(),
    lit_br_h.entry(),
    extra_rules=fl_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: sd_fl_ll_load16 side-condition
      seq([
        sd_fact("val_add_nowrap", [word("p"), word("word(2048)")], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
        @tactics.undisch_tac(tm("sd_root_valid((llroot : \{bs}),(ll : \{sd_ns}),9)")),
        @tactics.disch_then(t => @tactics.strip_assume_tac(@simp.pure_once_rewrite_rule(ths([thm("sd_root_valid")]))(t))),
        @logic.have(
          "val(word_and(\{word("bitbuf")},word(511))) < 512",
          seq([
            rw([thm("sd_fl_and511")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.mp_tac(@bool.ispecl(@list.List([tm("val(\{word("bitbuf")})"), tm("512")]), @arith.thm("DIVISION"))),
            @int.arith_tac,
          ]),
        ),
        sd_fact("sd_shl_1", ["word_and(\{word("bitbuf")},word(511))"], @int.asm_arith_tac),
        arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @int.asm_arith_tac,
      ]),
      // VC 2: br_if 0 (ent == 0 -> exit)
      seq([
        sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_with([(5, ll_ent_e)])]),
              arw([@pair.thm("FST"), @pair.thm("SND"), @arith.thm("ADD_CLAUSES")]),
            ]),
          ]),
        ),
      ]),
      // VC 3: fall-through into lit_br_h.entry()
      seq([
        @logic.have(
          "val(word_and(\{word("bitbuf")},word(511))) < 512",
          seq([
            rw([thm("sd_fl_and511")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.mp_tac(@bool.ispecl(@list.List([tm("val(\{word("bitbuf")})"), tm("512")]), @arith.thm("DIVISION"))),
            @int.arith_tac,
          ]),
        ),
        sd_fact("sd_shl_1", ["word_and(\{word("bitbuf")},word(511))"], @int.asm_arith_tac),
        @tactics.undisch_tac(tm("sd_root_valid((llroot : \{bs}),(ll : \{sd_ns}),9)")),
        @tactics.disch_then(t => @tactics.strip_assume_tac(@simp.pure_once_rewrite_rule(ths([thm("sd_root_valid")]))(t))),
        @tactics.first_x_assum(t => {
          guard @basics.is_forall(@kernel.concl(t)) else { return @tactics.no_tac }
          @tactics.mp_tac(@bool.spec(tm("val(word_and(\{word("bitbuf")},word(511)))"), t))
        }),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        arw([arith("∀ x : Num, 8*(2*x) == 16*x")]),
        @tactics.disch_tac,
        @tactics.mp_tac(at("le_bits_bound", ["16", "(llroot : \{bs})", "16*val(word_and(\{word("bitbuf")},word(511)))"])),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.disch_tac,
        @logic.have(
          "MOD(le_bits((llroot : \{bs}),16*val(word_and(\{word("bitbuf")},word(511))),16),4294967296) == le_bits(llroot,16*val(word_and(bitbuf,word(511))),16)",
          seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
        ),
        @logic.have(
          "!(le_bits((llroot : \{bs}),16*val(word_and(\{word("bitbuf")},word(511))),16) == 0)",
          seq([
            @tactics.first_x_assum(t => {
              guard @basics.is_neg(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("le_bits((llroot") else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            arw([arith("∀ x : Num, 8*(2*x) == 16*x"), @arith.thm("ADD_CLAUSES"), @equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD"), @words.thm("VAL_WORD_0"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
          ]),
        ),
        @logic.have(
          "val(\{ll_w_e}) == MOD(le_bits((llroot : \{bs}),16*val(word_and(\{word("bitbuf")},word(511))),16),16) && " +
          "val(\{ll_sym_e}) == DIV(le_bits((llroot : \{bs}),16*val(word_and(\{word("bitbuf")},word(511))),16),16)",
          seq([
            arw([arith("∀ x : Num, 8*(2*x) == 16*x"), thm("sd_fl_and15"), @words.thm("word_jushr"), @words.thm("VAL_WORD_USHR"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
          ]),
        ),
        @tactics.first_x_assum(t => {
          guard @basics.is_disj(@kernel.concl(t)) else { return @tactics.no_tac }
          @tactics.thenl(
            @tactics.disj_cases_tac(t),
            @list.List([@int.asm_arith_tac, @logic.split_conjs()]),
          )
        }),
        @logic.have(
          "val(word_and(\{word("bitbuf")},word(511))) == le_bits(APPEND((base : \{bs}),(input : \{bs})),(q1 : Num),9)",
          seq([
            rw([thm("sd_fl_and511")]),
            @tactics.mp_tac(at("sd_le_cut", ["APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)", "val(\{word("nbits")})", "9"])),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_with([(0, ll_sym_e), (2, ll_w_e), (5, ll_ent_e)])]),
        rw([thm("st"), @pair.thm("FST"), @pair.thm("SND"), @arith.thm("ADD_CLAUSES")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @basics.is_forall(g.1) {
            seq([
              gen,
              sd_fact(
                "dec_prefix_bits",
                ["9", "APPEND((base : \{bs}),(input : \{bs}))", "(z : \{bs})", "(q1 : Num)"],
                seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
              ),
              @tactics.first_assum(t => {
                guard @basics.is_forall(@kernel.concl(t)) &&
                  @logic.show(@kernel.concl(t)).contains("decode_symbol") else {
                  return @tactics.no_tac
                }
                @tactics.mp_tac(
                  @bool.ispecl(
                    @list.List([
                      tm("APPEND(APPEND((base : \{bs}),(input : \{bs})),(z : \{bs}))"),
                      tm("(q1 : Num)"),
                    ]),
                    t,
                  ),
                )
              }),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([
                  seq([arw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
                  seq([@tactics.disch_tac, arw([@lists.thm("APPEND_ASSOC")])]),
                ]),
              ),
            ])(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(arw([@lists.thm("APPEND_ASSOC"), arith("∀ x : Num, 8*(2*x) == 16*x")])),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  )
  let frag_ll_lit = frag_ll.then_(lit_br_h).hide_vars(fl_state_vars)
  // Fragment 4+5: match length + 32-bit peek + mdist lookup + bounds check (blk[38..181])
  let match_ok_fact = "\{after_refill_fact} && " +
    "val(\{s_sym}) < 29 && 1 <= val(\{s_w}) && val(\{s_w}) <= 14 && val(\{s_lk}) == EL(val(\{s_sym}),len_extra) && val(\{s_lk}) <= 5 && " +
    "val(\{s_lk}) <= val(\{s_w}) && 1 <= val(\{s_w})-val(\{s_lk}) && val(\{s_w})-val(\{s_lk}) <= 9 && " +
    "(∀ z : \{bs}, decode_symbol(APPEND(APPEND(base,input),z),q1,ll,15) == (257+val(\{s_sym}),q1+(val(\{s_w})-val(\{s_lk})))) && " +
    "val(\{s_mlen}) == EL(val(\{s_sym}),len_base)+le_bits(APPEND(base,input),q1+(val(\{s_w})-val(\{s_lk})),val(\{s_lk})) && " +
    "3 <= val(\{s_mlen}) && val(\{s_mlen}) <= 258 && " +
    "val(\{s_nextw}) == le_bits(input,8*val(used),32) && " +
    "val(\{s_dsym}) < 30 && 1 <= val(\{s_d_}) && val(\{s_d_}) <= 6 && " +
    "(∀ z : \{bs}, decode_symbol(APPEND(APPEND(base,input),z),q1+val(\{s_w}),dd,15) == (val(\{s_dsym}),q1+val(\{s_w})+val(\{s_d_}))) && " +
    "val(\{s_dk}) == EL(val(\{s_dsym}),dist_extra) && val(\{s_dk}) <= 13 && " +
    "val(\{s_mdist}) == EL(val(\{s_dsym}),dist_base)+le_bits(APPEND(base,input),q1+val(\{s_w})+val(\{s_d_}),val(\{s_dk})) && " +
    "1 <= val(\{s_mdist}) && val(\{s_mdist}) <= val(hist) && val(\{s_mdist}) <= val(c44)"
  let after_match_dec = fl_ex(match_ok_fact)
  // Split blk[38..181] into mlen (38..97) and mdist (97..181) for fast sym_prove!
  let mlen_ok_fact = "\{after_refill_fact} && " +
    "val(\{s_sym}) < 29 && 1 <= val(\{s_w}) && val(\{s_w}) <= 9 && val(\{s_lk}) == EL(val(\{s_sym}),len_extra) && val(\{s_lk}) <= 5 && " +
    "(∀ z : \{bs}, decode_symbol(APPEND(APPEND(base,input),z),q1,ll,15) == (257+val(\{s_sym}),q1+val(\{s_w}))) && " +
    "val(\{s_mlen}) == EL(val(\{s_sym}),len_base)+le_bits(APPEND(base,input),q1+val(\{s_w}),val(\{s_lk})) && " +
    "3 <= val(\{s_mlen}) && val(\{s_mlen}) <= 258"
  let after_mlen = fl_ex(mlen_ok_fact)
  let mlen_sym1 = "word_sub(\{s_sym},word(257))"
  let mlen_peek1 = "word_jushr(\{word("bitbuf")},\{s_w})"
  let mlen_lk1 = word("word(EL(val(\{s_sym})-257,len_extra))")
  let mlen_lb1 = word("word(EL(val(\{s_sym})-257,len_base))")
  let mlen_val1 = "word_add(word_and(\{mlen_peek1},word_sub(word_jshl(word(1),\{mlen_lk1}),word(1))),\{mlen_lb1})"
  let frag_mlen = scalar_piece(
    "fl_mlen",
    blk_ctx,
    tm(fl_view(std_locs, after_lit_fact)),
    blk[38:97].to_owned(),
    tm(after_mlen),
    extra_rules=fl_rules,
    rws=fl_rws,
    vcs=[
      fl_exit_vc,
      fl_exit_vc,
      seq([
        @logic.have(
          "257 <= val(\{s_sym}) && val(\{s_sym}) <= 285 && val(\{s_sym})-257 < 29",
          seq([
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(
                ths([thm("wasm_bool_zero"), thm("val_ugt"), @equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
              ),
            ),
            @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
            @int.asm_arith_tac,
          ]),
        ),
        @logic.have(
          "val(\{mlen_sym1}) == val(\{s_sym})-257 && \{mlen_sym1} == \{word("word(val(\{s_sym})-257)")}",
          seq([
            sd_fact("val_sub_nowrap", [s_sym, word("word(257)")], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
            @tactics.conj_tac,
            @tactics.first(
              @list.List([
                @logic.solve(seq([arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
                @logic.solve(
                  seq([
                    rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
                    arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
                    @tactics.conv_tac(@calc_num.num_reduce_conv),
                    @tactics.match_mp_tac(@equal.gsym(@arith.thm("MOD_LT"))),
                    @int.asm_arith_tac,
                  ]),
                ),
              ]),
            ),
          ]),
        ),
        sd_fact("sd_fl_len_decode", ["val(\{s_sym})-257"], @int.asm_arith_tac),
        sd_fact(
          "sd_fl_shift",
          ["APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)", word("bitbuf"), "val(\{word("nbits")})", s_w],
          @int.asm_arith_tac,
        ),
        @logic.have(
          "val(\{mlen_lk1}) == EL(val(\{s_sym})-257,len_extra)",
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        sd_fact(
          "sd_fl_mask_bits",
          [
            "APPEND((base : \{bs}),(input : \{bs}))",
            "(q1 : Num)+val(\{s_w})",
            mlen_peek1,
            "val(\{word("nbits")})-val(\{s_w})",
            mlen_lk1,
          ],
          @int.asm_arith_tac,
        ),
        @tactics.mp_tac(at("le_bits_bound", ["EL(val(\{s_sym})-257,len_extra)", "APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)+val(\{s_w})"])),
        @tactics.disch_tac,
        @logic.have(
          "val(\{mlen_lb1}) == EL(val(\{s_sym})-257,len_base)",
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        sd_fact("val_add_nowrap", ["word_and(\{mlen_peek1},word_sub(word_jshl(word(1),\{mlen_lk1}),word(1)))", mlen_lb1], seq([arw([]), @int.asm_arith_tac])),
        sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_with([(0, mlen_sym1), (1, mlen_val1), (9, mlen_peek1), (12, mlen_lk1)])]),
        rw([@pair.thm("FST"), @pair.thm("SND")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @basics.is_forall(g.1) {
            seq([
              gen,
              @tactics.first_assum(t => {
                guard @basics.is_forall(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("decode_symbol") else { return @tactics.no_tac }
                @tactics.mp_tac(@bool.spec(tm("(z : \{bs})"), t))
              }),
              arw([@lists.thm("APPEND_ASSOC"), @pair.thm("PAIR_EQ")]),
              @int.asm_arith_tac,
            ])(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
                @logic.solve(seq([arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  ).hide_vars(fl_state_vars)
  let d_nextw1 = word("word(sd_at((input : \{bs}),val(\{word("used")})))")
  let d_w1 = "word_add(\{s_w},\{s_lk})"
  let d_peek1 = "word_or(word_jshl(\{d_nextw1},word_sub(\{word("nbits")},\{d_w1})),word_jushr(\{word("bitbuf")},\{d_w1}))"
  let d_ent1 = word("word(le_bits((droot : \{bs}),8*val(word_jshl(word_and(\{d_peek1},word(63)),word(1))),16))")
  let d_dsym1 = "word_jushr(\{d_ent1},word(4))"
  let d_d1 = "word_and(\{d_ent1},word(15))"
  let d_peek2 = "word_jushr(\{d_peek1},\{d_d1})"
  let d_dk1 = word("word(EL(val(\{d_dsym1}),dist_extra))")
  let d_db1 = word("word(EL(val(\{d_dsym1}),dist_base))")
  let d_mdist1 = "word_add(\{d_db1},word_and(\{d_peek2},word_sub(word_jshl(word(1),\{d_dk1}),word(1))))"
  let frag_dist = scalar_piece(
    "fl_dist",
    blk_ctx,
    tm(fl_view(std_locs, mlen_ok_fact)),
    blk[97:181].to_owned(),
    tm(after_match_dec),
    extra_rules=fl_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: sd_fl_in_load32_c side condition
      seq([
        sd_fact("val_add_nowrap", [word("src"), word("i")], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
      // VC 2: sd_fl_dd_load16 side condition
      seq([
        sd_fact("val_add_nowrap", [word("p"), word("word(3072)")], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
        @tactics.undisch_tac(tm("sd_root_valid((droot : \{bs}),(dd : \{sd_ns}),6)")),
        @tactics.disch_then(t => @tactics.strip_assume_tac(@simp.pure_once_rewrite_rule(ths([thm("sd_root_valid")]))(t))),
        @logic.have(
          "val(word_and(\{d_peek1},word(63))) < 64",
          seq([
            rw([thm("sd_fl_and63")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.mp_tac(@bool.ispecl(@list.List([tm("val(\{d_peek1})"), tm("64")]), @arith.thm("DIVISION"))),
            @int.arith_tac,
          ]),
        ),
        sd_fact("sd_shl_1", ["word_and(\{d_peek1},word(63))"], @int.asm_arith_tac),
        arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @int.asm_arith_tac,
      ]),
      // VC 3..6: 4 br_if 0 exit paths (ent==0, dsym>=30, mdist>hist, mdist>win)
      fl_exit_vc,
      fl_exit_vc,
      fl_exit_vc,
      fl_exit_vc,
      // VC 7: fall-through into after_match_dec
      seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@arith.thm("ADD_CLAUSES")]))),
        sd_fact("val_add_nowrap", [s_w, s_lk], @int.asm_arith_tac),
        @logic.have(
          "val(\{d_nextw1}) == le_bits((input : \{bs}),8*val(\{word("used")}),32)",
          seq([
            rw([thm("sd_at"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @tactics.mp_tac(at("le_bits_bound", ["32", "(input : \{bs})", "8*val(\{word("used")})"])),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        sd_fact(
          "sd_fl_peek32",
          ["(base : \{bs})", "(input : \{bs})", "(q1 : Num)", word("bitbuf"), word("nbits"), d_w1, word("used"), d_nextw1],
          @int.asm_arith_tac,
        ),
        @logic.have(
          "val(word_and(\{d_peek1},word(63))) < 64",
          seq([
            rw([thm("sd_fl_and63")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.mp_tac(@bool.ispecl(@list.List([tm("val(\{d_peek1})"), tm("64")]), @arith.thm("DIVISION"))),
            @int.arith_tac,
          ]),
        ),
        sd_fact("sd_shl_1", ["word_and(\{d_peek1},word(63))"], @int.asm_arith_tac),
        @tactics.undisch_tac(tm("sd_root_valid((droot : \{bs}),(dd : \{sd_ns}),6)")),
        @tactics.disch_then(t => @tactics.strip_assume_tac(@simp.pure_once_rewrite_rule(ths([thm("sd_root_valid")]))(t))),
        @tactics.first_x_assum(t => {
          guard @basics.is_forall(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("droot") else { return @tactics.no_tac }
          @tactics.mp_tac(@bool.spec(tm("val(word_and(\{d_peek1},word(63)))"), t))
        }),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([@tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac]),
            @tactics.disch_tac,
          ]),
        ),
        @tactics.mp_tac(at("le_bits_bound", ["16", "(droot : \{bs})", "16*val(word_and(\{d_peek1},word(63)))"])),
        @tactics.disch_then(t => @tactics.assume_tac(@equal.conv_rule(@calc_num.num_reduce_conv, t))),
        @logic.have(
          "MOD(le_bits((droot : \{bs}),16*val(word_and(\{d_peek1},word(63))),16),4294967296) == le_bits(droot,16*val(word_and(\{d_peek1},word(63))),16)",
          seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
        ),
        @logic.have(
          "!(le_bits((droot : \{bs}),16*val(word_and(\{d_peek1},word(63))),16) == 0)",
          seq([
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_neg(c) && @basics.is_eq(@basics.dest_neg(c)) && @logic.show(c).contains("le_bits((droot") else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            arw([arith("∀ x : Num, 8*(2*x) == 16*x"), @arith.thm("ADD_CLAUSES"), @equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD"), @words.thm("VAL_WORD_0"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
          ]),
        ),
        @tactics.first_x_assum(t => {
          guard @basics.is_disj(@kernel.concl(t)) else { return @tactics.no_tac }
          @tactics.thenl(
            @tactics.disj_cases_tac(t),
            @list.List([@int.asm_arith_tac, @logic.split_conjs()]),
          )
        }),
        @logic.have(
          "val(\{d_d1}) == MOD(le_bits((droot : \{bs}),16*val(word_and(\{d_peek1},word(63))),16),16)",
          seq([
            arw([arith("∀ x : Num, 8*(2*x) == 16*x"), thm("sd_fl_and15"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
          ]),
        ),
        @logic.have(
          "val(\{d_dsym1}) == DIV(le_bits((droot : \{bs}),16*val(word_and(\{d_peek1},word(63))),16),16)",
          @logic.solve(
            seq([
              @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(@words.thm("word_jushr"))))),
              arw([arith("∀ x : Num, 8*(2*x) == 16*x"), @words.thm("VAL_WORD_USHR"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              arw([]),
            ]),
          ),
        ),
        @logic.have(
          "val(\{d_dsym1}) < 30",
          seq([
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_neg(c) && @logic.head_name(@basics.dest_neg(c)) == "word_uge" else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            arw([thm("val_uge"), @arith.thm("ADD_CLAUSES"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.mp_tac(at("sd_fl_dist_decode", ["val(\{d_dsym1})"])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @int.asm_arith_tac,
            @tactics.disch_then(t => {
              let t1 = @simp.rewrite_rule(ths([@words.thm("WORD_VAL"), @arith.thm("ADD_CLAUSES")]))(t)
              let fs = sd_fields(t1)
              let (eq_dk, eq_db) = (fs[0], fs[1])
              seq([
                @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([eq_dk]))),
                @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([eq_db]))),
                @simp.pure_rewrite_tac(ths([eq_dk])),
                @simp.pure_rewrite_tac(ths([eq_db])),
                @tactics.map_every(f => @tactics.assume_tac(f), @list.List(fs)),
              ])
            }),
          ]),
        ),
        sd_fact(
          "sd_fl_shift",
          ["APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)+val(\{d_w1})", d_peek1, "32", d_d1],
          @int.asm_arith_tac,
        ),
        @logic.have(
          "val(\{d_dk1}) == EL(val(\{d_dsym1}),dist_extra)",
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        @logic.have(
          "val(\{d_db1}) == EL(val(\{d_dsym1}),dist_base)",
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        sd_fact(
          "sd_fl_mask_bits",
          ["APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)+val(\{d_w1})+val(\{d_d1})", d_peek2, "32-val(\{d_d1})", d_dk1],
          @int.asm_arith_tac,
        ),
        @logic.have(
          "le_bits(APPEND((base : \{bs}),(input : \{bs})),(q1 : Num)+val(\{d_w1})+val(\{d_d1}),val(\{d_dk1})) < EXP(2,EL(val(\{d_dsym1}),dist_extra))",
          seq([
            @tactics.undisch_tac(tm("val(\{d_dk1}) == EL(val(\{d_dsym1}),dist_extra)")),
            @tactics.disch_then(e => seq([rw([e]), @tactics.mp_tac(at("le_bits_bound", ["EL(val(\{d_dsym1}),dist_extra)", "APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)+val(\{d_w1})+val(\{d_d1})"])), @int.arith_tac])),
          ]),
        ),
        sd_fact("val_add_nowrap", [d_db1, "word_and(\{d_peek2},word_sub(word_jshl(word(1),\{d_dk1}),word(1)))"], @int.asm_arith_tac),
        @logic.have(
          "val(\{d_mdist1}) <= val(\{word("hist")}) && val(\{d_mdist1}) <= val(\{word("c44")})",
          seq([
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_neg(c) && @logic.head_name(@basics.dest_neg(c)) == "word_ugt" && @basics.aconv(@kernel.rand(@basics.dest_neg(c)), tm(word("hist"))) else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_neg(c) && @logic.head_name(@basics.dest_neg(c)) == "word_ugt" && @basics.aconv(@kernel.rand(@basics.dest_neg(c)), tm(word("c44"))) else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            rw([thm("val_ugt")]),
            @int.arith_tac,
          ]),
        ),
        @logic.have(
          "val(word_and(\{d_peek1},word(63))) == le_bits(APPEND((base : \{bs}),(input : \{bs})),(q1 : Num)+val(\{d_w1}),6)",
          seq([
            rw([thm("sd_fl_and63")]),
            @tactics.mp_tac(at("sd_le_cut", ["APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)+val(\{d_w1})", "32", "6"])),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_with([(2, d_w1), (3, d_mdist1), (5, d_ent1), (6, d_dsym1), (9, d_peek2), (13, d_dk1), (14, d_nextw1), (15, d_d1)])]),
        rw([@pair.thm("FST"), @pair.thm("SND"), @arith.thm("ADD_CLAUSES")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @basics.is_forall(g.1) {
            if @logic.show(g.1).contains("(ll :") {
              seq([
                gen,
                @tactics.first_assum(t => {
                  guard @basics.is_forall(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("(ll :") else { return @tactics.no_tac }
                  @tactics.mp_tac(@bool.spec(tm("(z : \{bs})"), t))
                }),
                arw([@lists.thm("APPEND_ASSOC"), @pair.thm("PAIR_EQ"), @arith.thm("ADD_SUB")]),
                @int.asm_arith_tac,
              ])(g)
            } else {
              seq([
                gen,
                sd_fact(
                  "dec_prefix_bits",
                  ["6", "APPEND((base : \{bs}),(input : \{bs}))", "(z : \{bs})", "(q1 : Num)+val(\{d_w1})"],
                  seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
                ),
                @tactics.first_assum(t => {
                  guard @basics.is_forall(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("(dd :") else { return @tactics.no_tac }
                  @tactics.mp_tac(@bool.ispecl(@list.List([tm("APPEND(APPEND((base : \{bs}),(input : \{bs})),(z : \{bs}))"), tm("(q1 : Num)+val(\{d_w1})")]), t))
                }),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    seq([arw([@lists.thm("APPEND_ASSOC"), @lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
                    seq([arw([@lists.thm("APPEND_ASSOC"), @pair.thm("PAIR_EQ")]), @int.asm_arith_tac]),
                  ]),
                ),
              ])(g)
            }
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(arw([@lists.thm("APPEND_ASSOC"), arith("∀ x : Num, 8*(2*x) == 16*x"), @arith.thm("ADD_SUB")])),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  ).hide_vars(fl_state_vars)
  // Fragment 6: commit bitbuf consumption (blk[181..191])
  let after_commit_fact = "val(used) <= val(n) && val(c4) <= val(out) && val(out)+258 <= val(cap) && " +
    "val(cap)-val(out) == (trank : Num) && val(nbits) <= 31 && val(hist) <= 32768 && val(pos) < 32768 && " +
    "val(\{s_sym}) < 29 && 1 <= val(\{s_w}) && val(\{s_w}) <= 14 && val(\{s_lk}) == EL(val(\{s_sym}),len_extra) && val(\{s_lk}) <= 5 && " +
    "val(\{s_lk}) <= val(\{s_w}) && 1 <= val(\{s_w})-val(\{s_lk}) && val(\{s_w})-val(\{s_lk}) <= 9 && " +
    "(∀ z : \{bs}, decode_symbol(APPEND(APPEND(base,input),z),q1,ll,15) == (257+val(\{s_sym}),q1+(val(\{s_w})-val(\{s_lk})))) && " +
    "val(\{s_mlen}) == EL(val(\{s_sym}),len_base)+le_bits(APPEND(base,input),q1+(val(\{s_w})-val(\{s_lk})),val(\{s_lk})) && " +
    "3 <= val(\{s_mlen}) && val(\{s_mlen}) <= 258 && " +
    "val(\{s_dsym}) < 30 && 1 <= val(\{s_d_}) && val(\{s_d_}) <= 6 && " +
    "(∀ z : \{bs}, decode_symbol(APPEND(APPEND(base,input),z),q1+val(\{s_w}),dd,15) == (val(\{s_dsym}),q1+val(\{s_w})+val(\{s_d_}))) && " +
    "val(\{s_dk}) == EL(val(\{s_dsym}),dist_extra) && val(\{s_dk}) <= 13 && " +
    "val(\{s_mdist}) == EL(val(\{s_dsym}),dist_base)+le_bits(APPEND(base,input),q1+val(\{s_w})+val(\{s_d_}),val(\{s_dk})) && " +
    "1 <= val(\{s_mdist}) && val(\{s_mdist}) <= val(hist) && val(\{s_mdist}) <= val(c44) && " +
    "((q1 : Num)+val(\{s_w})+val(\{s_d_})+val(\{s_dk}))+val(nbits) == 8*(LENGTH((base : \{bs}))+val(used)) && " +
    "val(bitbuf) == le_bits(APPEND(base,input),q1+val(\{s_w})+val(\{s_d_})+val(\{s_dk}),val(nbits)) && " +
    "LENGTH((r1 : \{bs})) == 32768 && LENGTH((b1 : \{bs})) == val(cap) && " +
    "sd_fast_trace((k : Num),(ll : \{sd_ns}),(dd : \{sd_ns}),APPEND(base,input),val(c44),(q0 : Num),val(c56),val(c60),val(c4),(ring : \{bs}),(buf : \{bs}),q1,val(hist),val(pos),val(out),r1,b1)"
  let after_commit = fl_ex(after_commit_fact)
  let commit_locs_old = mk_locs(
    "old_nb", "pos", s_sym, "out", "hist", "bitbuf", "used", s_mlen, s_w, s_mdist,
    s_remw, s_ent, s_dsym, s_tot, s_avail, s_peek, s_cur, s_chunk, s_lk, s_dk,
    s_nextw, s_d_, s_rpos,
  )
  let commit_mid_vars = ["old_nb : Word[32]"] + fl_state_vars
  let commit_mid = {
    let mem = sd_fl_mem(sd_fl_cnames, "(r1 : \{bs})", "(b1 : \{bs})")
    let qs = commit_mid_vars.map(x => "∃ \{x}, ").join("")
    "\{state_lambda}\{qs}((\{sd_fl_guard}) && (\{after_commit_fact})) && st(\{values(["nbits"])},\{values(commit_locs_old)},\{mem})(vs,lc,gs,ms,h)"
  }
  let commit_tot = "word_add(\{s_w},word_add(\{s_dk},\{s_d_}))"
  let fl_forall_tac = @tactics.first(
    @list.List([
      @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
    ]),
  )
  let frag_commit_1 = scalar_piece(
    "fl_commit_if",
    blk_ctx,
    tm(fl_view(std_locs, match_ok_fact)),
    blk[181:190].to_owned(),
    tm(commit_mid),
    rws=fl_rws,
    vcs=[
      // VC 1: tot <= nbits
      seq([
        sd_fact("val_add_nowrap", [s_dk, s_d_], @int.asm_arith_tac),
        sd_fact("val_add_nowrap", [s_w, "word_add(\{s_dk},\{s_d_})"], @int.asm_arith_tac),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ule")]))),
        sd_fact("val_sub_nowrap", [word("nbits"), commit_tot], @int.asm_arith_tac),
        sd_fact(
          "sd_fl_shift",
          ["APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)", word("bitbuf"), "val(\{word("nbits")})", commit_tot],
          @int.asm_arith_tac,
        ),
        sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_with([(7, commit_tot)])]),
        rw([@pair.thm("FST"), @pair.thm("SND")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
            @logic.solve(seq([@logic.have("(q1 : Num)+val(\{commit_tot}) == q1+val(\{s_w})+val(\{s_d_})+val(\{s_dk})", @int.asm_arith_tac), arw([]), @int.asm_arith_tac])),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
      // VC 2: tot > nbits -> shift nextw by tot - nbits, used += 4, nbits = 32 - (tot - nbits)
      seq([
        sd_fact("val_add_nowrap", [s_dk, s_d_], @int.asm_arith_tac),
        sd_fact("val_add_nowrap", [s_w, "word_add(\{s_dk},\{s_d_})"], @int.asm_arith_tac),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ule")]))),
        sd_fact("val_sub_nowrap", [commit_tot, word("nbits")], @int.asm_arith_tac),
        sd_fact("val_sub_nowrap", [word("word(32)"), "word_sub(\{commit_tot},\{word("nbits")})"], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
        sd_fact("val_add_nowrap", [word("used"), word("word(4)")], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]))),
        @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
        @logic.have(
          "val(\{s_nextw}) == le_bits(APPEND((base : \{bs}),(input : \{bs})),(q1 : Num)+val(\{word("nbits")}),32)",
          arw([@arith.thm("LEFT_ADD_DISTRIB"), at("dec_shift_bits", ["32", "(base : \{bs})", "(input : \{bs})", "8*val(\{word("used")})"])]),
        ),
        sd_fact(
          "sd_fl_shift",
          ["APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)+val(\{word("nbits")})", s_nextw, "32", "word_sub(\{commit_tot},\{word("nbits")})"],
          @int.asm_arith_tac,
        ),
        sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_with([(7, "word_sub(\{commit_tot},\{word("nbits")})")])]),
        rw([@pair.thm("FST"), @pair.thm("SND")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @basics.is_forall(g.1) {
            fl_forall_tac(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
                @logic.solve(seq([@logic.have("(q1 : Num)+val(\{word("nbits")})+val(word_sub(\{commit_tot},nbits)) == q1+val(\{s_w})+val(\{s_d_})+val(\{s_dk})", @int.asm_arith_tac), arw([]), @int.asm_arith_tac])),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  )
  let frag_commit_2 = scalar_piece(
    "fl_commit_set",
    blk_ctx,
    tm(fl_view(commit_locs_old, after_commit_fact, stack=["nbits"])),
    blk[190:191].to_owned(),
    tm(after_commit),
    rws=fl_rws,
    vcs=[
      seq([
        sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_var]),
        arw([@lists.thm("APPEND_ASSOC")]),
      ]),
    ],
  ).hide_vars(commit_mid_vars)
  let frag_commit = frag_commit_1.then_(frag_commit_2).hide_vars(fl_state_vars)
  // Fragment 7: match emit (blk[191..203]) -> both doubling-copy and byte-loop branches produce sd_emit_run -> br 1 to loop_back!
  let emit_if = blk[200]
  let emit_then = sd_arms(emit_if, 1)
  let emit_else = sd_arms(emit_if, 2)
  let dup_loop = emit_then[14]
  let copy_loop = emit_else[2]
  assert_eq(@logic.head_name(dup_loop), "Loop")
  assert_eq(@logic.head_name(copy_loop), "Loop")
  let emit_cond = "word_and(wasm_bool(word_ule(word_add(\{word("pos")},\{s_mlen}),word(32768))),wasm_bool(word_uge(\{word("pos")},\{s_mdist})))"
  let post_emit_fact = "\{fl_inv_fact} && val(cap)-val(out) < (trank : Num)"
  let emit_mid_vars = ["old_hist : Word[32]"] + fl_state_vars
  let emit_locs_old = mk_locs(
    "nbits", "pos", s_sym, "out", "old_hist", "bitbuf", "used", s_mlen, s_w, s_mdist,
    s_remw, s_ent, s_dsym, s_tot, s_avail, s_peek, s_cur, s_chunk, s_lk, s_dk,
    s_nextw, s_d_, s_rpos,
  )
  let emit_mid = {
    let mem = sd_fl_mem(sd_fl_cnames, "(r1 : \{bs})", "(b1 : \{bs})")
    let qs = emit_mid_vars.map(x => "∃ \{x}, ").join("")
    "\{state_lambda}\{qs}((\{sd_fl_guard}) && (\{post_emit_fact})) && st(\{values(["hist"])},\{values(emit_locs_old)},\{mem})(vs,lc,gs,ms,h)"
  }
  let match_trace_tac = (new_hist : String, new_pos : String, new_out : String, new_r : String, new_b : String) => {
    seq([
      rw([thm("sd_fast_trace")]),
      sd_witness(["(q1 : Num)", "val(\{word("hist")})", "val(\{word("pos")})", "val(\{word("out")})", "(r1 : \{bs})", "(b1 : \{bs})"]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @tactics.first_assum(t => @tactics.accept_tac(t)),
          seq([
            rw([thm("sd_fast_step")]),
            sd_witness(["257+val(\{s_sym})", "val(\{s_w})-val(\{s_lk})"]),
            @tactics.repeat_tac(@tactics.conj_tac),
            (g) => {
              if @basics.is_forall(g.1) {
                seq([
                  gen,
                  @tactics.first_assum(t => {
                    guard @basics.is_forall(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("(ll :") else { return @tactics.no_tac }
                    @tactics.mp_tac(@bool.spec(tm("(z : \{bs})"), t))
                  }),
                  arw([@lists.thm("APPEND_ASSOC")]),
                ])(g)
              } else if @basics.is_disj(g.1) {
                seq([
                  @tactics.disj2_tac,
                  sd_witness(["val(\{s_sym})", "val(\{s_lk})", "val(\{s_mlen})", "val(\{s_dsym})", "val(\{s_d_})", "val(\{s_dk})", "val(\{s_mdist})"]),
                  @logic.have("(q1 : Num)+(val(\{s_w})-val(\{s_lk}))+val(\{s_lk}) == q1+val(\{s_w})", @int.asm_arith_tac),
                  @tactics.pop_assum(eq_w => @simp.pure_rewrite_tac(ths([eq_w]))),
                  @tactics.repeat_tac(@tactics.conj_tac),
                  (g2) => {
                    if @basics.is_forall(g2.1) {
                      seq([
                        gen,
                        @tactics.first_assum(t => {
                          guard @basics.is_forall(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("(dd :") else { return @tactics.no_tac }
                          @tactics.mp_tac(@bool.spec(tm("(z : \{bs})"), t))
                        }),
                        arw([@lists.thm("APPEND_ASSOC")]),
                      ])(g2)
                    } else {
                      let _ = (new_hist, new_pos, new_out, new_r, new_b)
                      @tactics.first(
                        @list.List([
                          @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                          @logic.solve(seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @class.cond_cases_tac, @int.asm_arith_tac])),
                          @logic.solve(seq([rw([@lists.thm("LENGTH_APPEND"), @words.thm("WORD_VAL"), @pair.thm("PAIR")]), arw([@lists.thm("LENGTH_APPEND"), @lists.thm("APPEND_ASSOC"), @pair.thm("PAIR_EQ"), @pair.thm("PAIR"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
                          @logic.solve(seq([arw([@lists.thm("LENGTH_APPEND"), @lists.thm("APPEND_ASSOC"), @pair.thm("PAIR_EQ"), @pair.thm("PAIR"), @words.thm("WORD_VAL")]), @int.asm_arith_tac])),
                          @logic.solve(seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac])),
                        ]),
                      )(g2)
                    }
                  },
                ])(g)
              } else {
                seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac])(g)
              }
            },
          ]),
        ]),
      ),
    ])
  }
  let ring_base_fact = @logic.have(
    "val(\{sd_fl_ring}) == val(\{word("p")})+8192",
    seq([
      sd_fact("val_add_nowrap", [word("p"), word("word(8192)")], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
      arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let cap_lt_2p32 = @logic.have(
    "val(\{word("cap")}) < 4294967296",
    seq([
      @tactics.mp_tac(@bool.ispec(tm(word("cap")), @words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @int.arith_tac,
    ]),
  )
  // Helper: prove $dup loop (doubling copy into ring) using sd_dup_splice + sd_fl_ring_copy3!
  let dup_vars = ["mult : Num", "rem_ : Word[32]", "avail_ : Word[32]", "cur_ : Word[32]", "chunk_ : Word[32]", "rd : " + bs]
  let dup_base = "\{after_commit_fact} && val(\{s_mdist}) <= val(pos) && val(pos)+val(\{s_mlen}) <= 32768"
  let dup_locs = (rem_ : String, avail_ : String, cur_ : String, chunk_ : String) => {
    mk_locs(
      "nbits", "pos", s_sym, "out", "hist", "bitbuf", "used", s_mlen, s_w, s_mdist,
      rem_, s_ent, s_dsym, s_tot, avail_, s_peek, cur_, chunk_, s_lk, s_dk,
      s_nextw, s_d_, "word_add(\{sd_fl_ring},word_sub(\{word("pos")},\{s_mdist}))",
    )
  }
  let dup_inv_fact = "\{dup_base} && 0 < val(rem_) && (mult : Num)*val(\{s_mdist})+val(rem_) == val(\{s_mlen}) && " +
    "val(avail_) == (mult+1)*val(\{s_mdist}) && " +
    "val(cur_) == val(\{sd_fl_ring})+val(pos)+mult*val(\{s_mdist}) && LENGTH((rd : \{bs})) == 32768 && " +
    "(rd : \{bs}) == FST(sd_emit_run(mult*val(\{s_mdist}),out,pos,\{s_mdist},word(0),r1,b1))"
  let dup_ex = (fact : String) => {
    let mem = sd_fl_mem(sd_fl_cnames, "(rd : \{bs})", "(b1 : \{bs})")
    let qs = dup_vars.map(x => "∃ \{x}, ").join("")
    "\{state_lambda}\{qs}((\{sd_fl_guard}) && (\{fact})) && st(NIL,\{values(dup_locs("rem_", "avail_", "cur_", "chunk_"))},\{mem})(vs,lc,gs,ms,h)"
  }
  let dup_back = dup_ex("\{dup_inv_fact} && val(rem_) < (duprank : Num)")
  let dup_done_fact = "\{dup_base} && LENGTH((rd : \{bs})) == 32768 && (rd : \{bs}) == FST(sd_emit_run(val(\{s_mlen}),out,pos,\{s_mdist},word(0),r1,b1))"
  let dup_done = dup_ex(dup_done_fact)
  let dup_enter = dup_ex("\{dup_inv_fact} && (mult : Num) == 0")
  let emit_in_if = sd_with_lab(blk_ctx, tm(emit_mid))
  let dup_ctx = sd_fr_goal_with(emit_in_if, dup_vars, dup_back, "duprank")
  let dup_chunk = "(if !(word_ult(\{word("rem_")},\{word("avail_")})) { \{word("avail_")} } else { \{word("rem_")} })"
  let dup_rpos = "word_add(\{sd_fl_ring},word_sub(\{word("pos")},\{s_mdist}))"
  let dup_setup = seq([
    ring_base_fact,
    sd_fact("val_sub_nowrap", [word("pos"), s_mdist], @int.asm_arith_tac),
    sd_fact("val_add_nowrap", [sd_fl_ring, "word_sub(\{word("pos")},\{s_mdist})"], @int.asm_arith_tac),
    @logic.have(
      "val(\{word("avail_")}) == (mult : Num)*val(\{s_mdist})+val(\{s_mdist})",
      arw([@arith.thm("RIGHT_ADD_DISTRIB"), @arith.thm("MULT_CLAUSES")]),
    ),
    cap_lt_2p32,
  ])
  // Use only the copy invariant and the bounds for this branch. Eliminating
  // the full decoder context can multiply unrelated bounds during search.
  let dup_arith = (order : String, extra : Array[String]) => {
    let facts = [
      order,
      "(mult : Num)*val(\{s_mdist})+val(\{word("rem_")}) == val(\{s_mlen})",
      "val(\{word("pos")})+val(\{s_mlen}) <= 32768",
      "val(\{s_mlen}) <= 258",
    ] + extra
    seq(facts.map(s => @tactics.undisch_tac(tm(s))) + [@int.arith_tac])
  }
  let avail_le = "val(\{word("avail_")}) <= val(\{word("rem_")})"
  let dup_splice = (chunk : String, order : String) => {
    sd_fact(
      "sd_dup_splice",
      [
        "(mult : Num)", "val(\{word(chunk)})", "val(\{word("out")})", "val(\{word("pos")})",
        "val(\{s_mdist})", "(r1 : \{bs})", "(b1 : \{bs})",
      ],
      dup_arith(order, [
        "1 <= val(\{s_mdist})",
        "val(\{s_mdist}) <= val(\{word("pos")})",
        "val(\{word("avail_")}) == ((mult : Num)+1)*val(\{s_mdist})",
        "LENGTH((r1 : \{bs})) == 32768",
        "val(\{word("out")})+258 <= val(\{word("cap")})",
        "LENGTH((b1 : \{bs})) == val(\{word("cap")})",
        "val(\{word("cap")}) < 4294967296",
      ]),
    )
  }
  let dup_raw = scalar_piece(
    "fl_dup_body",
    dup_ctx,
    tm(fl_view(dup_locs("rem_", "avail_", "cur_", "chunk_"), "\{dup_inv_fact} && val(rem_) == (duprank : Num)", r="(rd : \{bs})")),
    @basics.dest_list(@kernel.rand(dup_loop)).to_array(),
    tm(dup_done),
    extra_rules=["sd_fl_ring_copy3"],
    rws=fl_rws,
    vcs=[
      // VC 1: sd_fl_ring_copy3 side condition
      seq([
        dup_setup,
        @class.cond_cases_tac,
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ult")]))),
        @tactics.first_assum(h_md => {
          guard @basics.is_eq(@kernel.concl(h_md)) && @basics.aconv(@equal.lhs(@kernel.concl(h_md)), tm("val(\{s_mdist})")) else { return @tactics.no_tac }
          @tactics.first_assum(h_dk => {
            guard @basics.is_eq(@kernel.concl(h_dk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_dk)), tm("val(\{s_dk})")) else { return @tactics.no_tac }
            @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([h_md, h_dk])))
          })
        }),
        @int.asm_arith_tac,
      ]),
      // VC 2: br_if 0 taken -> dup_back (rem_ > avail_, chunk = avail_, mult' = 2*mult + 1)
      seq([
        dup_setup,
        @tactics.thenl(
          @class.asm_cases_tac(tm("word_ult(\{word("rem_")},\{word("avail_")})")),
          @list.List([
            seq([
              @logic.have(
                "false",
                seq([
                  @tactics.first_x_assum(t => {
                    let c = @kernel.concl(t)
                    guard @basics.is_neg(c) && @basics.is_eq(@basics.dest_neg(c)) && @basics.aconv(@equal.rhs(@basics.dest_neg(c)), tm(word("word(0)"))) else { return @tactics.no_tac }
                    @tactics.mp_tac(t)
                  }),
                  arw([@words.thm("WORD_SUB_REFL")]),
                ]),
              ),
              @tactics.first_assum(t => @tactics.contr_tac(t)),
            ]),
            seq([
              @logic.have(
                "!(val(\{word("rem_")}) == val(\{word("avail_")})) && val(\{word("avail_")}) <= val(\{word("rem_")})",
                seq([
                  @tactics.first_x_assum(t => {
                    let c = @kernel.concl(t)
                    guard @basics.is_neg(c) && @basics.is_eq(@basics.dest_neg(c)) && @basics.aconv(@equal.rhs(@basics.dest_neg(c)), tm(word("word(0)"))) else { return @tactics.no_tac }
                    @tactics.mp_tac(t)
                  }),
                  @tactics.first_assum(t => {
                    guard @basics.is_neg(@kernel.concl(t)) && @logic.head_name(@basics.dest_neg(@kernel.concl(t))) == "word_ult" else { return @tactics.no_tac }
                    rw([t])
                  }),
                  @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ult")]))),
                  sd_fact("val_sub_nowrap", [word("rem_"), word("avail_")], @int.asm_arith_tac),
                  rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
                  @int.asm_arith_tac,
                ]),
              ),
              @logic.split_conjs(),
              sd_fact("val_sub_nowrap", [word("rem_"), word("avail_")], @int.asm_arith_tac),
              sd_fact("val_add_nowrap", [word("avail_"), word("avail_")], dup_arith(avail_le, [])),
              sd_fact("val_add_nowrap", [word("cur_"), word("avail_")], dup_arith(avail_le, [
                "!(val(\{word("rem_")}) == val(\{word("avail_")}))",
                "val(\{word("cur_")}) == val(\{sd_fl_ring})+val(\{word("pos")})+(mult : Num)*val(\{s_mdist})",
                "val(\{sd_fl_ring}) == val(\{word("p")})+8192",
                "val(\{word("p")})+40960 <= 4294967296",
              ])),
              @logic.have(
                "\{dup_chunk} == \{word("avail_")}",
                seq([
                  @tactics.first_assum(t => {
                    guard @basics.is_neg(@kernel.concl(t)) && @logic.head_name(@basics.dest_neg(@kernel.concl(t))) == "word_ult" else { return @tactics.no_tac }
                    rw([t])
                  }),
                ]),
              ),
              @logic.have(
                "(2*(mult : Num)+1)*val(\{s_mdist}) == mult*val(\{s_mdist})+val(\{word("avail_")})",
                @logic.solve(
                  seq([
                    rw([arith("∀ m : Num, 2*m == m+m"), @arith.thm("RIGHT_ADD_DISTRIB"), @arith.thm("MULT_CLAUSES")]),
                    @int.asm_arith_tac,
                  ]),
                ),
              ),
              @logic.have(
                "((2*(mult : Num)+1)+1)*val(\{s_mdist}) == val(\{word("avail_")})+val(avail_)",
                @logic.solve(
                  seq([
                    rw([arith("∀ m : Num, 2*m == m+m"), @arith.thm("RIGHT_ADD_DISTRIB"), @arith.thm("MULT_CLAUSES")]),
                    @int.asm_arith_tac,
                  ]),
                ),
              ),
              dup_splice("avail_", avail_le),
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("WORD_VAL")]))),
              sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  rw([@lists.thm("APPEND")]),
                  seq([
                    sd_witness(["2*(mult : Num)+1"]),
                    @tactics.repeat_tac(@tactics.conj_tac),
                    (g) => {
                      if @basics.is_forall(g.1) {
                        fl_forall_tac(g)
                      } else if @logic.head_name(g.1) == "star" {
                        seq([
                          @logic.have(
                            "val(\{word("cur_")})-val(\{sd_fl_ring}) == val(\{word("pos")})+(mult : Num)*val(\{s_mdist}) && " +
                            "val(\{dup_rpos})-val(\{sd_fl_ring}) == val(\{word("pos")})-val(\{s_mdist})",
                            @int.asm_arith_tac,
                          ),
                          @tactics.pop_assum(e_pos => {
                            let (e_cur, e_rpos) = (@bool.conjunct1(e_pos), @bool.conjunct2(e_pos))
                            @tactics.first_assum(h_star => {
                              guard @logic.head_name(@kernel.concl(h_star)) == "star" else { return @tactics.no_tac }
                              @tactics.first_assum(h_ch => {
                                guard @basics.is_eq(@kernel.concl(h_ch)) && @basics.aconv(@equal.lhs(@kernel.concl(h_ch)), tm(dup_chunk)) else { return @tactics.no_tac }
                                @tactics.first_assum(h_spl => {
                                  guard @basics.is_eq(@kernel.concl(h_spl)) && @logic.head_name(@equal.lhs(@kernel.concl(h_spl))) == "APPEND" else { return @tactics.no_tac }
                                  @tactics.first_assum(h_sum => {
                                    guard @basics.is_eq(@kernel.concl(h_sum)) && @basics.aconv(@equal.lhs(@kernel.concl(h_sum)), tm("(2*(mult : Num)+1)*val(\{s_mdist})")) else { return @tactics.no_tac }
                                    @tactics.first_assum(h_md => {
                                      guard @basics.is_eq(@kernel.concl(h_md)) && @basics.aconv(@equal.lhs(@kernel.concl(h_md)), tm("val(\{s_mdist})")) else { return @tactics.no_tac }
                                      @tactics.first_assum(h_dk => {
                                        guard @basics.is_eq(@kernel.concl(h_dk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_dk)), tm("val(\{s_dk})")) else { return @tactics.no_tac }
                                        let h1 = @simp.pure_rewrite_rule(ths([h_ch, e_cur, e_rpos]))(h_star)
                                        let h2 = @simp.pure_rewrite_rule(ths([h_spl, @equal.sym(h_sum), h_md, h_dk]))(h1)
                                        @tactics.accept_tac(h2)
                                      })
                                    })
                                  })
                                })
                              })
                            })
                          }),
                        ])(g)
                      } else if @basics.is_eq(g.1) && @logic.head_name(@equal.lhs(g.1)) == "LENGTH" {
                        seq([
                          @tactics.mp_tac(at("sd_dup_emit_spec", ["(2*(mult : Num)+1)*val(\{s_mdist})", "val(\{word("out")})", "val(\{word("pos")})", "val(\{s_mdist})", word("word(0)"), "(r1 : \{bs})", "(b1 : \{bs})"])),
                          @tactics.thenl(
                            @tactics.ants_tac,
                            @list.List([
                              @int.asm_arith_tac,
                              @tactics.disch_then(t => {
                                @tactics.first_assum(h_md => {
                                  guard @basics.is_eq(@kernel.concl(h_md)) && @basics.aconv(@equal.lhs(@kernel.concl(h_md)), tm("val(\{s_mdist})")) else { return @tactics.no_tac }
                                  @tactics.first_assum(h_dk => {
                                    guard @basics.is_eq(@kernel.concl(h_dk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_dk)), tm("val(\{s_dk})")) else { return @tactics.no_tac }
                                    @tactics.accept_tac(@simp.pure_rewrite_rule(ths([@words.thm("WORD_VAL"), h_md, h_dk]))(@bool.conjunct1(t)))
                                  })
                                })
                              }),
                            ]),
                          ),
                        ])(g)
                      } else {
                        @tactics.first(
                          @list.List([
                            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                            @logic.solve(rw([])),
                            @logic.solve(
                              seq([
                                @tactics.first_assum(h_ch => {
                                  guard @basics.is_eq(@kernel.concl(h_ch)) && @basics.aconv(@equal.lhs(@kernel.concl(h_ch)), tm(dup_chunk)) else { return @tactics.no_tac }
                                  @simp.pure_rewrite_tac(ths([h_ch]))
                                }),
                                @tactics.first_assum(h_md => {
                                  guard @basics.is_eq(@kernel.concl(h_md)) && @basics.aconv(@equal.lhs(@kernel.concl(h_md)), tm("val(\{s_mdist})")) else { return @tactics.no_tac }
                                  @tactics.first_assum(h_dk => {
                                    guard @basics.is_eq(@kernel.concl(h_dk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_dk)), tm("val(\{s_dk})")) else { return @tactics.no_tac }
                                    @tactics.first_assum(h_mlen => {
                                      guard @basics.is_eq(@kernel.concl(h_mlen)) && @basics.aconv(@equal.lhs(@kernel.concl(h_mlen)), tm("val(\{s_mlen})")) else { return @tactics.no_tac }
                                      @tactics.first_assum(h_lk => {
                                        guard @basics.is_eq(@kernel.concl(h_lk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_lk)), tm("val(\{s_lk})")) else { return @tactics.no_tac }
                                        @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([h_md, h_dk, h_mlen, h_lk])))
                                      })
                                    })
                                  })
                                }),
                                @int.asm_arith_tac,
                              ]),
                            ),
                          ]),
                        )(g)
                      }
                    },
                  ]),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
      // VC 3: fall-through -> dup_done (rem_ <= avail_, chunk = rem_, rd' = FST(sd_emit_run(val(s_mlen), ...)))
      seq([
        dup_setup,
        @logic.have(
          "val(\{dup_chunk}) == val(\{word("rem_")}) && val(\{word("rem_")}) <= val(\{word("avail_")})",
          seq([
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_eq(c) && @basics.aconv(@equal.rhs(c), tm(word("word(0)"))) else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            @class.cond_cases_tac,
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ult")]))),
            @tactics.try_tac(@logic.solve(seq([sd_fact("val_sub_nowrap", [word("rem_"), word("avail_")], @int.asm_arith_tac), rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]), @int.asm_arith_tac]))),
            @int.asm_arith_tac,
          ]),
        ),
        @logic.split_conjs(),
        dup_splice("rem_", "val(\{word("rem_")}) <= val(\{word("avail_")})"),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("WORD_VAL")]))),
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @basics.is_forall(g.1) {
            fl_forall_tac(g)
          } else if @logic.head_name(g.1) == "star" {
            seq([
              @logic.have(
                "val(\{word("cur_")})-val(\{sd_fl_ring}) == val(\{word("pos")})+(mult : Num)*val(\{s_mdist}) && " +
                "val(\{dup_rpos})-val(\{sd_fl_ring}) == val(\{word("pos")})-val(\{s_mdist})",
                @int.asm_arith_tac,
              ),
              @tactics.pop_assum(e_pos => {
                let (e_cur, e_rpos) = (@bool.conjunct1(e_pos), @bool.conjunct2(e_pos))
                @tactics.first_assum(h_star => {
                  guard @logic.head_name(@kernel.concl(h_star)) == "star" else { return @tactics.no_tac }
                  @tactics.first_assum(h_ch => {
                    guard @basics.is_eq(@kernel.concl(h_ch)) && @basics.aconv(@equal.lhs(@kernel.concl(h_ch)), tm("val(\{dup_chunk})")) else { return @tactics.no_tac }
                    @tactics.first_assum(h_spl => {
                      guard @basics.is_eq(@kernel.concl(h_spl)) && @logic.head_name(@equal.lhs(@kernel.concl(h_spl))) == "APPEND" else { return @tactics.no_tac }
                      @tactics.first_assum(h_sum => {
                        guard @basics.is_eq(@kernel.concl(h_sum)) && @basics.aconv(@equal.rhs(@kernel.concl(h_sum)), tm("val(\{s_mlen})")) else { return @tactics.no_tac }
                        @tactics.first_assum(h_mlen => {
                          guard @basics.is_eq(@kernel.concl(h_mlen)) && @basics.aconv(@equal.lhs(@kernel.concl(h_mlen)), tm("val(\{s_mlen})")) else { return @tactics.no_tac }
                          @tactics.first_assum(h_lk => {
                            guard @basics.is_eq(@kernel.concl(h_lk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_lk)), tm("val(\{s_lk})")) else { return @tactics.no_tac }
                            let h1 = @simp.pure_rewrite_rule(ths([h_ch, e_cur, e_rpos]))(h_star)
                            let h2 = @simp.pure_rewrite_rule(ths([h_spl, h_sum, h_mlen, h_lk]))(h1)
                            @tactics.accept_tac(h2)
                          })
                        })
                      })
                    })
                  })
                })
              }),
            ])(g)
          } else if @basics.is_eq(g.1) && @logic.head_name(@equal.lhs(g.1)) == "LENGTH" {
            seq([
              @tactics.mp_tac(at("sd_dup_emit_spec", ["val(\{s_mlen})", "val(\{word("out")})", "val(\{word("pos")})", "val(\{s_mdist})", word("word(0)"), "(r1 : \{bs})", "(b1 : \{bs})"])),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([
                  @int.asm_arith_tac,
                  @tactics.disch_then(t => {
                    @tactics.first_assum(h_mlen => {
                      guard @basics.is_eq(@kernel.concl(h_mlen)) && @basics.aconv(@equal.lhs(@kernel.concl(h_mlen)), tm("val(\{s_mlen})")) else { return @tactics.no_tac }
                      @tactics.first_assum(h_lk => {
                        guard @basics.is_eq(@kernel.concl(h_lk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_lk)), tm("val(\{s_lk})")) else { return @tactics.no_tac }
                        @tactics.accept_tac(@simp.pure_rewrite_rule(ths([@words.thm("WORD_VAL"), h_mlen, h_lk]))(@bool.conjunct1(t)))
                      })
                    })
                  }),
                ]),
              ),
            ])(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  )
  let fl_ranked_tac = (rank_tm : String, wits : Array[String]) => {
    seq([
      rw([thm("st")]),
      strip,
      (g) => {
        if @basics.is_eq(g.1) {
          @tactics.first_assum(t => @tactics.accept_tac(t))(g)
        } else {
          seq([
            sd_witness([rank_tm]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([
                  sd_witness(wits),
                  @tactics.repeat_tac(@tactics.conj_tac),
                  (g2) => {
                    if @basics.is_forall(g2.1) {
                      fl_forall_tac(g2)
                    } else {
                      @tactics.first(
                        @list.List([
                          @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                          @logic.solve(rw([])),
                          @logic.solve(@int.asm_arith_tac),
                        ]),
                      )(g2)
                    }
                  },
                ]),
              ]),
            ),
          ])(g)
        }
      },
    ])
  }
  let dup_piece = dup_raw.hide_vars(dup_vars).ranked(
    "fl_dup_loop",
    "duprank",
    "259",
    dup_enter,
    fl_ranked_tac("val(\{word("rem_")})", dup_vars.map(v => "(\{v})")),
    fl_ranked_tac("val(\{word("rem_")})", dup_vars.map(v => "(\{v})")),
  )
  // Fallback byte loop ($copy) inside emit_else: exact same rank `val(rem_)` -> sd_emit_run!
  let copy_vars = ["done_ : Num", "rem_ : Word[32]", "out_ : Word[32]", "pos_ : Word[32]", "bbyte : Word[32]", "rc : " + bs, "bc : " + bs]
  let copy_locs = (rem_ : String, out_ : String, pos_ : String, bbyte : String) => {
    mk_locs(
      "nbits", pos_, bbyte, out_, "hist", "bitbuf", "used", s_mlen, s_w, s_mdist,
      rem_, s_ent, s_dsym, s_tot, s_avail, s_peek, s_cur, s_chunk, s_lk, s_dk,
      s_nextw, s_d_, s_rpos,
    )
  }
  let copy_inv_fact = "\{after_commit_fact} && 0 < val(rem_) && (done_ : Num)+val(rem_) == val(\{s_mlen}) && " +
    "val(out_) == val(out)+done_ && val(pos_) == MOD(val(pos)+done_,32768) && val(pos_) < 32768 && " +
    "LENGTH((rc : \{bs})) == 32768 && LENGTH((bc : \{bs})) == val(cap) && " +
    "sd_emit_run(val(rem_),out_,pos_,\{s_mdist},bbyte,rc,bc) == sd_emit_run(val(\{s_mlen}),out,pos,\{s_mdist},word(0),r1,b1)"
  let copy_ex = (fact : String) => {
    let mem = sd_fl_mem(sd_fl_cnames, "(rc : \{bs})", "(bc : \{bs})")
    let qs = copy_vars.map(x => "∃ \{x}, ").join("")
    "\{state_lambda}\{qs}((\{sd_fl_guard}) && (\{fact})) && st(NIL,\{values(copy_locs("rem_", "out_", "pos_", "bbyte"))},\{mem})(vs,lc,gs,ms,h)"
  }
  let copy_back = copy_ex("\{copy_inv_fact} && val(rem_) < (copyrank : Num)")
  let copy_done_fact = "\{after_commit_fact} && val(out_) == val(out)+val(\{s_mlen}) && val(pos_) == MOD(val(pos)+val(\{s_mlen}),32768) && val(pos_) < 32768 && " +
    "LENGTH((rc : \{bs})) == 32768 && LENGTH((bc : \{bs})) == val(cap) && " +
    "((rc : \{bs}),(bc : \{bs})) == sd_emit_run(val(\{s_mlen}),out,pos,\{s_mdist},word(0),r1,b1)"
  let copy_done = copy_ex(copy_done_fact)
  let copy_enter = copy_ex("\{copy_inv_fact} && (done_ : Num) == 0")
  let copy_ctx = sd_fr_goal_with(emit_in_if, copy_vars, copy_back, "copyrank")
  let copy_b = "EL(val(word_and(word_sub(\{word("pos_")},\{s_mdist}),word(32767))),(rc : \{bs}))"
  let copy_step_facts = seq([
    cap_lt_2p32,
    sd_fact("sd_ring_advance", [word("pos_")], @int.asm_arith_tac),
    sd_fact("sd_fl_ring_mod", ["val(\{word("pos_")})"], @int.asm_arith_tac),
    sd_fact("sd_ring_index", [word("pos_"), s_mdist], @int.asm_arith_tac),
    sd_fact("val_add_nowrap", [word("out_"), word("word(1)")], seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac])),
    sd_fact("val_sub_nowrap", [word("rem_"), word("word(1)")], seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac])),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")]))),
    @logic.have(
      "MOD(val(\{word("pos_")})+1,32768) == MOD(val(\{word("pos")})+SUC((done_ : Num)),32768)",
      @logic.solve(
        seq([
          @logic.have("val(\{word("pos")})+SUC((done_ : Num)) == (val(pos)+done_)+1", @int.arith_tac),
          @tactics.pop_assum(e => rw([e])),
          @logic.have("MOD(1,32768) == 1", seq([@tactics.conv_tac(@calc_num.num_reduce_conv), rw([])])),
          @tactics.pop_assum(m1 => {
            seq([
              @tactics.conv_tac(@equal.rand_conv(@simp.rewr_conv(@equal.gsym(@arith.thm("MOD_ADD_MOD"))))),
              @tactics.undisch_tac(tm("val(\{word("pos_")}) == MOD(val(\{word("pos")})+(done_ : Num),32768)")),
              @tactics.disch_then(ep => rw([ep, m1])),
            ])
          }),
        ]),
      ),
    ),
    @logic.have(
      "!(\{s_mdist} == word(0))",
      @logic.solve(seq([rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]), @int.asm_arith_tac])),
    ),
    @logic.have(
      "val(\{word("rem_")}) == SUC(val(word_sub(\{word("rem_")},word(1))))",
      @int.asm_arith_tac,
    ),
    @logic.have(
      "sd_emit_run(val(word_sub(\{word("rem_")},word(1))),word_add(\{word("out_")},word(1)),word_and(word_add(\{word("pos_")},word(1)),word(32767)),\{s_mdist},word_zx(\{copy_b}),list_update((rc : \{bs}),val(\{word("pos_")}),\{copy_b}),list_update((bc : \{bs}),val(\{word("out_")}),\{copy_b})) == sd_emit_run(val(\{s_mlen}),\{word("out")},\{word("pos")},\{s_mdist},word(0),(r1 : \{bs}),(b1 : \{bs}))",
      @logic.solve(
        seq([
          @tactics.undisch_tac(tm("sd_emit_run(val(\{word("rem_")}),\{word("out_")},\{word("pos_")},\{s_mdist},\{word("bbyte")}, (rc : \{bs}),(bc : \{bs})) == sd_emit_run(val(\{s_mlen}),\{word("out")},\{word("pos")},\{s_mdist},word(0),(r1 : \{bs}),(b1 : \{bs}))")),
          @tactics.first_assum(t => {
            guard @basics.is_eq(@kernel.concl(t)) && @basics.aconv(@equal.lhs(@kernel.concl(t)), tm("val(\{word("rem_")})")) else { return @tactics.no_tac }
            @tactics.conv_tac(@equal.land_conv(@equal.land_conv(@equal.rator_conv(@equal.rator_conv(@equal.rator_conv(@equal.rator_conv(@equal.rator_conv(@equal.rator_conv(@equal.rand_conv(@simp.rewr_conv(t)))))))))))
          }),
          @tactics.conv_tac(@equal.land_conv(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([thm("sd_emit_run")]))))),
          @tactics.first_assum(t => {
            guard @basics.is_neg(@kernel.concl(t)) && @basics.is_eq(@basics.dest_neg(@kernel.concl(t))) && @basics.aconv(@equal.lhs(@basics.dest_neg(@kernel.concl(t))), tm(s_mdist)) else { return @tactics.no_tac }
            rw([thm("sd_emit_byte"), t, thm("sd_fl_zx8")])
          }),
        ]),
      ),
    ),
  ])
  let copy_raw = scalar_piece(
    "fl_copy_body",
    copy_ctx,
    tm(fl_view(copy_locs("rem_", "out_", "pos_", "bbyte"), "\{copy_inv_fact} && val(rem_) == (copyrank : Num)", r="(rc : \{bs})", b="(bc : \{bs})")),
    @basics.dest_list(@kernel.rand(copy_loop)).to_array(),
    tm(copy_done),
    extra_rules=fl_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: ring load8
      seq([
        ring_base_fact,
        sd_fact("sd_ring_index", [word("pos_"), s_mdist], @int.asm_arith_tac),
        arw([thm("ring_slot")]),
        @int.asm_arith_tac,
      ]),
      // VC 2: dst store8
      seq([
        sd_fact("val_add_nowrap", [word("dst"), word("off")], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
      // VC 3: ring store8
      seq([
        ring_base_fact,
        @int.asm_arith_tac,
      ]),
      // VC 4: br_if 0 taken -> copy_back
      seq([
        copy_step_facts,
        @logic.have(
          "!(val(word_sub(\{word("rem_")},word(1))) == 0)",
          @logic.solve(
            seq([
              @tactics.first_x_assum(t => {
                let c = @kernel.concl(t)
                guard @basics.is_neg(c) && @basics.is_eq(@basics.dest_neg(c)) && @logic.head_name(@equal.lhs(@basics.dest_neg(c))) == "word_sub" && @basics.aconv(@equal.rhs(@basics.dest_neg(c)), tm(word("word(0)"))) else { return @tactics.no_tac }
                @tactics.mp_tac(t)
              }),
              rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
            ]),
          ),
        ),
        sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              sd_witness([
                "SUC((done_ : Num))",
                "list_update((rc : \{bs}),val(\{word("pos_")}),\{copy_b})",
                "list_update((bc : \{bs}),val(\{word("out_")}),\{copy_b})",
              ]),
              @tactics.repeat_tac(@tactics.conj_tac),
              (g) => {
                if @basics.is_forall(g.1) {
                  fl_forall_tac(g)
                } else if @logic.head_name(g.1) == "star" {
                  @tactics.first_assum(h_star => {
                    guard @logic.head_name(@kernel.concl(h_star)) == "star" else { return @tactics.no_tac }
                    @tactics.accept_tac(@simp.pure_rewrite_rule(ths([thm("sd_fl_zx8")]))(h_star))
                  })(g)
                } else {
                  @tactics.first(
                    @list.List([
                      @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                      @logic.solve(rw([])),
                      @logic.solve(seq([@tactics.first_assum(h_mlen => { guard @basics.is_eq(@kernel.concl(h_mlen)) && @basics.aconv(@equal.lhs(@kernel.concl(h_mlen)), tm("val(\{s_mlen})")) else { return @tactics.no_tac }; @tactics.first_assum(h_lk => { guard @basics.is_eq(@kernel.concl(h_lk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_lk)), tm("val(\{s_lk})")) else { return @tactics.no_tac }; @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([h_mlen, h_lk]))) }) }), @tactics.first_assum(t => @tactics.accept_tac(t))])),
                      @logic.solve(seq([arw([thm("length_list_update"), @arith.thm("MOD_LT_EQ"), arith("!(32768 == 0)")]), @int.asm_arith_tac])),
                      @logic.solve(seq([@tactics.first_assum(h_mlen => { guard @basics.is_eq(@kernel.concl(h_mlen)) && @basics.aconv(@equal.lhs(@kernel.concl(h_mlen)), tm("val(\{s_mlen})")) else { return @tactics.no_tac }; @tactics.first_assum(h_lk => { guard @basics.is_eq(@kernel.concl(h_lk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_lk)), tm("val(\{s_lk})")) else { return @tactics.no_tac }; @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([h_mlen, h_lk]))) }) }), @int.asm_arith_tac])),
                    ]),
                  )(g)
                }
              },
            ]),
          ]),
        ),
      ]),
      // VC 5: fall-through -> copy_done (rem_ - 1 == 0)
      seq([
        copy_step_facts,
        @logic.have(
          "val(word_sub(\{word("rem_")},word(1))) == 0",
          seq([
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_eq(c) && @basics.aconv(@equal.rhs(c), tm(word("word(0)"))) else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
          ]),
        ),
        @logic.have("SUC((done_ : Num)) == val(\{s_mlen})", @int.asm_arith_tac),
        sd_witness([
          "list_update((rc : \{bs}),val(\{word("pos_")}),\{copy_b})",
          "list_update((bc : \{bs}),val(\{word("out_")}),\{copy_b})",
        ]),
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @basics.is_forall(g.1) {
            fl_forall_tac(g)
          } else if @logic.head_name(g.1) == "star" {
            @tactics.first_assum(h_star => {
              guard @logic.head_name(@kernel.concl(h_star)) == "star" else { return @tactics.no_tac }
              @tactics.accept_tac(@simp.pure_rewrite_rule(ths([thm("sd_fl_zx8")]))(h_star))
            })(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(seq([
                  @tactics.first_assum(h_z => {
                    guard @basics.is_eq(@kernel.concl(h_z)) && @basics.aconv(@equal.lhs(@kernel.concl(h_z)), tm("val(word_sub(\{word("rem_")},word(1)))")) else { return @tactics.no_tac }
                    @tactics.first_assum(h_em => {
                      guard @basics.is_eq(@kernel.concl(h_em)) && @logic.head_name(@equal.lhs(@kernel.concl(h_em))) == "sd_emit_run" && @logic.show(@equal.lhs(@kernel.concl(h_em))).contains("word_sub") else { return @tactics.no_tac }
                      @tactics.first_assum(h_mlen => {
                        guard @basics.is_eq(@kernel.concl(h_mlen)) && @basics.aconv(@equal.lhs(@kernel.concl(h_mlen)), tm("val(\{s_mlen})")) else { return @tactics.no_tac }
                        @tactics.first_assum(h_lk => {
                          guard @basics.is_eq(@kernel.concl(h_lk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_lk)), tm("val(\{s_lk})")) else { return @tactics.no_tac }
                          @tactics.accept_tac(@simp.pure_rewrite_rule(ths([h_z, thm("sd_emit_run"), h_mlen, h_lk]))(h_em))
                        })
                      })
                    })
                  }),
                ])),
                @logic.solve(seq([arw([thm("length_list_update"), @arith.thm("MOD_LT_EQ"), arith("!(32768 == 0)")]), @int.asm_arith_tac])),
                @logic.solve(seq([
                  @tactics.first_assum(h_mlen => {
                    guard @basics.is_eq(@kernel.concl(h_mlen)) && @basics.aconv(@equal.lhs(@kernel.concl(h_mlen)), tm("val(\{s_mlen})")) else { return @tactics.no_tac }
                    @tactics.first_assum(h_lk => {
                      guard @basics.is_eq(@kernel.concl(h_lk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_lk)), tm("val(\{s_lk})")) else { return @tactics.no_tac }
                      @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([h_mlen, h_lk])))
                    })
                  }),
                  @int.asm_arith_tac,
                ])),
              ]),
            )(g)
          }
        },
      ]),
    ],
  )
  let copy_piece = copy_raw.hide_vars(copy_vars).ranked(
    "fl_copy_loop",
    "copyrank",
    "259",
    copy_enter,
    fl_ranked_tac("val(\{word("rem_")})", copy_vars.map(v => "(\{v})")),
    fl_ranked_tac("val(\{word("rem_")})", copy_vars.map(v => "(\{v})")),
  )
  let fl_norm_len_dist = @tactics.first_assum(h_md => {
    guard @basics.is_eq(@kernel.concl(h_md)) && @basics.aconv(@equal.lhs(@kernel.concl(h_md)), tm("val(\{s_mdist})")) else { return @tactics.no_tac }
    @tactics.first_assum(h_dk => {
      guard @basics.is_eq(@kernel.concl(h_dk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_dk)), tm("val(\{s_dk})")) else { return @tactics.no_tac }
      @tactics.first_assum(h_mlen => {
        guard @basics.is_eq(@kernel.concl(h_mlen)) && @basics.aconv(@equal.lhs(@kernel.concl(h_mlen)), tm("val(\{s_mlen})")) else { return @tactics.no_tac }
        @tactics.first_assum(h_lk => {
          guard @basics.is_eq(@kernel.concl(h_lk)) && @basics.aconv(@equal.lhs(@kernel.concl(h_lk)), tm("val(\{s_lk})")) else { return @tactics.no_tac }
          @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([h_md, h_dk, h_mlen, h_lk])))
        })
      })
    })
  })
  // Wire emit_then (prep + dup_piece + dst_copy + hist_update) and emit_else (prep + copy_piece + hist_update)
  let emit_then_prep = scalar_piece(
    "fl_dup_prep",
    emit_in_if,
    tm(fl_view(std_locs, "\{after_commit_fact} && !(\{emit_cond} == word(0))")),
    emit_then[:14].to_owned(),
    tm(dup_enter),
    rws=fl_rws,
    vcs=[
      seq([
        @logic.have(
          "val(\{word("pos")})+val(\{s_mlen}) <= 32768 && val(\{s_mdist}) <= val(\{word("pos")})",
          seq([
            @tactics.first_x_assum(t => {
              guard @basics.is_neg(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("word_and") else { return @tactics.no_tac }
              @tactics.mp_tac(t)
            }),
            rw([@wasm.thm("wasm_bool")]),
            @class.cond_cases_tac,
            @tactics.try_tac(@logic.solve(seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])]))),
            @class.cond_cases_tac,
            @tactics.try_tac(@logic.solve(seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])]))),
            @tactics.disch_tac,
            sd_fact("val_add_nowrap", [word("pos"), s_mlen], @int.asm_arith_tac),
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ule"), thm("val_uge"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]))),
            @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
            @int.asm_arith_tac,
          ]),
        ),
        @logic.split_conjs(),
        ring_base_fact,
        sd_fact("val_add_nowrap", [word("pos"), sd_fl_ring], @int.asm_arith_tac),
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @basics.is_forall(g.1) {
            fl_forall_tac(g)
          } else if @logic.head_name(g.1) == "star" {
            seq([rw([thm("sd_emit_run"), @pair.thm("FST")]), @tactics.first_assum(t => @tactics.accept_tac(t))])(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(seq([rw([thm("sd_emit_run"), @pair.thm("FST")]), @tactics.first_assum(t => @tactics.accept_tac(t))])),
                @logic.solve(seq([fl_norm_len_dist, @int.asm_arith_tac])),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  )
  let emit_then_tail_vc = (hi_val : String) => {
    let dup_r_term = "FST(sd_emit_run(val(\{s_mlen}),\{word("out")},\{word("pos")},\{s_mdist},word(0),(r1 : \{bs}),(b1 : \{bs})))"
    let dup_b_term = "SND(sd_emit_run(val(\{s_mlen}),\{word("out")},\{word("pos")},\{s_mdist},word(0),(r1 : \{bs}),(b1 : \{bs})))"
    seq([
      cap_lt_2p32,
      ring_base_fact,
      sd_fact("val_add_nowrap", [word("dst"), word("off")], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [word("pos"), sd_fl_ring], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [word("out"), sd_fl_dbase], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [word("out"), s_mlen], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [word("pos"), s_mlen], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [word("hist"), s_mlen], @int.asm_arith_tac),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ugt"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]))),
      @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
      sd_fact("sd_dup_dst_copy", ["val(\{s_mlen})", "val(\{word("out")})", "val(\{word("pos")})", "val(\{s_mdist})", "(r1 : \{bs})", "(b1 : \{bs})"], @int.asm_arith_tac),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("WORD_VAL")]))),
      @tactics.mp_tac(at("sd_dup_emit_spec", ["val(\{s_mlen})", "val(\{word("out")})", "val(\{word("pos")})", "val(\{s_mdist})", word("word(0)"), "(r1 : \{bs})", "(b1 : \{bs})"])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([@words.thm("WORD_VAL")]))(t)))]),
      ),
      @logic.have(
        "val(word_and(word_add(\{word("pos")},\{s_mlen}),word(32767))) == MOD(val(pos)+val(\{s_mlen}),32768)",
        seq([rw([thm("sd_fl_and32767")]), @tactics.conv_tac(@calc_num.num_reduce_conv), arw([])]),
      ),
      @logic.have(
        "val(word_and(word_add(\{word("pos")},\{s_mlen}),word(32767))) < 32768",
        seq([arw([]), rw([@arith.thm("MOD_LT_EQ"), arith("!(32768 == 0)")])]),
      ),
      sd_witness([
        "SUC((k : Num))",
        "(q1 : Num)+val(\{s_w})+val(\{s_d_})+val(\{s_dk})",
        dup_r_term,
        dup_b_term,
        sc_with([(4, "rem_"), (8, "avail_"), (10, "cur_"), (11, "chunk_"), (16, dup_rpos)]),
      ]),
      rw([@pair.thm("FST"), @pair.thm("SND")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      (g) => {
        if @logic.head_name(g.1) == "sd_fast_trace" {
          match_trace_tac(hi_val, "word_and(word_add(\{word("pos")},\{s_mlen}),word(32767))", "word_add(\{word("out")},\{s_mlen})", dup_r_term, dup_b_term)(g)
        } else if @logic.head_name(g.1) == "star" {
          seq([
            @logic.have(
              "val(word_add(\{word("out")},\{sd_fl_dbase}))-val(\{sd_fl_dbase}) == val(\{word("out")}) && " +
              "val(word_add(\{word("pos")},\{sd_fl_ring}))-val(\{sd_fl_ring}) == val(\{word("pos")})",
              @int.asm_arith_tac,
            ),
            @tactics.pop_assum(ep => {
              let (e_out, e_pos) = (@bool.conjunct1(ep), @bool.conjunct2(ep))
              @tactics.first_assum(h_star => {
                guard @logic.head_name(@kernel.concl(h_star)) == "star" else { return @tactics.no_tac }
                @tactics.first_assum(h_dc => {
                  guard @basics.is_eq(@kernel.concl(h_dc)) && @logic.head_name(@equal.lhs(@kernel.concl(h_dc))) == "APPEND" else { return @tactics.no_tac }
                  let h1 = @simp.pure_rewrite_rule(ths([e_out, e_pos]))(h_star)
                  let h2 = @simp.pure_rewrite_rule(ths([h_dc]))(h1)
                  @tactics.accept_tac(h2)
                })
              })
            }),
          ])(g)
        } else {
          @tactics.first(
            @list.List([
              @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
              @logic.solve(seq([fl_norm_len_dist, @int.asm_arith_tac])),
              @logic.solve(seq([arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32"), @lists.thm("APPEND_ASSOC")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
              @logic.solve(@int.asm_arith_tac),
            ]),
          )(g)
        }
      },
    ])
  }
  let emit_then_tail = scalar_piece(
    "fl_dup_tail",
    emit_in_if,
    tm(fl_view(dup_locs("rem_", "avail_", "cur_", "chunk_"), dup_done_fact, r="(rd : \{bs})")),
    emit_then[15:].to_owned(),
    tm(emit_mid),
    extra_rules=["sd_fl_dst_copy3"],
    rws=fl_rws,
    vcs=[
      // VC 1: sd_fl_dst_copy3 side condition
      seq([
        ring_base_fact,
        sd_fact("val_add_nowrap", [word("dst"), word("off")], @int.asm_arith_tac),
        sd_fact("val_add_nowrap", [word("pos"), sd_fl_ring], @int.asm_arith_tac),
        sd_fact("val_add_nowrap", [word("out"), sd_fl_dbase], @int.asm_arith_tac),
        fl_norm_len_dist,
        @int.asm_arith_tac,
      ]),
      // VC 2: hist + mlen > 32768 -> word(32768)
      emit_then_tail_vc("word(32768)"),
      // VC 3: hist + mlen <= 32768 -> word_add(hist, s_mlen)
      emit_then_tail_vc("word_add(\{word("hist")},\{s_mlen})"),
    ],
  ).hide_vars(dup_vars)
  let emit_else_prep = scalar_piece(
    "fl_copy_prep",
    emit_in_if,
    tm(fl_view(std_locs, "\{after_commit_fact} && \{emit_cond} == word(0)")),
    emit_else[:2].to_owned(),
    tm(copy_enter),
    rws=fl_rws,
    vcs=[
      seq([
        @logic.have(
          "!(\{s_mdist} == word(0))",
          @logic.solve(seq([rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]), @int.asm_arith_tac])),
        ),
        sd_witness(["(r1 : \{bs})", "(b1 : \{bs})"]),
        @tactics.repeat_tac(@tactics.conj_tac),
        (g) => {
          if @basics.is_forall(g.1) {
            fl_forall_tac(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(seq([@tactics.match_mp_tac(thm("sd_fl_emit_run_x")), @tactics.first_assum(t => @tactics.accept_tac(t))])),
                @logic.solve(seq([@tactics.match_mp_tac(@equal.gsym(@arith.thm("MOD_LT"))), @int.asm_arith_tac])),
                @logic.solve(seq([fl_norm_len_dist, @int.asm_arith_tac])),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  )
  let emit_else_tail_vc = (hi_val : String) => {
    seq([
      sd_fact("val_add_nowrap", [word("hist"), s_mlen], @int.asm_arith_tac),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ugt"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]))),
      @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
      sd_witness([
        "SUC((k : Num))",
        "(q1 : Num)+val(\{s_w})+val(\{s_d_})+val(\{s_dk})",
        "(rc : \{bs})",
        "(bc : \{bs})",
        sc_with([(0, "bbyte"), (4, "rem_")]),
      ]),
      rw([@pair.thm("FST"), @pair.thm("SND")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      (g) => {
        if @logic.head_name(g.1) == "sd_fast_trace" {
          match_trace_tac(hi_val, "pos_", "out_", "(rc : \{bs})", "(bc : \{bs})")(g)
        } else {
          @tactics.first(
            @list.List([
              @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
              @logic.solve(seq([fl_norm_len_dist, @int.asm_arith_tac])),
              @logic.solve(seq([arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32"), @lists.thm("APPEND_ASSOC")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
              @logic.solve(@int.asm_arith_tac),
            ]),
          )(g)
        }
      },
    ])
  }
  let emit_else_tail = scalar_piece(
    "fl_copy_tail",
    emit_in_if,
    tm(fl_view(copy_locs("rem_", "out_", "pos_", "bbyte"), copy_done_fact, r="(rc : \{bs})", b="(bc : \{bs})")),
    emit_else[3:].to_owned(),
    tm(emit_mid),
    rws=fl_rws,
    vcs=[
      emit_else_tail_vc("word(32768)"),
      emit_else_tail_vc("word_add(\{word("hist")},\{s_mlen})"),
    ],
  ).hide_vars(copy_vars)
  let emit_yes = emit_then_prep.then_(dup_piece).then_(emit_then_tail)
  let emit_no = emit_else_prep.then_(copy_piece).then_(emit_else_tail)
  let emit_branch = sd_fr_branch(
    emit_if,
    emit_cond,
    emit_yes,
    emit_no,
    tm(fl_st(std_locs, after_commit_fact)),
  )
  let fl_emit_br = scalar_piece(
    "fl_emit_br",
    blk_ctx,
    tm(fl_view(emit_locs_old, post_emit_fact, stack=["hist"])),
    blk[201:].to_owned(),
    tm(loop_exit),
    rws=fl_rws,
    vcs=[
      seq([
        sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_var]),
              arw([@lists.thm("APPEND_ASSOC")]),
            ]),
          ]),
        ),
      ]),
    ],
  ).hide_vars(emit_mid_vars)
  let frag_emit = scalar_piece(
    "fl_emit_cmp",
    blk_ctx,
    tm(fl_view(std_locs, after_commit_fact)),
    blk[191:200].to_owned(),
    emit_branch.entry(),
    rws=fl_rws,
    vcs=[seq([rw([thm("st")]), arw([@lists.thm("APPEND_ASSOC")])])],
  ).then_(emit_branch).then_(fl_emit_br).hide_vars(fl_state_vars)
  // Compose entire block body and wrap in Block + Loop!
  let full_blk = frag_head
    .then_(frag_refill)
    .then_(frag_ll_lit)
    .then_(frag_mlen)
    .then_(frag_dist)
    .then_(frag_commit)
    .then_(frag_emit)
    .strengthen_pre_under(
      tm(fl_st(std_locs, "\{fl_inv_fact} && val(cap)-val(out) == (trank : Num)")),
      tm("true"),
    )
    .block(@kernel.rand(parts(tok_block)[0]))
    .strengthen_pre_under(
      tm(fl_view(std_locs, "\{fl_inv_fact} && val(cap)-val(out) == (trank : Num)")),
      tm("true"),
    )
  let tok_piece = full_blk.hide_vars(fl_state_vars).ranked(
    "fl_tok_loop",
    "trank",
    "val(\{word("cap")})+1",
    loop_enter,
    fl_ranked_tac("val(\{word("cap")})-val(\{word("out")})", fl_state_terms),
    fl_ranked_tac("val(\{word("cap")})-val(\{word("out")})", fl_state_terms),
  )
  // C. Epilogue ins[43..88]:
  //   ins[43..47]: if out == c4 { return 0 } (no memory access -> runs on sd_fl_mem directly!)
  //   ins[47..]: putback + 7 stores + load c40 + return 1 (runs on sd_fl_cells_front, swapped via sd_fl_mem_swap!)
  let epi_mid_fact = "\{fl_inv_fact} && val(c4) < val(out)"
  let epi_mid = fl_ex(epi_mid_fact)
  let epi_check = scalar_piece(
    "fl_epi_check",
    body,
    tm(fl_view(std_locs, fl_inv_fact)),
    ins[43:47].to_owned(),
    tm(epi_mid),
    rws=fl_rws,
    vcs=[
      // VC 1: out == c4 -> return 0 (all memory unchanged!)
      seq([
        @tactics.first_assum(t => {
          guard @logic.head_name(@kernel.concl(t)) == "sd_fast_trace" else { return @tactics.no_tac }
          @tactics.mp_tac(@drule.match_mp(thm("sd_fast_trace_progress"))(t))
        }),
        @tactics.first_assum(t => {
          guard @basics.is_eq(@kernel.concl(t)) && @basics.aconv(@equal.lhs(@kernel.concl(t)), tm(word("out"))) else { return @tactics.no_tac }
          @tactics.disch_then(u => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([t]))(u)))
        }),
        sd_witness(["(NIL : List[Value])", "[V_num(ConstInt32(word(0)))]"]),
        rw([@lists.thm("APPEND")]),
        @tactics.disj1_tac,
        @logic.subst_only("b1"),
        @logic.subst_only("r1"),
        arw([]),
      ]),
      // VC 2: !(out == c4) -> val(c4) < val(out) -> epi_mid
      seq([
        @tactics.first_x_assum(t => {
          let c = @kernel.concl(t)
          guard @basics.is_neg(c) && @basics.is_eq(@basics.dest_neg(c)) else { return @tactics.no_tac }
          @tactics.mp_tac(t)
        }),
        rw([@equal.gsym(@words.thm("VAL_EQ"))]),
        @tactics.disch_tac,
        sd_witness(["(k : Num)", "(q1 : Num)", "(r1 : \{bs})", "(b1 : \{bs})", sc_var]),
        arw([@lists.thm("APPEND_ASSOC")]),
        @int.asm_arith_tac,
      ]),
    ],
  ).hide_vars(fl_state_vars)
  let epi_front_view = "\{state_lambda}((\{sd_fl_guard}) && (\{epi_mid_fact})) && st(NIL,\{values(std_locs)},\{sd_fl_cells_front(sd_fl_cnames, "(r1 : \{bs})", "(b1 : \{bs})")})(vs,lc,gs,ms,h)"
  let epi_swap_eq = @simp.pure_rewrite_conv(ths([thm("sd_fl_mem_swap")]))(a[7])
  let epi_post_front = @equal.rhs(@kernel.concl(epi_swap_eq))
  let epi_store_raw = scalar_piece(
    "fl_epi_store",
    body,
    tm(epi_front_view),
    ins[47:].to_owned(),
    epi_post_front,
    rws=fl_rws,
    vcs=[
      seq([
        sd_fact(
          "sd_fast_trace_progress",
          [
            "(k : Num)", "(ll : \{sd_ns})", "(dd : \{sd_ns})",
            "APPEND((base : \{bs}),(input : \{bs}))", "val(\{word("c44")})",
            "(q0 : Num)", "val(\{word("c56")})", "val(\{word("c60")})", "val(\{word("c4")})",
            "(ring : \{bs})", "(buf : \{bs})",
            "(q1 : Num)", "val(\{word("hist")})", "val(\{word("pos")})", "val(\{word("out")})",
            "(r1 : \{bs})", "(b1 : \{bs})",
          ],
          @tactics.first_assum(t => @tactics.accept_tac(t)),
        ),
        @logic.have(
          "0 < (k : Num)",
          seq([
            @tactics.thenl(
              @class.asm_cases_tac(tm("(k : Num) == 0")),
              @list.List([
                seq([@logic.subst_only("k"), @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_fast_trace")]))), @int.asm_arith_tac]),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
        ),
        @logic.have(
          "val(word_jushr(\{word("nbits")},word(3))) == DIV(val(nbits),8)",
          seq([
            rw([@words.thm("word_jushr"), @words.thm("VAL_WORD_USHR"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            rw([]),
          ]),
        ),
        @logic.have(
          "val(word_and(\{word("nbits")},word(7))) == MOD(val(nbits),8)",
          seq([rw([thm("sd_fl_and7")]), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
        ),
        @logic.have(
          "MOD(val(\{word("nbits")}),8) < 8",
          seq([
            @tactics.assume_tac(@bool.conjunct2(@bool.mp(@bool.ispecl(@list.List([tm("val(\{word("nbits")})"), tm("8")]), @arith.thm("DIVISION")), arith("!(8 == 0)")))),
            @int.asm_arith_tac,
          ]),
        ),
        sd_fact(
          "sd_fl_putback",
          [
            "LENGTH((base : \{bs}))", "val(\{word("c0")})", "val(\{word("c52")})",
            "(q0 : Num)", "val(\{word("used")})", "val(\{word("nbits")})", "(q1 : Num)",
          ],
          @int.asm_arith_tac,
        ),
        sd_fact("val_sub_nowrap", [word("used"), "word_jushr(\{word("nbits")},word(3))"], @int.asm_arith_tac),
        sd_fact(
          "sd_fl_mask_bits",
          [
            "APPEND((base : \{bs}),(input : \{bs}))", "(q1 : Num)",
            word("bitbuf"), "val(\{word("nbits")})", "word_and(\{word("nbits")},word(7))",
          ],
          seq([
            @tactics.mp_tac(@bool.mp(@bool.ispecl(@list.List([tm("val(\{word("nbits")})"), tm("8")]), @arith.thm("DIVISION")), arith("!(8 == 0)"))),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.disj2_tac,
        sd_witness([
          "(k : Num)",
          "word_sub(\{word("used")},word_jushr(\{word("nbits")},word(3)))",
          word("out"),
          "word_and(\{word("bitbuf")},word_sub(word_jshl(word(1),word_and(\{word("nbits")},word(7))),word(1)))",
          "word_and(\{word("nbits")},word(7))",
          word("hist"),
          word("pos"),
          "(q1 : Num)",
          "(r1 : \{bs})",
          "(b1 : \{bs})",
        ]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  ).hide_vars(fl_state_vars)
  let epi_store = {
    let ea = parts(@kernel.concl(epi_store_raw.safe))
    let epi_ent = @tactics.prove(
      @basics.list_mk_icomb("sd_entails", @list.List([tm(epi_mid), ea[5]])),
      seq([
        rw([thm("sd_entails")]),
        @tactics.conv_tac(sd_beta()),
        rw([thm("sd_fl_mem_swap")]),
        @logic.show_goal("epi_ent"),
      ]),
    )
    let pre_ok = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(epi_ent)
    let safe_pre = @bool.mp(
      @bool.ispecl(
        @list.List(ea[:6].to_owned() + [tm(epi_mid)] + ea[6:9].to_owned()),
        thm("sl_pre_g"),
      ),
      @bool.conj(pre_ok, epi_store_raw.safe),
    )
    let sa = parts(@kernel.concl(safe_pre))
    let conseq = @bool.ispecl(
      @list.List(sa[:6].to_owned() + [sa[5], sa[6], sa[7], a[7], sa[8], sa[8]]),
      thm("sl_conseq_g"),
    )
    let need = @basics.dest_imp(@kernel.concl(conseq)).0
    let c = @basics.conjuncts(need).to_array()
    let id_pre = @tactics.prove(c[0], seq([rw([]), @logic.show_goal("id_pre")]))
    let post_ok = @tactics.prove(
      c[2],
      seq([
        @tactics.conv_tac(sd_beta()),
        @simp.pure_rewrite_tac(ths([thm("sd_fl_mem_swap")])),
        rw([]),
        @logic.show_goal("epi_post_ok"),
      ]),
    )
    let len_ok = @tactics.prove(c[3], seq([rw([]), @logic.show_goal("len_ok")]))
    let lab_ok = @tactics.prove(c[4], seq([gen, @tactics.disch_tac, arw([]), @logic.show_goal("lab_ok")]))
    let safe = @bool.mp(
      conseq,
      @bool.conj(id_pre, @bool.conj(safe_pre, @bool.conj(post_ok, @bool.conj(len_ok, lab_ok)))),
    )
    let term = sd_with_pre(@logic.total_g(epi_store_raw.safe, epi_store_raw.term), epi_ent).term
    { safe, term }
  }
  let epilogue = epi_check.then_(epi_store)
  ctx.finish(f, prologue.then_(tok_piece).then_(epilogue))
}
