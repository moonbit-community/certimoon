// The width pass borrows exactly one slot and the 230-byte builder
// destination. The old bytes are also needed on a short read.

///|
fn sd_cl_point() -> Unit raise {
  sd_header_point_rule(
    6,
    facts => {
      sd_header_field_select(6, facts, data => {
        let select = (path : String, extra : Array[@kernel.Thm]) => {
          sd_apply(sd_instance("sd_header_step_6_" + path, []), data + extra)
        }
        let run = data.filter(t => {
            @logic.head_name(@kernel.concl(t)) == "sd_running"
          })[0]
        let bounds = sd_fields(
          @bool.mp(at("sd_header_limits", ["(view : \{bs})"]), run),
        )
        let limit = sd_apply(bounds[3], data)
        sd_decide(tm(sd_cl_path("width")), (more, test_) => {
          if more {
            return select("width", [test_])
          }
          let full = sd_arithmetic(
            [test_, limit],
            tm("\{sd_cl_seen(false)} == \{sd_cl_length()}"),
          )
          sd_decide(tm("valid_code_tree(\{sd_cl_written(false)})"), (ok, flag) => {
            select(if ok { "rle" } else { "bad" }, [full, flag])
          })
        })
      })
    },
    extra=[tm(sd_cl_shape())],
  )
}

///|
fn sd_cl_split() -> Unit raise {
  let j = "EL((n : Num),cl_order)"
  let x = sd_work_parts()[3]
  let y = "drop(\{j},\{x})"
  let k = "LENGTH(\{sd_cl_left})"
  let _ = lemma(
    "sd_cl_split",
    "∀ n : Num, ∀ buf576 : \{bs}, n < 19 && LENGTH(buf576) == 19 → " +
    "(∃ lo : \{bs}, ∃ slot0 : \{bs}, ∃ hi : \{bs}, \{k} == \{j} && LENGTH(slot0) == 1 && LENGTH(lo)+(1+LENGTH(hi)) == 19 && buf576 == \{sd_cl_merge(sd_cl_slot)})",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_witness(["take(\{j},\{x})", "take(1,\{y})", "drop(1,\{y})"]),
      sd_fact("sd_cl_write_index", ["(NIL : \{bs})", "0", "(n : Num)"], arw([])),
      rw([at("bulk_join", [y, "1"]), at("bulk_join", [x, j])]),
      sd_fact("length_take", [x, j], @int.asm_arith_tac),
      sd_fact(
        "length_take",
        [y, "1"],
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      arw([thm("length_drop")]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_cl_address_rule() -> Unit raise {
  let i = word("i")
  let n = "val(\{i})"
  let p = word("p")
  let k = "EL(\{n},cl_order)"
  let j = word("word(\{k})")
  let b = word("word(576)")
  let off = word(sd_cl_offset)
  let _ = lemma(
    "sd_cl_address",
    "∀ p : Word[32], ∀ i : Word[32], val(p)+40960 <= 4294967296 && val(i) < 19 → \{sd_cl_address} == val(p)+576+\{k}",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_cl_write_index", ["(NIL : \{bs})", "0", n], arw([])),
      @logic.have(
        "sd_permute(\{i}) == \{j}",
        seq([
          @tactics.mp_tac(at("sd_permute_correct", [n])),
          arw([@words.thm("WORD_VAL")]),
        ]),
      ),
      sd_fact("sd_val_word", [k], @int.asm_arith_tac),
      @logic.have(
        "val(\{off}) == \{k}+576",
        seq([
          @tactics.mp_tac(at("val_add_nowrap", [j, b])),
          arw([@words.word_reduce_conv(tm("val(\{b})"))]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.mp_tac(at("val_add_nowrap", [p, off])),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_cl_point_limit() -> Unit raise {
  let point = sd_instance("sd_point_read_header", [])
  let fields = @basics.conjuncts(@basics.dest_imp(@kernel.concl(point)).0).to_array()
  let view = "(view : \{bs})"
  let pre = @bool.list_mk_conj(
    @list.List(fields[:3].to_owned() + [tm("sd_at(\{view},12) == 6")]),
  )
  let given = sd_fields(@kernel.assume_rule(pre))
  let h = sd_apply(point, given, solve=g => sd_arithmetic([given[3]], g))
  let proof = sd_recover(h, body => {
    let bounds = sd_fields(
      @bool.mp(at("sd_header_limits", [view]), @bool.conjunct1(body)),
    )
    sd_arithmetic(
      [sd_apply(bounds[3], given), bounds[2]],
      tm("\{sd_cl_views()} < 19"),
    )
  })
  let result = @bool.gen_all(@bool.disch(pre, proof))
  sd_closed("sd_cl_point_limit", @kernel.concl(result), result)
}

///|
fn sd_cl_heap() -> Unit raise {
  let k = "LENGTH(\{sd_cl_left})"
  let b = "val(\{word("p")})+576"
  let x = "(slots : \{bs})"
  sd_all(
    "sd_cl_heap",
    "LENGTH(\{sd_cl_slot}) == 1 && \{x} == \{sd_cl_merge(sd_cl_slot)} → " +
    "pts(\{b},\{x}) == star(pts(\{b},\{sd_cl_left}),star(pts(\{b}+\{k},\{sd_cl_slot}),pts(\{b}+\{k}+1,\{sd_cl_right})))",
    seq([gen, @tactics.disch_tac, @logic.split_conjs(), arw([thm("pts_split")])]),
  )
}

///|
fn sd_cl_rejoin() -> Unit raise {
  let _ = lemma(
    "sd_cl_rejoin",
    "∀ lo : \{bs}, ∀ slot0 : \{bs}, ∀ hi : \{bs}, LENGTH(slot0) == 1 && LENGTH(lo)+(1+LENGTH(hi)) == 19 → " +
    "LENGTH(\{sd_cl_merge(sd_cl_slot)}) == 19",
    seq([strip, arw([@lists.thm("LENGTH_APPEND")])]),
  )
}

///|
fn sd_cover_header_widths() -> Unit raise {
  sd_header_cover_rule(6, (target, old, inputs, guard_) => {
    let frame = sd_work_frame([576, 640])
    let env = [(sd_cl_rows, sd_work_parts()[5])]
    let n = "val(\{word("c100")})"
    sd_recover(@bool.mp(at("sd_payload_unpack", [sd_xs]), inputs[0]), payload => {
      let info = sd_fields(payload)
      let pair = sd_header_view_read(old, inputs, info)
      let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
      let law = sd_instance("sd_cl_point_limit", [
        ("(view : \{bs})", sd_header_view()),
        ("(chunk : \{bs})", chunk),
      ])
      let limit = sd_apply(
        @simp.pure_rewrite_rule(ths([thm("sd_payload_cells")]))(law),
        pair + inputs + [guard_],
      )
      let address = sd_apply(
        at("sd_cl_address", [word("p"), word("c100")]),
        inputs + [limit],
      )
      sd_recover(@bool.mp(@bool.spec_all(thm("sd_work_unpack")), info[0]), parts_ => {
        let data = info + sd_fields(parts_)
        let prior = sd_work_access(
          sd_phase_cells(word("r10"), sd_parts32()),
          sd_work_parts(),
          data,
        )
        sd_recover(
          sd_apply(at("sd_cl_split", [n, sd_work_parts()[3]]), data + [limit]),
          split => {
            let sides = sd_fields(split)
            let cut = sd_apply(
              sd_instance("sd_cl_heap", [
                ("(slots : \{bs})", sd_work_parts()[3]),
              ]),
              sides,
            )
            let f = sd_header_open(
              6,
              frame,
              old,
              inputs,
              info,
              [guard_] + sides,
              env,
              [prior[3]],
            )
            sd_disjoin(f[2], 0, (j, h) => {
              sd_recover(h, helper => {
                let given = sd_fields(helper)
                let slot = "(slot1 : \{bs})"
                let fresh = sd_work_parts()
                fresh[3] = sd_cl_merge(slot)
                let packed = sd_apply(
                  at("sd_cl_rejoin", [sd_cl_left, slot, sd_cl_right]),
                  sides + [given[3]],
                )
                let checks = sides[:3].to_owned() + [data[8], given[2]]
                let before = [prior[1], cut, address, sides[0], given[1]]
                let built = "(made : \{bs})"
                let len = @kernel.assume_rule(tm("LENGTH(\{built}) == 230"))
                if j == 1 {
                  fresh[5] = built
                }
                let scratch = sd_scratch_bytes(fresh)
                let after = sd_work_access(
                  sd_header_return_cells(scratch),
                  fresh,
                  data + [packed, len],
                )
                if j == 0 {
                  let split2 = sd_apply(
                    sd_instance("sd_cl_heap", [
                      ("(slots : \{bs})", fresh[3]),
                      (sd_cl_slot, slot),
                    ]),
                    [given[3], @kernel.refl(tm(fresh[3]))],
                  )
                  return sd_header_close(
                    6,
                    16,
                    target,
                    inputs,
                    info,
                    guard_,
                    f[0],
                    f[1],
                    frame,
                    env,
                    scratch,
                    [after[0], after[3]] + checks,
                    before,
                    [after[1], split2, address, sides[0]],
                    given[0],
                    given[4],
                  )
                }
                let canon = @kernel.assume_rule(
                  tm(
                    "(\{sd_cl_good} → sd_canonical(\{built},0,\{sd_cl_tree},7))",
                  ),
                )
                let table = @equal.subs(ths([@equal.sym(after[4])]), canon)
                sd_header_close(
                  6,
                  16,
                  target,
                  inputs,
                  info,
                  guard_,
                  f[0],
                  f[1],
                  frame,
                  env,
                  scratch,
                  [after[0], after[3], table, given[4]],
                  before,
                  [after[1]],
                  given[0],
                  given[5],
                  built=[built],
                  checks~,
                )
              })
            })
          },
        )
      })
    })
  })
}
