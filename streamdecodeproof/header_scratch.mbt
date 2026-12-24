// Split the scratch area at all five table boundaries. Byte 255 is
// the padding byte borrowed alongside the already expanded widths.

///|
fn sd_work_offsets() -> Array[Int32] {
  [120, 255, 256, 576, 595, 640, 870, 4096, 4864, 5120, 5376, 8192]
}

///|
fn sd_work_parts() -> Array[String] {
  Array::makei(11, i => "(buf\{sd_work_offsets()[i]} : \{bs})")
}

///|
fn sd_scratch_bytes(parts_ : Array[String]) -> String {
  "sd_workspace(\{parts_.join(",")})"
}

///|
fn sd_work_lens() -> String {
  let offsets = sd_work_offsets()
  sd_work_parts()
  .mapi((i, x) => "LENGTH(\{x}) == \{offsets[i+1]-offsets[i]}")
  .join(" && ")
}

///|
fn sd_work_unpack() -> Unit raise {
  let parts_ = sd_work_parts()
  let offsets = sd_work_offsets()
  let x = sd_parts32()[30]
  def("sd_workspace", "\{sd_scratch_bytes(parts_)} == \{sd_pack_bytes(parts_)}")
  let goal = @bool.mk_forall(
    tm(x),
    @bool.mk_imp(
      tm("LENGTH(\{x}) == 8072"),
      @bool.list_mk_exists(
        @list.List(parts_.map(tm)),
        tm("\{sd_work_lens()} && \{x} == \{sd_scratch_bytes(parts_)}"),
      ),
    ),
  )
  let vars = parts_.mapi((i, _) => {
    if i == 10 {
      "drop(5256,\{x})"
    } else {
      "take(\{offsets[i+1]-offsets[i]},drop(\{offsets[i]-120},\{x}))"
    }
  })
  let lens = Array::makei(10, i => {
    sd_fact(
      "bulk_slice_length",
      [
        x,
        (offsets[i] - 120).to_string(),
        (offsets[i + 1] - offsets[i]).to_string(),
      ],
      @int.asm_arith_tac,
    )
  })
  let joins = Array::makei(10, i => {
    let rule = at("bulk_join", [
      "drop(\{offsets[i]-120},\{x})",
      (offsets[i + 1] - offsets[i]).to_string(),
    ])
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @simp.pure_rewrite_rule(ths([thm("sd_drop_twice")]))(rule),
    )
  })
  let _ = @logic.lemma_term(
    "sd_work_unpack",
    goal,
    seq([
      gen,
      @tactics.disch_tac,
      sd_witness(vars),
      seq(lens),
      arw([thm("sd_workspace"), thm("length_drop")] + joins),
      rw([@wasm.thm("drop")]),
      @int.arith_tac,
    ]),
  )
}

///|
fn sd_work_ranges() -> Unit raise {
  let parts_ = sd_work_parts()
  let offsets = sd_work_offsets()
  let work = sd_scratch_bytes(parts_)
  let base = "val(\{word("p")})"
  let cells = parts_.mapi((i, b) => "pts(\{base}+\{offsets[i]},\{b})")
  let heap_ = cells[:10]
    .to_owned()
    .rev_fold(init=cells[10], (t, h) => "star(\{h},\{t})")
  let pre = tm(sd_work_lens())
  let lens = sd_fields(@kernel.assume_rule(pre))
  let split = sd_under(
    tm("LENGTH(\{work}) == 8072 && pts(\{base}+120,\{work}) == \{heap_}"),
    [],
    seq([
      rw(
        [
          thm("sd_workspace"),
          thm("pts_split"),
          @equal.gsym(@arith.thm("ADD_ASSOC")),
          @lists.thm("LENGTH_APPEND"),
        ] +
        lens,
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let slices = [2, 3, 5, 7, 9].map(i => {
    let a = sd_pack_bytes(parts_[:i].to_owned())
    let b = sd_pack_bytes(parts_[i:].to_owned())
    let tail = sd_pack_bytes(parts_[i + 1:].to_owned())
    let goal = tm(
      "take(\{offsets[i+1]-offsets[i]},drop(\{offsets[i]-120},\{work})) == \{parts_[i]}",
    )
    sd_under(
      goal,
      [],
      seq([
        @tactics.mp_tac(at("store_slice", [a, b])),
        @tactics.mp_tac(at("store_slice", [parts_[i], tail])),
        rw(
          [
            thm("sd_workspace"),
            @equal.gsym(@lists.thm("APPEND_ASSOC")),
            @lists.thm("LENGTH_APPEND"),
          ] +
          lens,
        ),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        strip,
        arw([]),
      ]),
    )
  })
  let result = @bool.gen_all(
    @bool.disch(pre, sd_pack(sd_fields(split) + slices)),
  )
  sd_closed("sd_work_ranges", @kernel.concl(result), result)
}

///|
fn sd_work_view() -> Unit raise {
  let offsets = sd_work_offsets()
  let x = "(data : \{bs})"
  let work = "(work : \{bs})"
  let pre = tm("40960 <= LENGTH(\{x}) && take(8072,drop(120,\{x})) == \{work}")
  let f = sd_fields(@kernel.assume_rule(pre))
  let slices = [2, 3, 5, 7, 9].map(i => {
    let args = [
      x,
      "120",
      "8072",
      (offsets[i] - 120).to_string(),
      (offsets[i + 1] - offsets[i]).to_string(),
    ]
    let rule = sd_apply(at("sd_subslice", args), f, solve=g => {
      sd_arithmetic([f[0]], g)
    })
    @equal.sym(
      @equal.conv_rule(
        @calc_num.num_reduce_conv,
        @equal.subs(ths([f[1]]), rule),
      ),
    )
  })
  let result = @bool.gen_all(@bool.disch(pre, sd_pack(slices)))
  sd_closed("sd_work_view", @kernel.concl(result), result)
}

///|
fn sd_work_access(
  cells : Array[String],
  segments : Array[String],
  facts : Array[@kernel.Thm],
) -> Array[@kernel.Thm] raise {
  let scratch = cells[30]
  let view = sd_bytes32(cells)
  let rule = sd_instance(
    "sd_work_ranges",
    sd_work_parts().mapi((i, v) => (v, segments[i])),
  )
  let ranges = sd_fields(sd_apply(rule, facts))
  let unpack = if scratch == sd_scratch_bytes(segments) {
    []
  } else {
    [
      sd_fill(tm("\{scratch} == \{sd_scratch_bytes(segments)}"), facts, g => {
        raise Failure(@logic.show(g))
      }),
    ]
  }
  let shape = sd_fields(
    sd_apply(
      sd_instance(
        "sd_payload_ranges",
        sd_parts32().mapi((i, w) => (w, cells[i])),
      ),
      facts + [ranges[0]],
    ),
  )
  let law = sd_apply(at("sd_work_view", [view, scratch]), shape, solve=g => {
    sd_arithmetic([shape[0]], g)
  })
  let cut = sd_fields(law).map(t => {
    @kernel.trans(
      t,
      @simp.pure_rewrite_conv(ths(unpack + ranges[2:].to_owned()))(
        @equal.rhs(@kernel.concl(t)),
      ),
    )
  })
  [ranges[0], @equal.subs(ths(unpack.map(@equal.sym)), ranges[1])] + cut
}

///|
fn sd_work_frame(omit : Array[Int32], extra~ : Array[String] = []) -> String {
  let keep = []
  for i, x in sd_work_parts() {
    let j = sd_work_offsets()[i]
    if !omit.contains(j) {
      keep.push("pts(val(\{word("p")})+\{j},\{x})")
    }
  }
  sd_header_frame(keep + extra)
}

///|
fn sd_header_return_cells(scratch : String) -> Array[String] {
  let phase = "(if \{word("rc")} == word(0) { \{word("r10")} } else { rc })"
  sd_phase_cells(phase, sd_header_new_cells(scratch))
}
