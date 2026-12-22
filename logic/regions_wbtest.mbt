///|
/// A dirty byte at address zero is the unchanging frame. The three
/// cells after it are in all possible physical orders.
test "region_whole reconstructs all placements and shared empty regions" {
  load()
  let dirty = "[(word(221) : Word[8])]"
  let rw = (ts : Array[@kernel.Thm]) => @simp.rewrite_tac(ths(ts))
  let reverse = @equal.gsym(thm("region_whole"))
  let frame = "pts_heap(0,\{dirty})"
  let exact = @equal.gsym(thm("pts"))
  let ac = ["star_assoc", "star_comm", "star_left_comm"].map(thm)
  for order in [[1,2,3], [1,3,2], [2,1,3], [2,3,1], [3,1,2], [3,2,1]] {
    let bytes = ["word(221)", "word(0)", "word(0)", "word(0)"]
    let cells = order.mapi((k, a) => {
      bytes[a] = "word(\{k+11})"
      "(\{a},[word(\{k+11})])"
    })
    let rs = "[" + cells.join(",") + ",(1,NIL),(1,NIL)]"
    let image = bytes[:3].to_owned().rev_fold(init="[\{bytes[3]}]",
      (tail, b) => "APPEND([\{b}],\{tail})")
    let m = "((lim : Limit_t),(\{image} : List[Word[8]]))"
    let check = @tactics.prove(
      tm("region_image(\{rs},\{frame},\{m})"),
      seq([
        rw([reverse, thm("region_cons"), @pair.thm("FST"), @pair.thm("SND"),
          thm("pts_nil"), thm("star_emp_l"), exact]),
        // Split the whole memory into the very same singleton cells.
        @tactics.mp_tac(@tactics.prove(
          tm("pts(0,SND(\{m}),heap_of(\{m}))"),
          rw([thm("pts"), thm("heap_of_pts_heap")]),
        )),
        rw([@pair.thm("SND"), thm("pts_split"), @lists.thm("LENGTH")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw(ac),
      ]),
    )
    assert_true(@kernel.hyp(check).is_empty())
  }
  @testkit.check_axioms()
}

///|
/// The zero-byte work footprint leaves the entire short buffer framed,
/// however dirty it was on entry. The only owned bytes are its length.
test "a short workspace payload stays in the exact frame" {
  load()
  let header = "serialise_i32((word(LENGTH(buf)) : Word[32]))"
  let m = "((lim : Limit_t),APPEND(\{header},buf))"
  let ok = @tactics.prove(
    tm("∀ buf : List[Word[8]], LENGTH(buf) < 4096 → region_image([(4,NIL),(0,\{header})],pts_heap(4,buf),\{m})"),
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@equal.gsym(thm("region_whole")), thm("region_empty"),
        thm("region_cons"), @pair.thm("FST"), @pair.thm("SND"), @equal.gsym(thm("pts"))])),
      @tactics.mp_tac(@bool.ispec(tm(m), @tactics.prove(
        tm("∀ m : \{mem_ty}, pts(0,SND(m),heap_of(m))"),
        @simp.rewrite_tac(ths([thm("pts"), thm("heap_of_pts_heap")])),
      ))),
      @simp.rewrite_tac(ths([@pair.thm("SND"), thm("pts_split"),
        thm("serialise_i32_length"), @arith.thm("ADD_CLAUSES")])),
    ]),
  )
  assert_true(@kernel.hyp(ok).is_empty())
}
