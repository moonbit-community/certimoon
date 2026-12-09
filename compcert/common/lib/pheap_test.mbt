// Kernel evaluation and extraction of the LGPL positive splay heap.

///|
let pheap_raw_operations : Array[String] = [
  "pheap_r_partition", "pheap_r_insert", "pheap_r_findmin", "pheap_r_findmax",
  "pheap_r_deletemin", "pheap_r_deletemax", "pheap_r_in",
]

///|
test "PHeap finds the maximum after inserts and a duplicate" {
  @lib.load()
  let th = @lib.thm
  let cs = @compute.bool_compset(())
  @compute.add_thms(@list.List(
    (pheap_raw_operations + [
      "pheap_findmax", "pheap_empty_rep", "pheap_insert_rep", "positive_distinct",
      "positive_inj", "plt", "pos_to_num",
    ]).map(th) + [
      @pair.thm("FST"), @pair.thm("SND"), @theorems.thm("REFL_CLAUSE"),
      @equal.gsym(th("positive_distinct")),
    ],
  ), cs)
  @calc_num.num_compute_add_convs(cs)
  let reduce = @compute.cbv_conv(cs)
  let heap = "pheap_insert(XI(XH), pheap_insert(XH, pheap_insert(XI(XH), pheap_insert(XO(XH), pheap_empty))))"
  let result = reduce(@lib.tm("pheap_findmax(\{heap})"))
  assert_true(@kernel.hyp(result).is_empty())
  let actual = @kernel.rand(@kernel.concl(result))
  guard @basics.aconv(actual, @lib.tm("SOME(XI(XH))")) else {
    raise Failure("PHeap maximum evaluated to " + @lib.show(actual))
  }
}

///|
test "extract PHeap operations with the BST proof erased" {
  @lib.load()
  let ext = @extract.Extraction::new()
  ext.add_datatype("positive")
  ext.add_datatype("pheap_heap")
  ext.add_definition(@pair.thm("FST"))
  ext.add_definition(@pair.thm("SND"))
  // The subtype erases to its raw representation. The representation
  // theorems connect the public operations to these defining equations.
  for name in ["pos_to_num", "plt"] + pheap_raw_operations {
    ext.add_definition(@lib.thm(name))
  }
  let operations = ["insert", "findmin", "findmax", "deletemin", "deletemax", "in"]
  for name in operations {
    ext.rename("pheap_r_" + name, "pheap_" + name)
  }
  let source = ext.to_moonbit()
  assert_true(source.contains("pub(all) enum Pheap_heap"))
  for name in operations {
    assert_true(source.contains("pub fn pheap_" + name + "("))
  }
}
