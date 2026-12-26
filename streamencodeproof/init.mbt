///|
using @logic {
  thm,
  tm,
  seq,
  ths,
  lemma,
  def,
  have,
  arith,
  section,
  w32,
  heap,
  rty,
}

///|
let bs = "List[Word[8]]"

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @compressspec.load()
  @crc32proof.load()
  @deflateproof.load_block_library()
  theory.val = Some(
    @logic.extend_theory(
      "streamencodeproof",
      build,
      title="Incremental DEFLATE encoder",
    ),
  )
}

///|
fn build() -> Unit raise {
  section("Release closure")
  check_closure()
  native_table()
  section("Borrowed memory operations")
  memory_rules()
  clear_rule()
  big_endian_rule()
  forwarding()
  section("Buffer bounds and loop progress")
  bounds()
  price_witness()
  control_rules()
  reference_step()
  initial_rules()
  schedule_rules()
  checksum_rules()
  section("Whole-memory adequacy")
  adequacy()
  section("Shared encoder instruction lists and final block contracts")
  @deflateproof.link_blocks()
  reuse()
  block_witness()
  pending_rules()
  halfword_rule()
  blocks()
  trace_inverse()
  section("Linking the streaming module")
  link_stream()
  section("Driver progress and composition")
  queue_rules()
  driver_clock()
  execution_consequence()
  driver_facts()
  driver_composition()
  sync_queue_rules()
  sync_driver_composition()
  section("Whole initialization image")
  se_array_bounds()
  se_start_valid()
  se_repacking()
  se_assembled()
  se_cut_parts()
  se_prepare()
  collect_initial()
  section("Block prefixes")
  local_path_rules()
  prefix_rules()
  sync_prefix_rules()
  buffered_rules()
  fields_state()
  initial_state()
  observed_state()
  checked_entry()
  step_loop_rule()
  invocation_rule()
  se_forward_total()
  se_lift_step()
  step_from_entry()
  section("Entry checks and bounded loop")
  se_check_layout()
  se_admitted()
  se_prologue()
  se_resume()
  se_begin_cursor()
  se_enter_loop()
  section("Packet calls inside the loop")
  tick_local_rule()
  tick_packets()
  tick_packet_sync()
  section("Live memory and loop transitions")
  tv_scatter()
  tv_bundle()
  ti_stages()
  ti_cursor_return()
  ti_reply_rule()
  tf_report()
  te_sizes()
  for last in [false, true] {
    te_pure(last)
    te_lift(last)
    tx_emit(last)
  }
  te_pure_sync()
  te_lift_sync()
  tx_emit_sync()
  tx_stage(6, tx_finish)
  tx_stage(5, tx_sync_action)
  tx_stage(4, tx_action)
  tx_stage(2, tx_phase)
  section("Draining staged bytes to the caller")
  ts_orders()
  tx_stage(1, tx_flush)
  tx_stage(0, td_drain)
  section("Filling a block and updating the checksum")
  tc_formats()
  tx_stage(3, tu_fill)
  section("From the extracted loop to both exports")
  ta_extents()
  ta_close()
  close_initialization()
  close_streaming()
}

///|
pub fn names() -> Array[String] raise {
  load()
  theory.val.unwrap().names()
}

///|
pub fn listing() -> String raise {
  load()
  theory.val.unwrap().listing()
}

///|
pub fn listing_json() -> String raise {
  load()
  theory.val.unwrap().listing_json()
}

///|
pub fn dependencies() -> String raise {
  load()
  theory.val.unwrap().dependencies()
}

///|
fn rw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.rewrite_tac(ths(ts))
}

///|
fn arw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_rewrite_tac(ths(ts))
}

///|
fn at(name : String, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), thm(name))
}

///|
let gen : @tactics.Tactic = @tactics.repeat_tac(@tactics.gen_tac)

///|
let strip : @tactics.Tactic = @tactics.repeat_tac(@tactics.strip_tac)
