///|
fn build_shared() -> Unit raise {
  section("Committed prefixes and refinement to the bit-level decoder")
  bit_rules()
  define_member()
  prove_member_refinement()
  section("Committed output, unsigned arithmetic and ABI")
  output_rules()
  machine_rules()
  define_abi()
  workspace_rules()
  workspace_access()
  cursor_workspace()
  sign_rule()
  rank_safety()
  block_rules()
  branch_rules()
  select_rule()
  section("Bit buffer, canonical ranges and fixed fields")
  cursor_rules()
  bitbuf_rules()
  rewind_rules()
  fixed_tables()
  field_rules()
  canonical_rules()
  fixed_prefix_rules()
  section("Canonical tables and dynamic Huffman headers")
  tree_math()
  tree_prefix()
  table_predicates()
  scatter_rules()
  table_frames()
  command_rules()
  table_reads()
  validation_rules()
  dynamic_rules()
  header_math()
  cl_rules()
  cl_select()
  lookup_rules()
  root_math()
  root_rules()
  expansion_rules()
  run_math()
  split_rules()
  section("Stored, fixed and dynamic blocks, LZ77 and private cursor")
  copy_rules()
  bulk_rules()
  dict_rules()
  ignore(prove_frame())
  ignore(prove_layout())
  ignore(prove_placement())
}

///|
let base_theory : Ref[@logic.Extension?] = Ref::{ val: None }

///|
/// The algebra and framing-independent Wasm rules are shared. Each root
/// separately replays the loop against its own specialized release leaf.
pub fn shared() -> @logic.Extension raise {
  if base_theory.val is Some(t) { return t }
  @compressspec.load()
  let t = @logic.extend_theory("inflateproof/common", build_shared, title="DEFLATE proof rules")
  base_theory.val = Some(t)
  t
}
