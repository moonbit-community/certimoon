///|
test "interface metadata round-trips entries and curry specs" {
  let entries : Array[@render.MetaEntry] = [
    {
      kind: "section",
      name: "Basics",
      thm_name: "",
      text: "",
      defines: [],
      loc: "",
      doc: "",
    },
    {
      kind: "definition",
      name: "st",
      thm_name: "st",
      text: "",
      defines: ["st"],
      loc: "logic/state.mbt:10:1-20:2@certimoon/logic",
      doc: "Exact state \"with\" quotes\nand a newline.",
    },
    {
      kind: "datatype",
      name: "t_num",
      thm_name: "",
      text: "T_i32 | T_i64",
      defines: ["T_i32", "T_i64"],
      loc: "wasm/ast.mbt:84:1-84:40@certimoon/wasm",
      doc: "",
    },
  ]
  let curries : Array[@render.CurrySpec] = [
    { thm_name: "st", groups: [3, 5] },
  ]
  let encoded = @render.encode_meta(entries, curries~)
  let (decoded_entries, decoded_curries) = @render.decode_meta(encoded)
  assert_eq(decoded_entries, entries)
  assert_eq(decoded_curries, curries)
  let (empty_entries, empty_curries) = @render.decode_meta("")
  assert_eq(empty_entries, [])
  assert_eq(empty_curries, [])
}
