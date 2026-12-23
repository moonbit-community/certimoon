// Split the private tree area into exactly the regions borrowed by a
// call. The gaps are part of its frame. Reassembly accepts arbitrary
// replacement words in each writable region, at its original length.

///|
priv struct ScratchLayout {
  key : String
  offsets : Array[Int]
  arrays : Array[String]
}

///|
fn tree_layout(key : String,cuts : Array[Int]) -> ScratchLayout {
  let offsets = [0]+cuts+[8192]
  let mut rest = std_scratch0
  let arrays = []
  for i=0;i+2<offsets.length();i=i+1 {
    let n = offsets[i+1]-offsets[i]
    arrays.push("take(\{n},\{rest})")
    rest = "drop(\{n},\{rest})"
  }
  arrays.push(rest)
  {key,offsets,arrays}
}

///|
fn ScratchLayout::size(s : ScratchLayout,i : Int) -> Int {
  s.offsets[i+1]-s.offsets[i]
}

///|
fn ScratchLayout::join(s : ScratchLayout,replace : Map[Int,String],start? : Int = 0) -> String {
  let mut ws = s.arrays[s.arrays.length()-1]
  for i=s.arrays.length()-2;i>=start;i=i-1 {
    let part = if replace.get(i) is Some(t) {t} else {s.arrays[i]}
    ws = "APPEND(\{part},\{ws})"
  }
  ws
}

///|
fn ScratchLayout::parts(s : ScratchLayout,a : String,skip : Array[Int]) -> Array[String] {
  let out = []
  for i,ws in s.arrays {
    if skip.contains(i) { continue }
    let addr = if i==0 {a} else {"\{a}+\{4*s.offsets[i]}"}
    out.push("arr(\{addr},\{ws})")
  }
  out
}

///|
fn scratch_splits() -> Unit raise {
  let _ = lemma("enc_scratch_head","∀ n : Num, ∀ scratch0 : \{word_list}, "+
    "0 < n && n <= LENGTH(scratch0) → HD(take(n,scratch0)) == HD(scratch0)",
    seq([strip(),@tactics.mp_tac(at("enc_take_hd",["(n : Num)",std_scratch0,"(NIL : \{word_list})"])),
      arw([@lists.thm("APPEND_NIL")])]))
  let neg = @words.word_rule(tm("word_sub(\{wp},(k : Word[32])) == word_add(work,word_neg(k))"))
  for (n,v) in [(64,"4294967232"),(8192,"4294959104")] {
    let _ = lemma("enc_scratch_add_\{n}","∀ work : Word[32], word_sub(work,word(\{v})) == word_add(work,word(\{n}))",
      seq([rw([@bool.gen_all(neg)]),@tactics.conv_tac(@words.word_reduce_conv),rw([])]))
  }
}

///|
fn ScratchLayout::rule(s : ScratchLayout) -> Unit raise {
  let a = "(a : Num)"
  let n = s.arrays.length()
  let lengths = s.arrays.mapi((i,ws)=>"LENGTH(\{ws}) == \{s.size(i)}").join(" && ")
  let entry = s.join({})
  let parts = s.parts(a,[])
  let cut = stars(parts[:n-1].to_owned(),parts[n-1])
  let rules = [thm("arr_split"),@equal.gsym(@arith.thm("ADD_ASSOC"))]
  let mut rest = std_scratch0
  let bounds = []
  for i=0;i+1<n;i=i+1 {
    let k = s.size(i)
    bounds.push(have("\{k} <= LENGTH(\{rest})",seq([arw([thm("length_drop")]),@int.asm_arith_tac])))
    rest = "drop(\{k},\{rest})"
  }
  let _ = lemma("enc_scratch_"+s.key,"∀ a : Num, ∀ scratch0 : \{word_list}, LENGTH(scratch0) == 8192 → "+
    "\{lengths} && HD(\{s.arrays[0]}) == HD(scratch0) && \{entry} == scratch0 && arr(a,scratch0) == \{cut}",
    seq([strip()]+bounds+[
      have("0 < \{s.size(0)}",@int.arith_tac),
      have("\{entry} == \{std_scratch0}",rw([thm("enc_build_join")])),
      have("arr(\{a},\{entry}) == \{cut}",seq([asimp(rules+[thm("length_take")]),calc(),rw([])])),
      @tactics.pop_assum(t=>@tactics.mp_tac(t)),asimp([thm("length_take"),thm("length_drop"),thm("enc_scratch_head")]),calc(),rw([])]))
}

///|
fn proposal_layouts() -> Array[ScratchLayout] {
  [
    tree_layout("count",[16,356]),
    tree_layout("literal",[16,302,384,670,2048,3200]),
    tree_layout("distance",[304,334,672,702,2048,3200]),
    tree_layout("ll_trim",[384,670]),
    tree_layout("dist_trim",[672,702]),
    tree_layout("run",[]),
    tree_layout("alphabet",[336,355,704,723,2048,3200]),
    tree_layout("order",[]),
  ]
}
