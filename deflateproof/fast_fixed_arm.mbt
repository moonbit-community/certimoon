// The fixed and fallback triples cover the same instructions, starting
// at the type-selection If and ending immediately before Return.

///|
fn fixed_arm() -> Unit raise {
  let arm = fast_arm()
  let i = arm.length()-28
  let parts = @basics.strip_comb(arm[i]).1.to_array()
  let f = checked_fragment("enc_fast_emit_output").subst([
    (as_word("v8"),wp),(as_word("v24"),as_word("word(1)")),
    ("(fp : \{rty})",region(stars(controls(dirty),frame))),
  ])
  let branch = f.as_state().wrap_block(@kernel.rand(parts[0])).if_one(parts)
  let lc = emit_regs()
  lc[7] = "wasm_bool(last)"
  lc[8] = "work"
  lc[9] = "word(LENGTH(ws)+1)"
  lc[10] = "word_add(dst,word(LENGTH(wire)))"
  lc[11] = "word(rembits)"
  lc[14] = "word(if last { 0 } else { carry })"
  lc[19] = "t19"
  lc[24] = "word(1)"
  lc[34] = zero
  let result = "word(if last { 0 } else { rembits })"
  let temps = [19]+emit_temps
  let mem = (words : Array[String])=>stars(controls(words)+[emit_table,output(emit_chunk)],frame)
  let after = state_lambda+"vs == \{values([result])} && ("+emit_hidden(temps)+"lc == \{values(lc)} && \{mem(dirty)}(h))"
  let join = seq([strip(),arw([]),exs(temps.map(j=>as_word("t\{j}"))),both(star_rules()),arw([])])
  let words = ["word_add(m0,v3)","word_add(m1,v16)",lc[14],result,lc[20],lc[24]]
  let post = state_lambda+"vs == \{values(["v16"])} && \{mem(words)}(h)"
  let vars = dirty.map(m=>"∀ \{m} : Word[32], ").join("")+"∀ work : Word[32], ∀ last : Bool, "+
    "∀ wire : \{bs}, ∀ carry : Num, ∀ rembits : Num, ∀ dst : Word[32], ∀ buf : \{bs}, "+
    "∀ tp : Word[32], ∀ ws : \{word_list}, ∀ pool : \{word_list}, ∀ rp : \{sassn}, "+fast_regs(lc)
  let write = fragment("fast_fixed_commit",vars,"rp",after,arm[i+1:arm.length()-1].to_owned(),post,"labs",
    [seq([take_star(),both(star_rules()),arw([])])])
  let full = branch.post(after,join).then_(write)
  @logic.record("enc_fast_fixed_arm",@bool.gen_all(full.safe),kind="theorem")
  @logic.record("enc_fast_fixed_arm_bound",@bool.gen_all(@bool.disch_all(full.term)),kind="theorem")
}
