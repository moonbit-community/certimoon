///|
let active_fields : Array[String] = ["(accepted : Bool)",active_written,idx,workspace_tape,fast_slots]+
  ["u2","u3","u4","u5"].map(as_word)

///|
fn Format::fast_inverse(f : Format) -> String {
  "((accepted : Bool) → \{f.inverse().replace_all(old="SND(\{f.record_})",new=active_written)})"
}

///|
fn fast_image(p : String,ws : Array[String],tape : String,slots : String,m : String) -> String {
  let args = image_args+[p]+ws.map(as_word)+[tape,slots]
  "region_image(enc_fast_regions(\{args.join(",")}),(outside : \{heap}),\{m})"
}

///|
fn Format::fast_guarantee(f : Format) -> @kernel.Thm raise {
  let w = fast_wire_out
  let actual = "APPEND(\{f.fast_payload()},\{f.tail})"
  let target = if f.raw {w} else if f.gzip {"fast_gzip(\{source},\{w})"} else {"fast_zlib(\{f.option()},\{source},\{w})"}
  let all = (if f.gzip {[]} else {["has"]})+["input","buf","tab"]
  let args = all.map(x=>"(\{typed(x)})")+active_fields
  let vs = args.map(x=>"∀ \{x[1:x.length()-1]}, ").join("")
  let split = if f.name=="zlib" {[@class.asm_cases_tac(tm("\{has} == word(0)"))]} else {[]}
  let wire = have("\{actual} == \{target}",seq(split+[
    arw(["fast_zlib","fast_gzip","enc_head","enc_zsize","store_zhead"].map(thm)+
      [@lists.thm("APPEND"),@lists.thm("APPEND_NIL"),@lists.thm("APPEND_ASSOC")]),calc(),rw([@lists.thm("APPEND")])]))
  let seed = if f.name=="zlib" {[
    have("fast_seed(\{f.option()}) == \{f.fast_seed()}",seq(split+[arw([thm("fast_seed")])]))]} else {[]}
  let g = lemma("enc_fast_"+f.name+"_guarantee",vs+"\{f.fast_outcome()} → \{f.fast_inverse()}",
    seq([gen(),@class.bool_cases_tac(tm("(accepted : Bool)")),rw([]),strip(),wire]+seed+
      [arw([]),@tactics.match_mp_tac(thm("deflate_fast_"+f.name+"_inverse")),arw([])]))
  specialize(g,args)
}

///|
fn active_terminal(k : Format,mem : String) -> String {
  let final_ = fast_image(active_written,active_words,workspace_tape,fast_slots,"EL(j,s_mems(s2))")
  let stack = "APPEND((vs0 : List[Value]),[\{i32(active_result)}])"
  "(\{active_exists}es2 == MAP(v_to_e,\{stack}) && s_funcs(s2) == (fs : List[Cl]) && "+
    "s_tabs(s2) == s_tabs(s) && f_inst(f2) == \{inst} && f_locs(f2) == f_locs((f : Wframe)) && "+
    "j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) && gvals(s2,f2) == gvals(s,f) && "+
    "mem_length(EL(j,s_mems(s2))) == mem_length(\{mem}) && \{final_} && (\{k.fast_outcome()}) && \{k.fast_inverse()})"
}

///|
fn active_done(k : Format,frame_rules : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let inv = k.fast_guarantee()
  seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths(frame_rules))),@logic.split_conjs(),
    @tactics.disj1_tac,exs(active_fields),
    @tactics.mp_tac(inv),@tactics.thenl(@tactics.ants_tac,@list.List([use_hypotheses(),
      seq([@tactics.disch_tac,asimp([thm("enc_fast_layout")])])]))])
}

///|
/// The case split is under the quantifiers over mode and all lengths.
/// Only an enabled Fast call needs the scratch image. The other calls
/// preserve that interval as part of their unchanged outer heap.
fn export_cases(f : Format,store : Closure,fast : Closure) -> @kernel.Thm raise {
  let root = f.entry
  let size = root+"_step_bound(\{source_len}"+(if f.name=="zlib" {",\{table_len}"} else {""})+")"
  let mem = "EL((j : Num),s_mems((s : Wstore)))"
  let rejected = if f.gzip {"(\{nw} < 196672 || \{short_tab})"} else {"\{nw} < 196672"}
  let active = "(\{mode} == word(1) && !(\{rejected}))"
  let crc = if f.gzip {" && (!(\{short_tab}) → crc_table_ok(take(8192,\{table_data})))"} else {""}
  let start = fast_image(nil,dirty,fast_tape0,fast_heads0,mem)
  let scratch = "(∃ tape0 : \{word_list}, ∃ heads0 : \{word_list}, \{fast_space(fast_tape0,fast_heads0)} && \{start})"
  let layout = "(\{common}\{crc}) && (if \{active} { \{scratch} } else { \{image(nil,dirty,mem)} })"
  let total = store.statement.replace_all(old=store.layout,new=layout)
    .replace_all(old=store.stop,new="(if \{active} { \{fast.stop} } else { \{store.stop} })")
    .replace_all(old="(budget : Num)",new=size)
  let guard_ = tm(active)
  let accept = @kernel.assume_rule(guard_)
  let reject = @kernel.assume_rule(tm("!\{active}"))
  let ready = "196672 <= \{nw}"+(if f.gzip {" && 8192 <= \{table_len} && !(\{short_tab})"} else {""})
  let lhs = tm(store.statement.replace_all(old="(budget : Num)",new=size))
  let rhs = tm(fast.statement.replace_all(old="(budget : Num)",new=size))
  let reduce = @tactics.prove(tm("∀ p : Bool, ∀ q : Bool, ((if true { p } else { q }) == p) && ((if false { p } else { q }) == q)"),rw([]))
  let yes = seq([@simp.pure_rewrite_tac(ths([@bool.eqt_intro(accept),reduce])),
    @simp.pure_rewrite_tac(ths([@bool.conjunct1(accept)])),
    @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
    have(ready,seq([@tactics.mp_tac(@bool.conjunct2(accept)),@int.arith_tac])),@logic.split_conjs(),
    @tactics.match_mp_tac(@bool.spec_all(@kernel.assume_rule(rhs))),arw([]),@tactics.first_assum(t=>@tactics.match_mp_tac(t)),arw([])])
  let no = seq([@simp.pure_rewrite_tac(ths([@bool.eqf_intro(reject),reduce])),
    @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
    have("\{mode} == word(1) → \{rejected}",seq([@tactics.mp_tac(reject),@meson.meson_tac(ths([]))])),
    @tactics.match_mp_tac(@bool.spec_all(@kernel.assume_rule(lhs))),arw([])])
  @tactics.prove(@bool.mk_imp(lhs,@bool.mk_imp(rhs,tm(total))),
    seq([@tactics.disch_tac,@tactics.disch_tac,gen(),@tactics.thenl(@class.asm_cases_tac(guard_),@list.List([yes,no])),@logic.show_goal("mode cases")]))
}

///|
fn combine_export(f : Format,store : Closure,fast : Closure) -> Unit raise {
  let root = f.entry
  let proof = @bool.mp(@bool.mp(export_cases(f,store,fast),thm(root+"_store_total")),thm(root+"_active_total"))
  @logic.record(root+"_total",proof,kind="theorem",doc="All modes and lengths. Every reduction is bounded. The returned prefix preserves the unused destination and outside heap, and every success decodes with arbitrary trailing bytes.")
}

///|
fn close_fast_root() -> Unit raise {
  let raw = thm("deflate_raw_active_total")
  let zlib = thm("zlib_deflate_active_total")
  let gzip = thm("gzip_deflate_active_total")
  @logic.record("deflate_fast_total",@bool.conj(raw,@bool.conj(zlib,gzip)),kind="theorem")
}
