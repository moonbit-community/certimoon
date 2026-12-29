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
fn Format::compressed_guarantee(f : Format,standard : Bool) -> @kernel.Thm raise {
  let w = fast_wire_out
  let actual = "APPEND(\{f.fast_payload()},\{f.tail})"
  let target = if f.raw {w} else if f.gzip {"fast_gzip(\{source},\{w})"} else {"fast_zlib(\{f.option()},\{source},\{w})"}
  let all = (if f.gzip {[]} else {["has"]})+["input","buf","tab"]
  let fields = if standard {std_fields} else {active_fields}
  let args = all.map(x=>"(\{typed(x)})")+fields
  let vs = args.map(x=>"∀ \{x[1:x.length()-1]}, ").join("")
  let split = if f.name=="zlib" {[@class.asm_cases_tac(tm("\{has} == word(0)"))]} else {[]}
  let wire = have("\{actual} == \{target}",seq(split+[
    arw(["fast_zlib","fast_gzip","enc_head","enc_zsize","store_zhead"].map(thm)+
      [@lists.thm("APPEND"),@lists.thm("APPEND_NIL"),@lists.thm("APPEND_ASSOC")]),calc(),rw([@lists.thm("APPEND")])]))
  let seed = if f.name=="zlib" {[
    have("fast_seed(\{f.option()}) == \{f.fast_seed()}",seq(split+[arw([thm("fast_seed")])]))]} else {[]}
  let mode_name = if standard {"standard"} else {"fast"}
  let result = if standard {f.std_outcome()} else {f.fast_outcome()}
  let g = lemma("enc_"+mode_name+"_"+f.name+"_guarantee",vs+"\{result} → \{f.fast_inverse()}",
    seq([gen(),@class.bool_cases_tac(tm("(accepted : Bool)")),rw([]),strip(),wire]+seed+
      [arw([]),@tactics.match_mp_tac(thm("deflate_"+mode_name+"_"+f.name+"_inverse")),arw([])]))
  specialize(g,args)
}

///|
fn active_terminal(k : Format,mem : String,standard : Bool) -> String {
  let quant = if standard {std_exists} else {active_exists}
  let result = if standard {k.std_outcome()} else {k.fast_outcome()}
  let final_ = if standard {std_image(active_written,active_words,workspace_tape,fast_slots,std_links,std_scratch,"EL(j,s_mems(s2))")} else {fast_image(active_written,active_words,workspace_tape,fast_slots,"EL(j,s_mems(s2))")}
  let stack = "APPEND((vs0 : List[Value]),[\{i32(active_result)}])"
  "(\{quant}es2 == MAP(v_to_e,\{stack}) && s_funcs(s2) == (fs : List[Cl]) && "+
    "s_tabs(s2) == s_tabs(s) && f_inst(f2) == \{inst} && f_locs(f2) == f_locs((f : Wframe)) && "+
    "j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) && gvals(s2,f2) == gvals(s,f) && "+
    "mem_length(EL(j,s_mems(s2))) == mem_length(\{mem}) && \{final_} && (\{result}) && \{k.fast_inverse()})"
}

///|
fn active_done(k : Format,frame_rules : Array[@kernel.Thm],standard : Bool) -> @tactics.Tactic raise {
  let inv = k.compressed_guarantee(standard)
  seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths(frame_rules))),@logic.split_conjs(),
    @tactics.disj1_tac,exs(if standard {std_fields} else {active_fields}),
    @tactics.mp_tac(inv),@tactics.thenl(@tactics.ants_tac,@list.List([use_hypotheses(),
      seq([@tactics.disch_tac,asimp([thm(if standard {"enc_std_layout"} else {"enc_fast_layout"})])])]))])
}

///|
/// Each active mode borrows a different scratch layout. The residual
/// branch covers Store, bad modes and both short-workspace exits.
fn export_cases(f : Format,store : Closure,fast : Closure,std : Closure) -> @kernel.Thm raise {
  let root = f.entry
  let size = root+"_step_bound(\{source_len}"+(if f.name=="zlib" {",\{table_len}"} else {""})+")"
  let mem = "EL((j : Num),s_mems((s : Wstore)))"
  let rejected = (n : Int)=>if f.gzip {"(\{nw} < \{n} || \{short_tab})"} else {"\{nw} < \{n}"}
  let guard_ = (i : Int,n : Int)=>"(\{mode} == word(\{i}) && !(\{rejected(n)}))"
  let active = guard_(1,196672)
  let dynamic = guard_(2,360512)
  let crc = if f.gzip {" && (!(\{short_tab}) → crc_table_ok(take(8192,\{table_data})))"} else {""}
  let start = fast_image(nil,dirty,fast_tape0,fast_heads0,mem)
  let tree_start = std_image(nil,dirty,fast_tape0,fast_heads0,std_links0,std_scratch0,mem)
  let space = fast_space(fast_tape0,fast_heads0)
  let bind = "∃ tape0 : \{word_list}, ∃ heads0 : \{word_list}, "
  let scratch = "(\{bind}\{space} && \{start})"
  let trees = "(\{bind}∃ links0 : \{word_list}, ∃ scratch0 : \{word_list}, \{space} && LENGTH(\{std_links0}) == 32768 && LENGTH(\{std_scratch0}) == 8192 && \{tree_start})"
  let layout = "(\{common}\{crc}) && (if \{active} { \{scratch} } else if \{dynamic} { \{trees} } else { \{image(nil,dirty,mem)} })"
  let total = store.statement.replace_all(old=store.layout,new=layout)
    .replace_all(old=store.stop,new="(if \{active} { \{fast.stop} } else if \{dynamic} { \{std.stop} } else { \{store.stop} })")
    .replace_all(old="(budget : Num)",new=size)
  let stmt = (c : Closure)=>tm(c.statement.replace_all(old="(budget : Num)",new=size))
  let lhs = stmt(store)
  let rhs = stmt(fast)
  let third = stmt(std)
  let reduce = @tactics.prove(tm("∀ p : Bool, ∀ q : Bool, ((if true { p } else { q }) == p) && ((if false { p } else { q }) == q)"),rw([]))
  let accept = (cond : String,n : Int,target : @kernel.Term) => {
    let fact = @kernel.assume_rule(tm(cond))
    let ready = "\{n} <= \{nw}"+(if f.gzip {" && 8192 <= \{table_len} && !(\{short_tab})"} else {""})
    seq([@simp.pure_rewrite_tac(ths([@bool.eqt_intro(fact),reduce])),
      @simp.pure_rewrite_tac(ths([@bool.conjunct1(fact)])),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      have(ready,seq([@tactics.mp_tac(@bool.conjunct2(fact)),@int.arith_tac])),@logic.split_conjs(),
      @tactics.match_mp_tac(@bool.spec_all(@kernel.assume_rule(target))),arw([]),
      @tactics.first_assum(t=>@tactics.match_mp_tac(t)),arw([])])
  }
  let reject = (cond : String)=>@kernel.assume_rule(tm("!\{cond}"))
  let skip = (cond : String)=>@simp.pure_rewrite_tac(ths([@bool.eqf_intro(reject(cond)),reduce]))
  let no = seq([skip(dynamic),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
    have("\{mode} == word(1) → \{rejected(196672)}",seq([@tactics.mp_tac(reject(active)),@meson.meson_tac(ths([]))])),
    have("\{mode} == word(2) → \{rejected(360512)}",seq([@tactics.mp_tac(reject(dynamic)),@meson.meson_tac(ths([]))])),
    @tactics.match_mp_tac(@bool.spec_all(@kernel.assume_rule(lhs))),arw([])])
  let rest = seq([skip(active),@tactics.thenl(@class.asm_cases_tac(tm(dynamic)),@list.List([accept(dynamic,360512,third),no]))])
  @tactics.prove(@bool.mk_imp(lhs,@bool.mk_imp(rhs,@bool.mk_imp(third,tm(total)))),
    seq([@tactics.disch_tac,@tactics.disch_tac,@tactics.disch_tac,gen(),
      @tactics.thenl(@class.asm_cases_tac(tm(active)),@list.List([accept(active,196672,rhs),rest])),@logic.show_goal("mode cases")]))
}

///|
fn combine_export(f : Format,store : Closure,fast : Closure,std : Closure) -> Unit raise {
  let root = f.entry
  let proof = @bool.mp(@bool.mp(export_cases(f,store,fast,std),thm(root+"_store_total")),thm(root+"_active_total"))
  @logic.record(root+"_standard_lift",proof,kind="theorem",
    doc="The active Standard theorem suffices to close the unconditional export contract, including all invalid and short-workspace calls.")
}

///|
fn close_fast_root() -> Unit raise {
  let raw = thm("deflate_raw_active_total")
  let zlib = thm("zlib_deflate_active_total")
  let gzip = thm("gzip_deflate_active_total")
  @logic.record("deflate_fast_total",@bool.conj(raw,@bool.conj(zlib,gzip)),kind="theorem")
}
