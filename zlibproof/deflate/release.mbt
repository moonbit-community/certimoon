// Independent statements for the release audit. This file does not
// inspect proof conclusions, specialize theorems or call the proof's
// statement builders. The manifest supplies module indices and types.
// Two additional roots specialize all three exports to Fast and Standard.

///|
fn release_natives() -> String raise {
  let roles = deflate_manifest.roles()
  let valtypes = (ts : Array[String]) => {
    hol_list(ts.map(t => if t == "v128" { "T_vec(T_v128)" } else { "T_num(T_\{t})" }))
  }
  deflate_manifest.functions.map(f => {
    let name = roles.keys().collect().filter(n => roles[n].index == f.index)[0]
    let sig = "Tf(\{valtypes(f.params)},\{valtypes(f.results)})"
    "EL(sfunc_ind(inst,\{f.index}),fs) == Func_native(inst,\{sig},\{valtypes(f.locals)},enc_\{name}_code)"
  }).join(" && ")
}

///|
fn expected_total(name : String,fast~ : Bool = false,standard~ : Bool = false) -> @kernel.Term raise {
  let specialized = fast || standard
  let gzip = name=="gzip_deflate"
  let index = deflate_manifest.exported(name).index
  let dict = "(if has == word(0) { NONE } else { SOME(tab) })"
  let (h,t,overhead,encoded,decode) = match name {
    "deflate_raw" => ("enc_head(0,0)","NIL","0","spec_deflate_raw_store(input)",
      "spec_flate_dict_into(if has == word(0) { NIL } else { tab },")
    "zlib_deflate" => ("enc_head(enc_zsize(has),adler32(tab))","store_be32(adler32(input))",
      "(if has == word(0) { 6 } else { 10 })","spec_zlib_deflate_store(\{dict},input)","spec_zlib_dict_into(\{dict},")
    "gzip_deflate" => ("enc_head(10,0)","store_gtail(input)","18","spec_gzip_deflate_store(input)","spec_gzip_member_into(")
    _ => raise Failure("unknown encoder")
  }
  let params = if gzip { ["src","dst","mode","t","work"] } else { ["src","dst","mode","t","has","work"] }
  let bind = params.filter(p=>!specialized || p!="mode").map(p=>"∀ \{p} : Word[32], ").join("")
  let arguments = params.map(p=>if specialized && p=="mode" {if standard {"word(2)"} else {"word(1)"}} else {p})
  let args = "APPEND(vs0,["+arguments.map(p=>"V_num(ConstInt32(\{p}))").join(",")+"])"
  let start = "(s,f,APPEND(MAP(v_to_e,\{args}),[Basic(Call(\{index}))]))"
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let pre = if gzip {" && (!(LENGTH(tab) < 8192) → crc_table_ok(take(8192,tab)))"} else {""}
  let rejected = if gzip { "(nw < 196672 || LENGTH(tab) < 8192)" } else { "nw < 196672" }
  let short = if gzip { "(nw < 64 || LENGTH(tab) < 8192)" } else { "(nw < 64)" }
  let on = "(!\{short} && mode == word(0))"
  let status = "enc_status(\{short},mode,\{h},input,\{t},LENGTH(buf))"
  let count = "deflate_bound(LENGTH(input),\{overhead})"
  let pair = "store_commit(\{h},input,\{t},LENGTH(buf))"
  let data = "SND(\{pair})"
  let step = name+"_step_bound(LENGTH(input)"+(if name=="zlib_deflate" {",LENGTH(tab)"} else {""})+")"
  let view = (fields : String,s : String) => {
    "region_image(enc_regions(src,dst,t,work,nw,input,buf,tab,\{fields}),outside,EL(j,s_mems(\{s})))"
  }
  let dirty = "NIL,m0,m1,m2,m3,m4,m5"
  let final_ = "\{data},word(FST(\{pair})),word(LENGTH(\{data})),word(0),word(0),word(0),word(0)"
  let stored =
    $|es2 == MAP(v_to_e,APPEND(vs0,[V_num(ConstInt32(\{status}))])) &&
    #|s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst &&
    #|f_locs(f2) == f_locs(f) && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) &&
    #|gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(EL(j,s_mems(s))) &&
    $|(if \{on} { \{view(final_,"s2")} } else { \{view(dirty,"s2")} }) &&
    $|(LENGTH(\{encoded}) == \{count} &&
    $| (\{on} && \{count} <= LENGTH(buf) → \{status} == word(\{count}) && \{pair} == (LENGTH(input),\{encoded})) &&
    $| (\{on} && !(\{status} == word(4294967294)) → \{pair} == (LENGTH(input),\{encoded}) &&
    $|   (∀ z : \{bs}, ∀ limit : Num, LENGTH(input) <= limit →
    $|     \{decode}APPEND(\{data},z),limit) == Ok(input,LENGTH(\{data})))))
  let enabled = "(mode == word(1) && !(\{rejected}))"
  let seed = if gzip {"NIL"} else {"(if has == word(0) { NIL } else { tab })"}
  let fast_view = (fields : String,s : String) => {
    "region_image(enc_fast_regions(src,dst,t,work,nw,input,buf,tab,\{fields}),outside,EL(j,s_mems(\{s})))"
  }
  let private_ = "LENGTH(tape0) == 32768 && LENGTH(heads0) == 16384"
  let initial = fast_view(dirty+",tape0,heads0","s")
  let tree_view = (fields : String,s : String) => {
    "region_image(enc_std_regions(src,dst,t,work,nw,input,buf,tab,\{fields}),outside,EL(j,s_mems(\{s})))"
  }
  let tree_initial = tree_view(dirty+",tape0,heads0,links0,scratch0","s")
  let supported = if gzip {"(nw < 360512 || LENGTH(tab) < 8192)"} else {"nw < 360512"}
  let std_enabled = "(mode == word(2) && !(\{supported}))"
  let std_private = private_+" && LENGTH(links0) == 32768 && LENGTH(scratch0) == 8192"
  let buffers = if specialized {
    "∀ tape0 : List[Word[32]], ∀ heads0 : List[Word[32]], "+(if standard {"∀ links0 : List[Word[32]], ∀ scratch0 : List[Word[32]], "} else {""})
  } else {""}
  let table = if gzip {" && 8192 <= LENGTH(tab) && crc_table_ok(take(8192,tab))"} else {""}
  let select = if fast {
    " && 196672 <= nw\{table} && \{private_}) && \{initial}"
  } else if standard {
    " && 360512 <= nw\{table} && \{std_private}) && \{tree_initial}"
  } else {
    "\{pre}) && (if \{enabled} { (∃ tape0 : List[Word[32]], ∃ heads0 : List[Word[32]], \{private_} && \{initial}) } "+
      "else if \{std_enabled} { (∃ tape0 : List[Word[32]], ∃ heads0 : List[Word[32]], ∃ links0 : List[Word[32]], ∃ scratch0 : List[Word[32]], \{std_private} && \{tree_initial}) } "+
      "else { \{view(dirty,"s")} })"
  }
  let result = "(if accepted { word(LENGTH(written)) } else { word(4294967294) })"
  let fields = "written,word(idx),word(LENGTH(written)),u2,u3,u4,u5,tape,slots"
  let compressed = (trees : Bool) => {
    let memory = if trees {tree_view(fields+",links,scratch","s2")} else {fast_view(fields,"s2")}
    let more = if trees {"∃ links : List[Word[32]], ∃ scratch : List[Word[32]], "} else {""}
    let extent = if trees {"LENGTH(links) == 32768 && LENGTH(scratch) == 8192 && "} else {""}
    let wire = if trees {"standard_wire"} else {"fast_wire"}
    (
    $|(∃ accepted : Bool, ∃ written : \{bs}, ∃ idx : Num, ∃ tape : List[Word[32]], ∃ slots : List[Word[32]],
    $| ∃ u2 : Word[32], ∃ u3 : Word[32], ∃ u4 : Word[32], ∃ u5 : Word[32], \{more}
    $| es2 == MAP(v_to_e,APPEND(vs0,[V_num(ConstInt32(\{result}))])) &&
    #| s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst &&
    #| f_locs(f2) == f_locs(f) && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) &&
    #| gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(EL(j,s_mems(s))) &&
    $| \{memory} &&
    $| (\{extent}LENGTH(written) <= LENGTH(buf) && LENGTH(tape) == 32768 && LENGTH(slots) == 16384 &&
    #| (if accepted { idx == LENGTH(input) && u2 == word(0) && u3 == word(0) &&
    $|   LENGTH(written) <= \{count} && (∃ out : \{bs},
    $|     written == APPEND(APPEND(\{h},out),\{t}) && \{wire}(\{seed},input,out))
    $| } else { !(\{count} <= LENGTH(buf)) })) &&
    $| (accepted → (∀ z : \{bs}, ∀ limit : Num, LENGTH(input) <= limit →
    $|   \{decode}APPEND(written,z),limit) == Ok(input,LENGTH(written)))))
    )
  }
  let post = if specialized {compressed(standard)} else {
    "(if \{enabled} { \{compressed(false)} } else if \{std_enabled} { \{compressed(true)} } else { \{stored} })"
  }
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      $|\{bind}∀ input : \{bs}, ∀ buf : \{bs}, ∀ tab : \{bs}, ∀ nw : Num,
      #|∀ m0 : Word[32], ∀ m1 : Word[32], ∀ m2 : Word[32], ∀ m3 : Word[32], ∀ m4 : Word[32], ∀ m5 : Word[32],
      $|\{buffers}∀ outside : \{heap}, ∀ vs0 : List[Value], \{release_natives()} &&
      #|s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) &&
      #|j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
      #| LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 &&
      #| LENGTH(tab) < 2147483648 && val(t)+LENGTH(tab) <= 4294967296 &&
      $| nw < 2147483648 && val(work)+nw <= 4294967296\{select} →
      $|(∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) → k <= \{step}) &&
      $|(∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{post})) &&
      $|(∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], \{reached} && irreducible((s2,f2,es2)) → (\{post}))
    ),
  )
}

///|
pub fn release_roots() -> Map[String,@kernel.Term] raise {
  let roots = Map([])
  for name in ["deflate_raw","zlib_deflate","gzip_deflate"] {
    roots[name+"_total"] = expected_total(name)
  }
  let active = ["deflate_raw","zlib_deflate","gzip_deflate"].map(name=>expected_total(name,fast=true))
  roots["deflate_fast_total"] = @bool.list_mk_conj(@list.List(active))
  let std = ["deflate_raw","zlib_deflate","gzip_deflate"].map(name=>expected_total(name,standard=true))
  roots["deflate_standard_total"] = @bool.list_mk_conj(@list.List(std))
  add_source_release_roots(roots)
  roots
}
