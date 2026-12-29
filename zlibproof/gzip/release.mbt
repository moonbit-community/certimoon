// Independent statements for the release audit. This file does not
// inspect proof conclusions, specialize theorems or call the proof's
// statement builders. The manifest supplies module indices and types.

///|
fn release_natives() -> String raise {
  let roles = gzip_manifest.roles()
  let valtypes = (ts : Array[String]) => {
    hol_list(ts.map(t => if t == "v128" { "T_vec(T_v128)" } else { "T_num(T_\{t})" }))
  }
  gzip_manifest.functions.map(f => {
    let name = roles.keys().collect().filter(n => roles[n].index == f.index)[0]
    let sig = "Tf(\{valtypes(f.params)},\{valtypes(f.results)})"
    "EL(sfunc_ind(inst,\{f.index}),fs) == Func_native(inst,\{sig},\{valtypes(f.locals)},gzip_\{name}_code)"
  }).join(" && ")
}

///|
fn expected_total(many : Bool) -> @kernel.Term raise {
  let name = if many { "gzip_inflate" } else { "gzip_inflate_member" }
  let index = gzip_manifest.exported(name).index
  let args = "APPEND(vs0,[V_num(ConstInt32(src)),V_num(ConstInt32(dst)),V_num(ConstInt32(t)),V_num(ConstInt32(work))])"
  let start = "(s,f,APPEND(MAP(v_to_e,\{args}),[Basic(Call(\{index}))]))"
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let spec = if many { "spec_gzip_into" } else { "spec_gzip_member_into" }
  let status = "if gshort(nw,tab) { word(4294967292) } else { gret(\{spec}(input,LENGTH(buf))) }"
  let out = if many {
    "gzip_concat_return(src,dst,work,nw,input,buf,t,tab,outside,EL(j,s_mems(s2)))"
  } else {
    "gzip_member_return(src,dst,work,nw,input,buf,m0,m1,t,tab,outside,EL(j,s_mems(s2)))"
  }
  let post =
    $|es2 == MAP(v_to_e,APPEND(vs0,[V_num(ConstInt32(\{status}))])) &&
    #|s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst &&
    #|f_locs(f2) == f_locs(f) && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) &&
    #|gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(EL(j,s_mems(s))) &&
    $|\{out}
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      #|∀ src : Word[32], ∀ dst : Word[32], ∀ work : Word[32], ∀ nw : Word[32],
      $|∀ input : \{bs}, ∀ buf : \{bs}, ∀ m0 : Word[32], ∀ m1 : Word[32],
      $|∀ t : Word[32], ∀ tab : \{bs}, ∀ outside : \{heap}, ∀ vs0 : List[Value], \{release_natives()} &&
      #|s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) &&
      #|j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
      #| LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 &&
      #| LENGTH(tab) < 2147483648 && val(t)+LENGTH(tab) <= 4294967296 &&
      #| (!(LENGTH(tab) < 8192) → crc_table_ok(take(8192,tab))) &&
      #| (!(val(nw) < 4096) → val(work)+4096 <= 4294967296)) &&
      #|gzip_placed(src,dst,work,nw,input,buf,m0,m1,t,tab,outside,EL(j,s_mems(s))) →
      $|(∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) →
      $|  k <= \{name}_step_bound(LENGTH(input))) &&
      $|(∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{post})) &&
      $|(∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr],
      $|  \{reached} && irreducible((s2,f2,es2)) → (\{post}))
    ),
  )
}

///|
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  {
    "gzip_inflate_member_total": expected_total(false),
    "gzip_inflate_total": expected_total(true),
  }
}
