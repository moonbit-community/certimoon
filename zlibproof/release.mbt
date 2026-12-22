// Independent statements for the release audit. This file does not
// inspect proof conclusions, specialize theorems or call the proof's
// statement builders. The manifest supplies module indices and types.

///|
fn release_natives() -> String raise {
  let roles = zlib_manifest.roles()
  let valtypes = (ts : Array[String]) => {
    hol_list(ts.map(t => if t == "v128" { "T_vec(T_v128)" } else { "T_num(T_\{t})" }))
  }
  zlib_manifest.functions.map(f => {
    let name = roles.keys().collect().filter(n => roles[n].index == f.index)[0]
    let sig = "Tf(\{valtypes(f.params)},\{valtypes(f.results)})"
    "EL(sfunc_ind(inst,\{f.index}),fs) == Func_native(inst,\{sig},\{valtypes(f.locals)},zlib_\{name}_code)"
  }).join(" && ")
}

///|
fn expected_total(unordered : Bool, dict~ : Bool = false) -> @kernel.Term raise {
  let roles = zlib_manifest.roles()
  let native = release_natives()
  let params = if dict { "∀ dp : Word[32], ∀ seed : \{bs}, ∀ has : Word[32], " } else { "" }
  let extra = if dict { " && (LENGTH(seed) < 2147483648 && val(dp)+LENGTH(seed) <= 4294967296)" } else { "" }
  let bind = if unordered {
    "∀ outside : \{heap}, "
  } else {
    "∀ before : \{bs}, ∀ between1 : \{bs}, ∀ between2 : \{bs}, ∀ after : \{bs}, "
  }
  let order = if unordered {
    ""
  } else {
    "LENGTH(before)+4 == val(src) && val(src)+LENGTH(input)+LENGTH(between1)+4 == val(dst) && val(dst)+LENGTH(buf)+LENGTH(between2)+4 == val(work) && "
  }
  let image = (dest : String, count : String, checksum : String, store : String) => {
    let contents = "input,\{dest},nw,\{count},\{checksum}"
    let mem = "EL(j,s_mems(\{store}))"
    if dict && store == "s" {
      "zdict_placed(src,dst,work,\{contents},dp,seed,outside,\{mem})"
    } else if dict {
      "zlib_dict_placed(src,dst,work,\{contents},dp,seed,zpending(input,val(nw),seed,has),outside,\{mem})"
    } else if unordered {
      "zlib_placed(src,dst,work,\{contents},outside,\{mem})"
    } else {
      "zlib_whole(\{contents},before,between1,between2,after,\{mem})"
    }
  }
  let index = roles[if dict { "inflate_dict" } else { "inflate" }].index
  let call = if dict {
    "APPEND(vs0,[V_num(ConstInt32(src)),V_num(ConstInt32(dst)),V_num(ConstInt32(dp)),V_num(ConstInt32(has)),V_num(ConstInt32(work))])"
  } else {
    "APPEND(vs0,[V_num(ConstInt32(src)),V_num(ConstInt32(dst)),V_num(ConstInt32(work))])"
  }
  let start = "(s,f,APPEND(MAP(v_to_e,\{call}),[Basic(Call(\{index}))]))"
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let scan = if dict { "zdict_member(input,LENGTH(buf),val(nw),seed,has)" } else { "zmember(input,LENGTH(buf),val(nw))" }
  let status = if dict { "zdict_status(input,LENGTH(buf),val(nw),seed,has)" } else { "zreturn(input,\{scan})" }
  let spec = if dict {
    "spec_zlib_dict_into((if !(has == word(0)) { SOME(seed) } else { NONE }),input,LENGTH(buf))"
  } else {
    "spec_decode_into(input,LENGTH(buf))"
  }
  let budget = if dict {
    "zlib_dict_step_bound(LENGTH(input),LENGTH(buf),LENGTH(seed))"
  } else {
    "zlib_step_bound(LENGTH(input),LENGTH(buf))"
  }
  let out = "zout(\{scan})"
  let count = "zcount(\{scan},m0)"
  let final_image = image("zdata(buf,\{out})", count, "zexpected(input,\{scan},m1)", "s2")
  let post =
    $|es2 == MAP(v_to_e,APPEND(vs0,[V_num(ConstInt32(\{status}))])) &&
    #|s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst &&
    #|f_locs(f2) == f_locs(f) && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) &&
    #|gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(EL(j,s_mems(s))) &&
    $|\{final_image} && (if val(nw) < 4096 { \{status} == word(4294967292) } else {
    $|  zreported(\{spec},\{status},\{out},\{count}) })
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      #|∀ src : Word[32], ∀ dst : Word[32], ∀ work : Word[32], ∀ nw : Word[32],
      $|∀ input : \{bs}, ∀ buf : \{bs}, ∀ m0 : Word[32], ∀ m1 : Word[32],
      $|\{params}\{bind}∀ vs0 : List[Value], \{native} &&
      #|s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) &&
      #|j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      #|((LENGTH(input) < 2147483648 && LENGTH(buf) < 2147483648 &&
      #| val(src)+LENGTH(input) <= 4294967296 && val(dst)+LENGTH(buf) <= 4294967296 &&
      $| (!(val(nw) < 4096) → val(work)+4096 <= 4294967296))\{extra}) &&
      $|\{order}\{image("buf","m0","m1","s")} →
      $|(∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) →
      $|  k <= \{budget}) &&
      $|(∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{post})) &&
      $|(∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr],
      $|  \{reached} && irreducible((s2,f2,es2)) → (\{post}))
    ),
  )
}

///|
fn expected_adler() -> @kernel.Term raise {
  let native = release_natives()
  let index = zlib_manifest.exported("adler32_update").index
  let stack = "APPEND(vs0,[V_num(ConstInt32(adler)),V_num(ConstInt32(src)),V_num(ConstInt32(off)),V_num(ConstInt32(n))])"
  let start = "(s,f,APPEND(MAP(v_to_e,\{stack}),[Basic(Call(\{index}))]))"
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let slice = "take(val(n),drop(val(off),input))"
  let result = "word(adler32_seed_update(val(adler),\{slice}))"
  let post =
    $|es2 == MAP(v_to_e,APPEND(vs0,[V_num(ConstInt32(\{result}))])) &&
    #|f_inst(f2) == inst && f_locs(f2) == f_locs(f) && s2 == s
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      #|∀ adler : Word[32], ∀ src : Word[32], ∀ off : Word[32], ∀ n : Word[32],
      $|∀ input : \{bs}, ∀ outside : \{heap}, ∀ vs0 : List[Value], \{native} &&
      #|s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) &&
      #|j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
      #| val(off)+val(n) <= LENGTH(input)) &&
      #|star(pts(val(src),input),zoutside(outside),heap_of(EL(j,s_mems(s)))) →
      $|bounded(adler32_update_step_bound(val(n)),\{start}) &&
      $|(∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) →
      #|  k <= adler32_update_step_bound(val(n))) &&
      $|(∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{post})) &&
      $|(∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr],
      $|  \{reached} && irreducible((s2,f2,es2)) → (\{post}))
    ),
  )
}

///|
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  {
    "adler32_update_total": expected_adler(),
    "zlib_inflate_dict_total": expected_total(true,dict=true),
    "zlib_inflate_total": expected_total(false),
    "zlib_inflate_total_any_layout": expected_total(true),
  }
}
