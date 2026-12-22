// Parse the expected release statements independently of the proof builders.
// Only function indices, types and the relationship between the exports
// and their callees come from the generated manifest.

///|
fn expected_total(init : Bool) -> @kernel.Term raise {
  let roles = crc32_manifest.roles()
  let valtypes = (ts : Array[String]) => {
    hol_list(ts.map(t => "T_num(T_\{t})"))
  }
  let native = crc32_manifest.functions.map(f => {
    let name = roles.keys().collect().filter(n => roles[n].index == f.index)[0]
    let sig = "Tf(\{valtypes(f.params)},\{valtypes(f.results)})"
    "EL(sfunc_ind(inst,\{f.index}),fs) == Func_native(inst,\{sig},\{valtypes(f.locals)},crc32_\{name}_code)"
  }).join(" && ")
  let bind = if init {
    "∀ t : Word[32], ∀ buf : \{bs}, "
  } else {
    "∀ c : Word[32], ∀ src : Word[32], ∀ off : Word[32], ∀ n : Word[32], ∀ t : Word[32], ∀ input : \{bs}, ∀ buf : \{bs}, "
  }
  let limits = if init {
    "LENGTH(buf) < 2147483648 && val(t)+LENGTH(buf) <= 4294967296"
  } else {
    (
      #|LENGTH(input) < 2147483648 && val(off)+val(n) <= LENGTH(input) &&
      #|val(src)+LENGTH(input) <= 4294967296 && val(t)+8192 <= 4294967296 &&
      #|8192 <= LENGTH(buf) && crc_table_ok(take(8192,buf))
    )
  }
  let data = if init {
    "(if LENGTH(buf) < 8192 { buf } else { APPEND(words_bytes(crc_slices),drop(8192,buf)) })"
  } else {
    "buf"
  }
  let other = if init {
    "(val(word_sub(t,word(4))),serialise_i32(word(LENGTH(buf))))"
  } else {
    "(val(src),input)"
  }
  let before = "region_image([(val(t),buf),\{other}],outside,EL(j,s_mems(s)))"
  let after = "region_image([(val(t),\{data}),\{other}],outside,EL(j,s_mems(s2)))"
  let same = "SND(EL(j,s_mems(s2))) == SND(EL(j,s_mems(s)))"
  let preserved = if init {
    "(if LENGTH(buf) < 8192 { \{same} } else { crc_table_ok(take(8192,\{data})) })"
  } else {
    same
  }
  let result = if init {
    "(if LENGTH(buf) < 8192 { word(4294967292) } else { word(0) })"
  } else {
    "crc32_public(c,take(val(n),drop(val(off),input)))"
  }
  let args = if init { ["t"] } else { ["c","src","off","n","t"] }
  let call = "APPEND(vs0,\{hol_list(args.map(x => "V_num(ConstInt32(\{x}))"))})"
  let index = roles[if init { "init" } else { "update" }].index
  let start = "(s,f,APPEND(MAP(v_to_e,\{call}),[Basic(Call(\{index}))]))"
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let bound = if init { "crc32_init_step_bound" } else { "crc32_update_step_bound(val(n))" }
  let store = if init { "s_globs(s2) == s_globs(s)" } else { "s_globs(s2) == s_globs(s) && s2 == s" }
  let post =
    $|es2 == MAP(v_to_e,APPEND(vs0,[V_num(ConstInt32(\{result}))])) &&
    #|s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst &&
    #|f_locs(f2) == f_locs(f) && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) &&
    #|gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(EL(j,s_mems(s))) &&
    $|\{after} && \{preserved} && \{store}
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      $|\{bind}∀ outside : \{heap}, ∀ vs0 : List[Value], \{native} &&
      #|s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) &&
      #|j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      $|(\{limits}) && \{before} → bounded(\{bound},\{start}) &&
      $|(∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) → k <= \{bound}) &&
      $|(∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{post})) &&
      $|(∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr],
      $|  \{reached} && irreducible((s2,f2,es2)) → (\{post}))
    ),
  )
}

///|
/// The original four-slice proof remains an independently audited root.
fn expected_code_spec() -> @kernel.Term raise {
  let mem = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(arr(val(t),crc_tables),star(pts(val(p),bs),fp(gs,ms)),h)"
  tm(
    (
      #|∀ vs0 : List[Value], ∀ p : Word[32], ∀ n : Word[32], ∀ t : Word[32],
      $|∀ c : Word[32], ∀ bs : \{bs}, ∀ fp : \{rty},
      #|LENGTH(bs) == val(n) && val(p)+LENGTH(bs) <= 4294967296 && val(t)+4096 <= 4294967296 →
      #|sl_triple(st(vs0,[V_num(ConstInt32(p)),V_num(ConstInt32(n)),
      $|  V_num(ConstInt32(t)),V_num(ConstInt32(c))],\{mem}),crc32_code,
      #|  st(APPEND(vs0,[V_num(ConstInt32(word_not(crc_upd(word_not(c),bs))))]),
      #|    [V_num(ConstInt32(word_add(p,n))),V_num(ConstInt32(word(0))),
      $|     V_num(ConstInt32(t)),V_num(ConstInt32(crc_upd(word_not(c),bs)))],\{mem}))
    ),
  )
}

///|
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  {
    "crc32_code_spec": expected_code_spec(),
    "crc32_init_total": expected_total(true),
    "crc32_update_total": expected_total(false),
  }
}
