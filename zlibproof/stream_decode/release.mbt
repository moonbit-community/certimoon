// Independent statements for the verifier. Never derive these terms from
// the conclusion under audit.

///|
fn expected_init() -> @kernel.Term raise {
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      $|∀ outside : \{heap}, ∀ vs0 : List[Value], ∀ rest : \{regions},
      $|∀ p : Word[32], ∀ format : Word[32], ∀ len : Word[32], ∀ header : \{bs},
      #|sd_natives(inst,fs) && s_funcs(s) == fs && f_inst(f) == inst &&
      #|smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      #|(!(val(len) < 40960) → LENGTH(header) == 256 && val(p)+256 <= 4294967296) &&
      #|region_image(CONS((val(p),header),CONS((val(word_sub(p,word(4))),serialise_i32(len)),rest)),outside,EL(j,s_mems(s))) →
      #|sd_execution(17,fs,inst,s,f,j,outside,vs0,[V_num(ConstInt32(p)),V_num(ConstInt32(format))],
      $| (rc : Word[32]) => (rs : \{regions}) => rc == FST(sd_init(len,format,header)) &&
      #| rs == CONS((val(p),SND(sd_init(len,format,header))),CONS((val(word_sub(p,word(4))),serialise_i32(len)),rest)),
      #| 4+(2+(4+8589934622)))
    ),
  )
}

///|
fn expected_short() -> @kernel.Term raise {
  tm(
    (
      #|∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num,
      $|∀ outside : \{heap}, ∀ vs0 : List[Value], ∀ rest : \{regions},
      #|∀ p : Word[32], ∀ src : Word[32], ∀ i : Word[32], ∀ n : Word[32],
      #|∀ dst : Word[32], ∀ off : Word[32], ∀ cap : Word[32], ∀ dict : Word[32],
      #|∀ has : Word[32], ∀ table : Word[32], ∀ eof : Word[32], ∀ len : Word[32],
      #|sd_natives(inst,fs) && s_funcs(s) == fs && f_inst(f) == inst &&
      #|smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f) &&
      #|word_ilt(len,word(40960)) &&
      #|region_image(CONS((val(word_sub(p,word(4))),serialise_i32(len)),rest),outside,EL(j,s_mems(s))) →
      #|sd_execution(16,fs,inst,s,f,j,outside,vs0,
      #| [V_num(ConstInt32(p)),V_num(ConstInt32(src)),V_num(ConstInt32(i)),V_num(ConstInt32(n)),
      #|  V_num(ConstInt32(dst)),V_num(ConstInt32(off)),V_num(ConstInt32(cap)),V_num(ConstInt32(dict)),
      #|  V_num(ConstInt32(has)),V_num(ConstInt32(table)),V_num(ConstInt32(eof))],
      $| (rc : Word[32]) => (rs : \{regions}) => rc == word(4294967288) &&
      #| rs == CONS((val(word_sub(p,word(4))),serialise_i32(len)),rest),4+(11+(4+12)))
    ),
  )
}

///|
fn expected_step() -> @kernel.Term raise {
  tm(
    "sd_controls && (∃ rep : (\{bs},StreamDecState) -> Bool, sd_active(rep))",
  )
}

///|
fn expected_schedule() -> @kernel.Term raise {
  tm(
    (
      $|∀ seed : \{bs}, ∀ cs : List[\{bs}], ∀ tail : \{bs}, 40704 <= LENGTH(tail) →
      #|sd_drive(SUC(LENGTH(cs)+2064*LENGTH(stream_flat(cs))),seed,NIL,NIL,cs,APPEND(sd_initial,tail))
    ),
  )
}

///|
fn expected_zlib_schedule() -> @kernel.Term raise {
  tm(
    (
      $|∀ dopt : Option[\{bs}], ∀ cs : List[\{bs}], ∀ tail : \{bs}, 40704 <= LENGTH(tail) →
      #|sd_zlib_drive(LENGTH(cs)+2064*LENGTH(stream_flat(cs))+16,dopt,NIL,NIL,cs,APPEND(sd_initial_zlib,tail))
    ),
  )
}

///|
fn expected_gzip_schedule() -> @kernel.Term raise {
  tm(
    (
      $|∀ cs : List[\{bs}], ∀ tail : \{bs}, 40704 <= LENGTH(tail) →
      #|sd_gzip_drive(LENGTH(cs)+2064*LENGTH(stream_flat(cs))+16,NIL,NIL,cs,APPEND(sd_initial_gzip,tail))
    ),
  )
}

///|
pub fn component_roots() -> Map[String, @kernel.Term] raise {
  let active = tm("∃ rep : (\{bs},StreamDecState) -> Bool, sd_active(rep)")
  {
    "inflate_init_total": expected_init(),
    "sd_step_short_total": expected_short(),
    "sd_driver_from_step": @bool.mk_imp(active, expected_schedule()),
    "sd_chunk_from_step": @bool.mk_imp(
      expected_step(),
      @bool.mk_conj(expected_init(), expected_schedule()),
    ),
  }
}

///|
/// Only the unconditional conclusions qualify for a release audit.
pub fn release_roots() -> Map[String, @kernel.Term] raise {
  {
    "inflate_init_total": expected_init(),
    "inflate_step_total": expected_step(),
    "stream_decode_chunk_invariance": @bool.mk_conj(
      expected_init(),
      expected_schedule(),
    ),
    "zlib_stream_decode_total": @bool.mk_conj(
      expected_init(),
      expected_zlib_schedule(),
    ),
    "gzip_stream_decode_total": @bool.mk_conj(
      expected_init(),
      expected_gzip_schedule(),
    ),
  }
}
