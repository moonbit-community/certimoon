///|
/// Build an rbits-wide LSB-first Huffman root lookup table at state + root_off
/// from the canonical table at state + tab_off. Every nonzero u16 entry
/// encodes `(sym << 4) | depth` with `1 <= depth <= rbits`.
#hol.wat
#borrow(state)
extern "wasm" fn fast_root(
  state : FixedArray[Byte],
  root_off : Int32,
  tab_off : Int32,
  rbits : Int32,
) -> Unit =
  #|(func (param $s i32) (param $roff i32) (param $toff i32) (param $rbits i32)
  #|  (local $root i32) (local $tab i32) (local $rsize i32) (local $maxd i32)
  #|  (local $d i32) (local $idx i32) (local $cnt i32) (local $first i32)
  #|  (local $off i32) (local $step i32) (local $k i32) (local $sym i32)
  #|  (local $ent i32) (local $code i32) (local $rev i32) (local $b i32)
  #|  (local.set $root (i32.add (local.get $s) (local.get $roff)))
  #|  (local.set $tab (i32.add (local.get $s) (local.get $toff)))
  #|  (local.set $rsize (i32.shl (i32.const 1) (local.get $rbits)))
  #|  (memory.fill (local.get $root) (i32.const 0) (i32.shl (local.get $rsize) (i32.const 1)))
  #|  (local.set $maxd (i32.load (local.get $tab)))
  #|  (if (i32.gt_u (local.get $maxd) (local.get $rbits))
  #|    (then (local.set $maxd (local.get $rbits))))
  #|  (local.set $d (i32.const 1))
  #|  (block $done
  #|    (loop $depth
  #|      (br_if $done (i32.gt_u (local.get $d) (local.get $maxd)))
  #|      (local.set $idx (i32.add (local.get $tab) (i32.shl (local.get $d) (i32.const 2))))
  #|      (local.set $cnt (i32.load (local.get $idx)))
  #|      (local.set $first (i32.load offset=64 (local.get $idx)))
  #|      (local.set $off (i32.load offset=128 (local.get $idx)))
  #|      (local.set $step (i32.shl (i32.const 1) (local.get $d)))
  #|      (local.set $k (i32.const 0))
  #|      (block $kdone
  #|        (loop $kloop
  #|          (br_if $kdone (i32.ge_u (local.get $k) (local.get $cnt)))
  #|          (local.set $sym (i32.load16_u offset=192
  #|            (i32.add (local.get $tab) (i32.shl (i32.add (local.get $off) (local.get $k)) (i32.const 1)))))
  #|          (local.set $ent (i32.or (i32.shl (local.get $sym) (i32.const 4)) (local.get $d)))
  #|          (local.set $code (i32.add (local.get $first) (local.get $k)))
  #|          (local.set $rev (i32.const 0))
  #|          (local.set $b (local.get $d))
  #|          (loop $revloop
  #|            (local.set $rev (i32.or (i32.shl (local.get $rev) (i32.const 1)) (i32.and (local.get $code) (i32.const 1))))
  #|            (local.set $code (i32.shr_u (local.get $code) (i32.const 1)))
  #|            (br_if $revloop (local.tee $b (i32.sub (local.get $b) (i32.const 1)))))
  #|          (loop $fill
  #|            (i32.store16 (i32.add (local.get $root) (i32.shl (local.get $rev) (i32.const 1))) (local.get $ent))
  #|            (br_if $fill (i32.lt_u (local.tee $rev (i32.add (local.get $rev) (local.get $step))) (local.get $rsize))))
  #|          (local.set $k (i32.add (local.get $k) (i32.const 1)))
  #|          (br $kloop)))
  #|      (local.set $d (i32.add (local.get $d) (i32.const 1)))
  #|      (br $depth))))

///|
/// Pure-i32 table-driven fast token loop for phase == TOKENS, sub == 0.
/// Builds a 9-bit LL root table at state + 2048 (1024 B) and a 6-bit DIST
/// root table at state + 3072 (128 B) — both inside unused scratch 1408..4095.
/// Returns 1 if at least one token was emitted (strictly advancing the decoder),
/// or 0 if no tokens were emitted (leaving all header cells, ring, and dst
/// untouched so the caller falls through to `token`).
#hol.wat
#borrow(state, src, dst)
extern "wasm" fn fast_loop(
  state : FixedArray[Byte],
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  dst : FixedArray[Byte],
  dst_off : Int32,
  dst_cap : Int32,
) -> Int32 =
  #|(func (param $s i32) (param $src i32) (param $soff i32) (param $slen i32)
  #|      (param $dst i32) (param $doff i32) (param $dcap i32) (result i32)
  #|  (local $used i32) (local $out i32) (local $out0 i32)
  #|  (local $pos i32) (local $hist i32) (local $win i32)
  #|  (local $bitbuf i32) (local $nbits i32)
  #|  (local $sbase i32) (local $dbase i32) (local $ring i32)
  #|  (local $llroot i32) (local $droot i32)
  #|  (local $ent i32) (local $sym i32) (local $w i32)
  #|  (local $mlen i32) (local $dist i32) (local $lk i32) (local $dk i32)
  #|  (local $dsym i32) (local $d i32) (local $peek i32)
  #|  (local $nextw i32) (local $remb i32) (local $tot i32)
  #|  (local $rpos i32) (local $cur i32) (local $avail i32) (local $rem i32) (local $chunk i32)
  #|  (local.set $used (i32.load (local.get $s)))
  #|  (local.set $out (i32.load offset=4 (local.get $s)))
  #|  (local.set $out0 (local.get $out))
  #|  (local.set $pos (i32.load offset=60 (local.get $s)))
  #|  (local.set $hist (i32.load offset=56 (local.get $s)))
  #|  (local.set $win (i32.load offset=44 (local.get $s)))
  #|  (local.set $bitbuf (i32.load offset=48 (local.get $s)))
  #|  (local.set $nbits (i32.load offset=52 (local.get $s)))
  #|  (local.set $sbase (i32.add (local.get $src) (local.get $soff)))
  #|  (local.set $dbase (i32.add (local.get $dst) (local.get $doff)))
  #|  (local.set $ring (i32.add (local.get $s) (i32.const 8192)))
  #|  (local.set $llroot (i32.add (local.get $s) (i32.const 2048)))
  #|  (local.set $droot (i32.add (local.get $s) (i32.const 3072)))
  #|  (block $exit
  #|    (loop $tok
  #|      (br_if $exit (i32.lt_u (i32.sub (local.get $slen) (local.get $used)) (i32.const 8)))
  #|      (br_if $exit (i32.lt_u (i32.sub (local.get $dcap) (local.get $out)) (i32.const 258)))
  #|      ;; Refill 2 bytes whenever nbits < 16 -> 16 <= nbits <= 31
  #|      (if (i32.lt_u (local.get $nbits) (i32.const 16)) (then
  #|        (local.set $bitbuf
  #|          (i32.or (local.get $bitbuf)
  #|            (i32.shl (i32.load16_u align=1 (i32.add (local.get $sbase) (local.get $used))) (local.get $nbits))))
  #|        (local.set $used (i32.add (local.get $used) (i32.const 2)))
  #|        (local.set $nbits (i32.add (local.get $nbits) (i32.const 16)))))
  #|      ;; LL 9-bit root lookup
  #|      (local.set $ent (i32.load16_u
  #|        (i32.add (local.get $llroot) (i32.shl (i32.and (local.get $bitbuf) (i32.const 511)) (i32.const 1)))))
  #|      (br_if $exit (i32.eqz (local.get $ent)))
  #|      (local.set $w (i32.and (local.get $ent) (i32.const 15)))
  #|      (local.set $sym (i32.shr_u (local.get $ent) (i32.const 4)))
  #|      ;; Literal (< 256)
  #|      (if (i32.lt_u (local.get $sym) (i32.const 256)) (then
  #|        (local.set $bitbuf (i32.shr_u (local.get $bitbuf) (local.get $w)))
  #|        (local.set $nbits (i32.sub (local.get $nbits) (local.get $w)))
  #|        (i32.store8 (i32.add (local.get $dbase) (local.get $out)) (local.get $sym))
  #|        (i32.store8 (i32.add (local.get $ring) (local.get $pos)) (local.get $sym))
  #|        (local.set $out (i32.add (local.get $out) (i32.const 1)))
  #|        (local.set $pos (i32.and (i32.add (local.get $pos) (i32.const 1)) (i32.const 32767)))
  #|        (local.set $hist (i32.add (local.get $hist) (i32.const 1)))
  #|        (if (i32.gt_u (local.get $hist) (i32.const 32768)) (then (local.set $hist (i32.const 32768))))
  #|        (br $tok)))
  #|      ;; EOB (256) or invalid (> 285): exit without consuming
  #|      (br_if $exit (i32.eq (local.get $sym) (i32.const 256)))
  #|      (br_if $exit (i32.gt_u (local.get $sym) (i32.const 285)))
  #|      ;; Match length (257..285)
  #|      (local.set $peek (i32.shr_u (local.get $bitbuf) (local.get $w)))
  #|      (local.set $sym (i32.sub (local.get $sym) (i32.const 257)))
  #|      (local.set $lk
  #|        (select (i32.const 0)
  #|          (i32.sub (i32.shr_u (local.get $sym) (i32.const 2)) (i32.const 1))
  #|          (i32.or (i32.lt_u (local.get $sym) (i32.const 8)) (i32.eq (local.get $sym) (i32.const 28)))))
  #|      (local.set $mlen
  #|        (select (i32.const 258)
  #|          (select (i32.add (local.get $sym) (i32.const 3))
  #|            (i32.add (i32.const 3)
  #|              (i32.shl (i32.add (i32.const 4) (i32.and (local.get $sym) (i32.const 3))) (local.get $lk)))
  #|            (i32.lt_u (local.get $sym) (i32.const 8)))
  #|          (i32.eq (local.get $sym) (i32.const 28))))
  #|      (local.set $mlen (i32.add (local.get $mlen)
  #|        (i32.and (local.get $peek)
  #|          (i32.sub (i32.shl (i32.const 1) (local.get $lk)) (i32.const 1)))))
  #|      (local.set $w (i32.add (local.get $w) (local.get $lk)))
  #|      ;; Peek 32 bits starting after LL+lk: combine remaining bits of bitbuf with next 4 bytes
  #|      (local.set $remb (i32.sub (local.get $nbits) (local.get $w)))
  #|      (local.set $nextw (i32.load align=1 (i32.add (local.get $sbase) (local.get $used))))
  #|      (local.set $peek
  #|        (i32.or (i32.shr_u (local.get $bitbuf) (local.get $w))
  #|                (i32.shl (local.get $nextw) (local.get $remb))))
  #|      ;; DIST 6-bit root lookup
  #|      (local.set $ent (i32.load16_u
  #|        (i32.add (local.get $droot) (i32.shl (i32.and (local.get $peek) (i32.const 63)) (i32.const 1)))))
  #|      (br_if $exit (i32.eqz (local.get $ent)))
  #|      (local.set $dsym (i32.shr_u (local.get $ent) (i32.const 4)))
  #|      (br_if $exit (i32.ge_u (local.get $dsym) (i32.const 30)))
  #|      (local.set $d (i32.and (local.get $ent) (i32.const 15)))
  #|      (local.set $peek (i32.shr_u (local.get $peek) (local.get $d)))
  #|      (local.set $dk
  #|        (select (i32.const 0)
  #|          (i32.sub (i32.shr_u (local.get $dsym) (i32.const 1)) (i32.const 1))
  #|          (i32.lt_u (local.get $dsym) (i32.const 4))))
  #|      (local.set $dist
  #|        (select (i32.add (local.get $dsym) (i32.const 1))
  #|          (i32.add (i32.const 1)
  #|            (i32.shl (i32.add (i32.const 2) (i32.and (local.get $dsym) (i32.const 1))) (local.get $dk)))
  #|          (i32.lt_u (local.get $dsym) (i32.const 4))))
  #|      (local.set $dist (i32.add (local.get $dist)
  #|        (i32.and (local.get $peek)
  #|          (i32.sub (i32.shl (i32.const 1) (local.get $dk)) (i32.const 1)))))
  #|      ;; Check distance bounds before committing
  #|      (br_if $exit (i32.gt_u (local.get $dist) (local.get $hist)))
  #|      (br_if $exit (i32.gt_u (local.get $dist) (local.get $win)))
  #|      ;; Commit bit consumption (tot in [2, 33], nbits in [16, 31])
  #|      (local.set $tot (i32.add (local.get $w) (i32.add (local.get $d) (local.get $dk))))
  #|      (if (i32.le_u (local.get $tot) (local.get $nbits))
  #|        (then
  #|          (local.set $bitbuf (i32.shr_u (local.get $bitbuf) (local.get $tot)))
  #|          (local.set $nbits (i32.sub (local.get $nbits) (local.get $tot))))
  #|        (else
  #|          (local.set $tot (i32.sub (local.get $tot) (local.get $nbits)))
  #|          (local.set $bitbuf (i32.shr_u (local.get $nextw) (local.get $tot)))
  #|          (local.set $used (i32.add (local.get $used) (i32.const 4)))
  #|          (local.set $nbits (i32.sub (i32.const 32) (local.get $tot)))))
  #|      ;; Emit match: doubling memory.copy when contiguous in ring, else byte loop
  #|      (if (i32.and (i32.le_u (local.get $dist) (local.get $pos))
  #|                   (i32.le_u (i32.add (local.get $pos) (local.get $mlen)) (i32.const 32768)))
  #|        (then
  #|          (local.set $rpos (i32.add (local.get $ring) (i32.sub (local.get $pos) (local.get $dist))))
  #|          (local.set $cur (i32.add (local.get $ring) (local.get $pos)))
  #|          (local.set $avail (local.get $dist))
  #|          (local.set $rem (local.get $mlen))
  #|          (loop $dup
  #|            (local.set $chunk (select (local.get $rem) (local.get $avail) (i32.lt_u (local.get $rem) (local.get $avail))))
  #|            (memory.copy (local.get $cur) (local.get $rpos) (local.get $chunk))
  #|            (local.set $cur (i32.add (local.get $cur) (local.get $chunk)))
  #|            (local.set $avail (i32.add (local.get $avail) (local.get $chunk)))
  #|            (br_if $dup (local.tee $rem (i32.sub (local.get $rem) (local.get $chunk)))))
  #|          (memory.copy (i32.add (local.get $dbase) (local.get $out))
  #|                       (i32.add (local.get $ring) (local.get $pos)) (local.get $mlen))
  #|          (local.set $out (i32.add (local.get $out) (local.get $mlen)))
  #|          (local.set $pos (i32.and (i32.add (local.get $pos) (local.get $mlen)) (i32.const 32767)))
  #|          (local.set $hist (i32.add (local.get $hist) (local.get $mlen)))
  #|          (if (i32.gt_u (local.get $hist) (i32.const 32768)) (then (local.set $hist (i32.const 32768)))))
  #|        (else
  #|          (local.set $rem (local.get $mlen))
  #|          (loop $copy
  #|            (local.set $sym (i32.load8_u (i32.add (local.get $ring)
  #|              (i32.and (i32.sub (local.get $pos) (local.get $dist)) (i32.const 32767)))))
  #|            (i32.store8 (i32.add (local.get $dbase) (local.get $out)) (local.get $sym))
  #|            (i32.store8 (i32.add (local.get $ring) (local.get $pos)) (local.get $sym))
  #|            (local.set $out (i32.add (local.get $out) (i32.const 1)))
  #|            (local.set $pos (i32.and (i32.add (local.get $pos) (i32.const 1)) (i32.const 32767)))
  #|            (br_if $copy (local.tee $rem (i32.sub (local.get $rem) (i32.const 1)))))
  #|          (local.set $hist (i32.add (local.get $hist) (local.get $mlen)))
  #|          (if (i32.gt_u (local.get $hist) (i32.const 32768)) (then (local.set $hist (i32.const 32768))))))
  #|      (br $tok)))
  #|  (if (i32.eq (local.get $out) (local.get $out0)) (then (return (i32.const 0))))
  #|  ;; Put back whole unread bytes so 0 <= nbits < 8 and hold = low nbits of bitbuf
  #|  (local.set $used (i32.sub (local.get $used) (i32.shr_u (local.get $nbits) (i32.const 3))))
  #|  (local.set $nbits (i32.and (local.get $nbits) (i32.const 7)))
  #|  (i32.store (local.get $s) (local.get $used))
  #|  (i32.store offset=4 (local.get $s) (local.get $out))
  #|  (i32.store offset=40 (local.get $s) (i32.add (i32.load offset=40 (local.get $s)) (i32.sub (local.get $out) (local.get $out0))))
  #|  (i32.store offset=48 (local.get $s)
  #|    (i32.and (local.get $bitbuf) (i32.sub (i32.shl (i32.const 1) (local.get $nbits)) (i32.const 1))))
  #|  (i32.store offset=52 (local.get $s) (local.get $nbits))
  #|  (i32.store offset=56 (local.get $s) (local.get $hist))
  #|  (i32.store offset=60 (local.get $s) (local.get $pos))
  #|  (i32.const 1))

///|
/// Fast-path dispatcher for TOKENS sub == 0: checks headroom and clean
/// boundary, builds both root tables, and runs `fast_loop`.
#borrow(state, src, dst)
fn fast_tokens(
  state : FixedArray[Byte],
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  dst : FixedArray[Byte],
  dst_off : Int32,
  dst_cap : Int32,
) -> Int32 {
  if read(state, 108) != 0 || read(state, 68) != 0 || read(state, 76) != 0 {
    return 0
  }
  if above(16, src_len - read(state, 0)) || above(258, dst_cap - read(state, 4)) {
    return 0
  }
  fast_root(state, 2048, LL, 9)
  fast_root(state, 3072, DIST, 6)
  fast_loop(state, src, src_off, src_len, dst, dst_off, dst_cap)
}
