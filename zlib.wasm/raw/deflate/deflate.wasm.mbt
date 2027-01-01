///|
/// The spans are a logical concatenation. Hash entries are one-based positions
/// in this string. A candidate is only a hint, even its first byte is checked.
/// A match token packs the lit/len symbol, length extra, distance symbol and
/// distance extra into 9 + 5 + 5 + 13 bits. A literal is its byte value.
/// No control word or destination byte changes until the exact size fits.
#hol.wat
#borrow(work)
extern "wasm" fn basic_block(
  hist_ptr : Int, hist_len : Int, block_ptr : Int, block_len : Int,
  dst_ptr : Int, dst_cap : Int, mode : Int, last : Int, work : FixedArray[Byte],
) -> Int =
  #|(func (param $hist i32) (param $hn i32) (param $src i32) (param $n i32)
  #|      (param $dst i32) (param $cap i32) (param $mode i32) (param $last i32)
  #|      (param $w i32) (result i32)
  #|  (local $size i32) (local $hold i32) (local $nb i32) (local $count i32)
  #|  (local $heads i32) (local $tokens i32) (local $pos i32) (local $slot i32)
  #|  (local $from i32) (local $d i32) (local $len i32) (local $limit i32)
  #|  (local $x i32) (local $y i32) (local $lk i32) (local $dk i32)
  #|  (local $sym i32) (local $ds i32) (local $tok i32) (local $bits i32)
  #|  (local $fixed i32) (local $p i32) (local $q i32) (local $width i32)
  #|  (local $code i32) (local $extra i32) (local $k i32) (local $rev i32)
  #|  (local $distance i32)
  #|  (if (local.get $mode) (then
  #|    (local.set $hold (i32.load offset=8 (local.get $w)))
  #|    (local.set $nb (i32.load offset=12 (local.get $w)))
  #|    (local.set $tokens (i32.add (local.get $w) (i32.const 64)))
  #|    (local.set $heads (i32.add (local.get $w) (i32.const 131136)))
  #|    (local.set $bits (i32.const 10)) ;; header and EOB
  #|    ;; The private mode-2 entry consumes the already checked Standard tape.
  #|    ;; Its history length argument carries the token count.
  #|    (if (i32.eq (local.get $mode) (i32.const 2)) (then
  #|      (local.set $bits (i32.load offset=327744 (local.get $w)))
  #|      (local.set $count (local.get $hn))
  #|    ) (else
  #|    ;; Hash three bytes, including triples straddling the history boundary.
  #|    (if (i32.ge_u (local.get $n) (i32.const 3)) (then
  #|      (memory.fill (local.get $heads) (i32.const 0) (i32.const 65536))
  #|      (block $seeded (loop $seed
  #|        (br_if $seeded (i32.ge_u (local.get $pos) (local.get $hn)))
  #|        (local.set $p (i32.add (local.get $hist) (local.get $pos)))
  #|        (local.set $q (i32.add (local.get $src) (i32.sub (local.get $pos) (local.get $hn))))
  #|        (local.set $x (i32.or (i32.load8_u (local.get $p))
  #|          (i32.shl (i32.load8_u (i32.add (i32.const 1) (select (local.get $p) (local.get $q)
  #|            (i32.lt_u (i32.add (local.get $pos) (i32.const 1)) (local.get $hn))))) (i32.const 8))))
  #|        (local.set $x (i32.or (local.get $x)
  #|          (i32.shl (i32.load8_u (i32.add (i32.const 2) (select (local.get $p) (local.get $q)
  #|            (i32.lt_u (i32.add (local.get $pos) (i32.const 2)) (local.get $hn))))) (i32.const 16))))
  #|        (local.set $slot (i32.shr_u (i32.mul (local.get $x) (i32.const 506832829)) (i32.const 18)))
  #|        (local.set $pos (i32.add (local.get $pos) (i32.const 1)))
  #|        (i32.store (i32.add (local.get $heads) (i32.shl (local.get $slot) (i32.const 2))) (local.get $pos))
  #|        (br $seed)
  #|      ))
  #|    ))
  #|    (local.set $pos (i32.const 0))
  #|    (block $priced (loop $tokenize
  #|      (br_if $priced (i32.ge_u (local.get $pos) (local.get $n)))
  #|      (local.set $p (i32.add (local.get $src) (local.get $pos)))
  #|      (local.set $limit (i32.sub (local.get $n) (local.get $pos)))
  #|      (local.set $len (i32.const 0))
  #|      (block $matched
  #|        (br_if $matched (i32.lt_u (local.get $limit) (i32.const 3)))
  #|        (local.set $x (i32.or (i32.load16_u (local.get $p))
  #|          (i32.shl (i32.load8_u offset=2 (local.get $p)) (i32.const 16))))
  #|        (local.set $slot (i32.shr_u (i32.mul (local.get $x) (i32.const 506832829)) (i32.const 18)))
  #|        (local.set $slot (i32.add (local.get $heads) (i32.shl (local.get $slot) (i32.const 2))))
  #|        (local.set $from (i32.load (local.get $slot)))
  #|        (local.set $q (i32.add (local.get $hn) (local.get $pos)))
  #|        (i32.store (local.get $slot) (i32.add (local.get $q) (i32.const 1)))
  #|        (br_if $matched (i32.eqz (local.get $from)))
  #|        (local.set $from (i32.sub (local.get $from) (i32.const 1)))
  #|        (br_if $matched (i32.ge_u (local.get $from) (local.get $q)))
  #|        (local.set $d (i32.sub (local.get $q) (local.get $from)))
  #|        (br_if $matched (i32.gt_u (local.get $d) (i32.const 32768)))
  #|        (local.set $limit (select (local.get $limit) (i32.const 258)
  #|          (i32.lt_u (local.get $limit) (i32.const 258))))
  #|        ;; Compare against original input, also when k >= distance.
  #|        (loop $extend
  #|          (local.set $q (i32.add (local.get $from) (local.get $len)))
  #|          (local.set $x (select (i32.add (local.get $hist) (local.get $q))
  #|            (i32.add (local.get $src) (i32.sub (local.get $q) (local.get $hn)))
  #|            (i32.lt_u (local.get $q) (local.get $hn))))
  #|          (br_if $matched (i32.ne (i32.load8_u (local.get $x))
  #|            (i32.load8_u (i32.add (local.get $p) (local.get $len)))))
  #|          (local.set $len (i32.add (local.get $len) (i32.const 1)))
  #|          (br_if $extend (i32.lt_u (local.get $len) (local.get $limit)))
  #|        )
  #|      )
  #|      (if (i32.lt_u (local.get $len) (i32.const 3)) (then
  #|        (local.set $len (i32.const 1))
  #|        (local.set $tok (i32.load8_u (local.get $p)))
  #|        (local.set $bits (i32.add (local.get $bits) (i32.add (i32.const 8)
  #|          (i32.ge_u (local.get $tok) (i32.const 144)))))
  #|      ) (else
  #|        ;; Four buckets per length width, two per distance width.
  #|        (local.set $x (i32.sub (local.get $len) (i32.const 3)))
  #|        (local.set $y (i32.sub (local.get $d) (i32.const 1)))
  #|        (local.set $lk (i32.sub (i32.const 29) (i32.clz (i32.or (local.get $x) (i32.const 4)))))
  #|        (local.set $dk (i32.sub (i32.const 30) (i32.clz (i32.or (local.get $y) (i32.const 2)))))
  #|        (local.set $sym (i32.add (i32.const 257) (i32.add (i32.shr_u (local.get $x) (local.get $lk))
  #|          (i32.shl (local.get $lk) (i32.const 2)))))
  #|        (if (i32.eq (local.get $len) (i32.const 258)) (then
  #|          (local.set $sym (i32.const 285))
  #|          (local.set $lk (i32.const 0))
  #|        ))
  #|        (local.set $ds (i32.add (i32.shr_u (local.get $y) (local.get $dk))
  #|          (i32.shl (local.get $dk) (i32.const 1))))
  #|        (local.set $x (i32.and (local.get $x) (i32.sub (i32.shl (i32.const 1) (local.get $lk)) (i32.const 1))))
  #|        (local.set $y (i32.and (local.get $y) (i32.sub (i32.shl (i32.const 1) (local.get $dk)) (i32.const 1))))
  #|        (local.set $tok (i32.or (i32.or (local.get $sym) (i32.shl (local.get $x) (i32.const 9)))
  #|          (i32.or (i32.shl (local.get $ds) (i32.const 14)) (i32.shl (local.get $y) (i32.const 19)))))
  #|        (local.set $bits (i32.add (local.get $bits) (i32.add (i32.add (local.get $lk) (local.get $dk))
  #|          (i32.add (i32.const 12) (i32.ge_u (local.get $sym) (i32.const 280))))))
  #|      ))
  #|      (i32.store (i32.add (local.get $tokens) (i32.shl (local.get $count) (i32.const 2))) (local.get $tok))
  #|      (local.set $count (i32.add (local.get $count) (i32.const 1)))
  #|      (local.set $pos (i32.add (local.get $pos) (local.get $len)))
  #|      (br $tokenize)
  #|    ))
  #|    ))
  #|    (local.set $size (i32.add (local.get $n) (i32.const 5)))
  #|    (local.set $fixed (i32.lt_u (local.get $bits) (i32.shl (local.get $size) (i32.const 3))))
  #|    (local.set $bits (i32.add (local.get $bits) (local.get $nb)))
  #|    (local.set $size (i32.add (local.get $size) (i32.gt_u (local.get $nb) (i32.const 5))))
  #|    (local.set $fixed (i32.and (local.get $fixed)
  #|      (i32.lt_u (local.get $bits) (i32.shl (local.get $size) (i32.const 3)))))
  #|    (if (local.get $fixed) (then
  #|      (local.set $size (i32.shr_u (i32.add (local.get $bits)
  #|        (i32.mul (local.get $last) (i32.const 7))) (i32.const 3)))
  #|    ))
  #|    (if (i32.gt_u (local.get $size) (local.get $cap)) (then (return (i32.const -2))))
  #|    (local.set $p (local.get $dst))
  #|    (local.set $hold (i32.or (local.get $hold) (i32.shl (i32.add (local.get $last)
  #|      (i32.shl (local.get $fixed) (i32.const 1))) (local.get $nb))))
  #|    (local.set $nb (i32.add (local.get $nb) (i32.const 3)))
  #|    (if (local.get $fixed) (then
  #|      ;; One field per iteration. Even the longest field (5+13 bits)
  #|      ;; plus the seven carried bits fits in an i32.
  #|      (local.set $pos (i32.const 0))
  #|      (block $done (loop $field
  #|        (block $drained (loop $drain
  #|          (br_if $drained (i32.lt_u (local.get $nb) (i32.const 8)))
  #|          (i32.store8 (local.get $p) (local.get $hold))
  #|          (local.set $p (i32.add (local.get $p) (i32.const 1)))
  #|          (local.set $nb (i32.sub (local.get $nb) (i32.const 8)))
  #|          (local.set $hold (i32.shr_u (local.get $hold) (i32.const 8)))
  #|          (br $drain)
  #|        ))
  #|        (if (local.get $distance) (then
  #|          (local.set $code (i32.and (i32.shr_u (local.get $tok) (i32.const 14)) (i32.const 31)))
  #|          (local.set $width (i32.const 5))
  #|          (local.set $k (select (i32.sub (i32.shr_u (local.get $code) (i32.const 1)) (i32.const 1))
  #|            (i32.const 0) (i32.ge_u (local.get $code) (i32.const 4))))
  #|          (local.set $extra (i32.shr_u (local.get $tok) (i32.const 19)))
  #|          (local.set $distance (i32.const 0))
  #|        ) (else
  #|          (br_if $done (i32.gt_u (local.get $pos) (local.get $count)))
  #|          (if (i32.eq (local.get $pos) (local.get $count)) (then
  #|            (local.set $tok (i32.const 256))
  #|          ) (else
  #|            (local.set $tok (i32.load (i32.add (local.get $tokens) (i32.shl (local.get $pos) (i32.const 2)))))
  #|          ))
  #|          (local.set $pos (i32.add (local.get $pos) (i32.const 1)))
  #|          (local.set $sym (i32.and (local.get $tok) (i32.const 511)))
  #|          (local.set $distance (i32.gt_u (local.get $sym) (i32.const 256)))
  #|          (local.set $extra (i32.and (i32.shr_u (local.get $tok) (i32.const 9)) (i32.const 31)))
  #|          (local.set $k (i32.const 0))
  #|          (if (i32.lt_u (local.get $sym) (i32.const 256)) (then
  #|            (local.set $x (i32.ge_u (local.get $sym) (i32.const 144)))
  #|            (local.set $code (i32.add (local.get $sym) (select (i32.const 256) (i32.const 48) (local.get $x))))
  #|            (local.set $width (i32.add (i32.const 8) (local.get $x)))
  #|          ) (else
  #|            (local.set $x (i32.ge_u (local.get $sym) (i32.const 280)))
  #|            (local.set $code (i32.sub (local.get $sym) (select (i32.const 88) (i32.const 256) (local.get $x))))
  #|            (local.set $width (i32.add (i32.const 7) (local.get $x)))
  #|            (if (i32.and (i32.ge_u (local.get $sym) (i32.const 265))
  #|                         (i32.lt_u (local.get $sym) (i32.const 285))) (then
  #|              (local.set $k (i32.shr_u (i32.sub (local.get $sym) (i32.const 261)) (i32.const 2)))
  #|            ))
  #|          ))
  #|        ))
  #|        ;; Reverse the nine-bit canonical code, then discard unused bits.
  #|        (local.set $rev (i32.or (i32.shl (i32.and (local.get $code) (i32.const 85)) (i32.const 1))
  #|          (i32.and (i32.shr_u (local.get $code) (i32.const 1)) (i32.const 85))))
  #|        (local.set $rev (i32.or (i32.shl (i32.and (local.get $rev) (i32.const 51)) (i32.const 2))
  #|          (i32.and (i32.shr_u (local.get $rev) (i32.const 2)) (i32.const 51))))
  #|        (local.set $rev (i32.or (i32.shl (i32.and (local.get $rev) (i32.const 15)) (i32.const 4))
  #|          (i32.shr_u (local.get $rev) (i32.const 4))))
  #|        (local.set $rev (i32.or (i32.shl (local.get $rev) (i32.const 1))
  #|          (i32.shr_u (local.get $code) (i32.const 8))))
  #|        (local.set $rev (i32.shr_u (local.get $rev) (i32.sub (i32.const 9) (local.get $width))))
  #|        (local.set $x (i32.or (local.get $rev) (i32.shl (local.get $extra) (local.get $width))))
  #|        (local.set $hold (i32.or (local.get $hold) (i32.shl (local.get $x) (local.get $nb))))
  #|        (local.set $nb (i32.add (local.get $nb) (i32.add (local.get $width) (local.get $k))))
  #|        (br $field)
  #|      ))
  #|      (if (i32.and (local.get $last) (i32.ne (local.get $nb) (i32.const 0))) (then
  #|        (i32.store8 (local.get $p) (local.get $hold))
  #|        (local.set $hold (i32.const 0))
  #|        (local.set $nb (i32.const 0))
  #|      ))
  #|    ) (else
  #|      ;; A stored header can straddle two bytes. Its type bits are zero.
  #|      (i32.store8 (local.get $p) (local.get $hold))
  #|      (if (i32.gt_u (local.get $nb) (i32.const 8)) (then
  #|        (local.set $p (i32.add (local.get $p) (i32.const 1)))
  #|        (i32.store8 (local.get $p) (i32.const 0))
  #|      ))
  #|      (i32.store16 offset=1 (local.get $p) (local.get $n))
  #|      (i32.store16 offset=3 (local.get $p) (i32.sub (i32.const 65535) (local.get $n)))
  #|      (memory.copy (i32.add (local.get $p) (i32.const 5)) (local.get $src) (local.get $n))
  #|      (local.set $hold (i32.const 0))
  #|      (local.set $nb (i32.const 0))
  #|    ))
  #|    (i32.store (local.get $w) (i32.add (i32.load (local.get $w)) (local.get $n)))
  #|    (i32.store offset=4 (local.get $w) (i32.add (i32.load offset=4 (local.get $w)) (local.get $size)))
  #|    (i32.store offset=8 (local.get $w) (local.get $hold))
  #|    (i32.store offset=12 (local.get $w) (local.get $nb))
  #|    (i32.store offset=16 (local.get $w) (local.get $count))
  #|    (i32.store offset=20 (local.get $w) (local.get $fixed))
  #|    (return (local.get $size))
  #|  ))
  #|  (local.set $size (i32.add (local.get $n) (i32.const 5)))
  #|  (if (i32.gt_u (local.get $size) (local.get $cap)) (then (return (i32.const -2))))
  #|  local.get 4
  #|  local.get 7
  #|  i32.store8
  #|  local.get 4
  #|  local.get 3
  #|  i32.store8 offset=1
  #|  local.get 4
  #|  local.get 3
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=2
  #|  local.get 4
  #|  i32.const 65535
  #|  local.get 3
  #|  i32.sub
  #|  i32.store8 offset=3
  #|  local.get 4
  #|  i32.const 65535
  #|  local.get 3
  #|  i32.sub
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=4
  #|  local.get 3
  #|  if
  #|    local.get 4
  #|    i32.const 5
  #|    i32.add
  #|    local.get 2
  #|    local.get 3
  #|    memory.copy
  #|  end
  #|  local.get 8
  #|  local.get 8
  #|  i32.load
  #|  local.get 3
  #|  i32.add
  #|  i32.store
  #|  local.get 8
  #|  local.get 8
  #|  i32.load offset=4
  #|  local.get 9
  #|  i32.add
  #|  i32.store offset=4
  #|  local.get 9)

///|
/// A header is a single transaction, including DICTID. Initialize all six
/// control words even when no output fits. Reserved bytes stay untouched.
#hol.wat
#borrow(dst, work)
extern "wasm" fn begin_frame(
  dst : FixedArray[Byte], cap : Int, size : Int, id : Int, work : FixedArray[Byte],
) -> Int =
  #|(func (param i32 i32 i32 i32 i32) (result i32)
  #|  local.get 4
  #|  i32.const 0
  #|  i32.store
  #|  local.get 4
  #|  i32.const 0
  #|  local.get 2
  #|  local.get 1
  #|  local.get 2
  #|  i32.lt_u
  #|  select
  #|  i32.store offset=4
  #|  local.get 4
  #|  i32.const 0
  #|  i32.store offset=8
  #|  local.get 4
  #|  i32.const 0
  #|  i32.store offset=12
  #|  local.get 4
  #|  i32.const 0
  #|  i32.store offset=16
  #|  local.get 4
  #|  i32.const 0
  #|  i32.store offset=20
  #|  local.get 1
  #|  local.get 2
  #|  i32.lt_u
  #|  if
  #|    i32.const -2
  #|    return
  #|  end
  #|  local.get 2
  #|  i32.const 10
  #|  i32.eq
  #|  if
  #|    local.get 0
  #|    i32.const 31
  #|    i32.store8
  #|    local.get 0
  #|    i32.const 139
  #|    i32.store8 offset=1
  #|    local.get 0
  #|    i32.const 8
  #|    i32.store8 offset=2
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=3
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=4
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=5
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=6
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=7
  #|    local.get 0
  #|    i32.const 0
  #|    i32.store8 offset=8
  #|    local.get 0
  #|    i32.const 255
  #|    i32.store8 offset=9
  #|    i32.const 10
  #|    return
  #|  end
  #|  i32.const 0
  #|  local.get 2
  #|  i32.eqz
  #|  br_if 0
  #|  drop
  #|  local.get 0
  #|  i32.const 120
  #|  i32.store8
  #|  local.get 2
  #|  i32.const 2
  #|  i32.eq
  #|  if
  #|    local.get 0
  #|    i32.const 1
  #|    i32.store8 offset=1
  #|    i32.const 2
  #|    return
  #|  end
  #|  local.get 0
  #|  i32.const 32
  #|  i32.store8 offset=1
  #|  local.get 0
  #|  local.get 3
  #|  i32.const 24
  #|  i32.shr_u
  #|  i32.store8 offset=2
  #|  local.get 0
  #|  local.get 3
  #|  i32.const 16
  #|  i32.shr_u
  #|  i32.store8 offset=3
  #|  local.get 0
  #|  local.get 3
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=4
  #|  local.get 0
  #|  local.get 3
  #|  i32.store8 offset=5
  #|  local.get 2)

///|
#hol.wat
#borrow(dst, work)
extern "wasm" fn end_zlib(
  dst : FixedArray[Byte], pos : Int, cap : Int, sum : Int, work : FixedArray[Byte],
) -> Int =
  #|(func (param i32 i32 i32 i32 i32) (result i32)
  #|  i32.const -2
  #|  local.get 2
  #|  local.get 1
  #|  i32.sub
  #|  i32.const 4
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 24
  #|  i32.shr_u
  #|  i32.store8
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 16
  #|  i32.shr_u
  #|  i32.store8 offset=1
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=2
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.store8 offset=3
  #|  local.get 4
  #|  local.get 1
  #|  i32.const 4
  #|  i32.add
  #|  i32.store offset=4
  #|  local.get 1
  #|  i32.const 4
  #|  i32.add)

///|
#hol.wat
#borrow(dst, work)
extern "wasm" fn end_gzip(
  dst : FixedArray[Byte], pos : Int, cap : Int, crc : Int, len : Int,
  work : FixedArray[Byte],
) -> Int =
  #|(func (param i32 i32 i32 i32 i32 i32) (result i32)
  #|  i32.const -2
  #|  local.get 2
  #|  local.get 1
  #|  i32.sub
  #|  i32.const 8
  #|  i32.lt_u
  #|  br_if 0
  #|  drop
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.store8 offset=0
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=1
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 16
  #|  i32.shr_u
  #|  i32.store8 offset=2
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 3
  #|  i32.const 24
  #|  i32.shr_u
  #|  i32.store8 offset=3
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 4
  #|  i32.store8 offset=4
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 4
  #|  i32.const 8
  #|  i32.shr_u
  #|  i32.store8 offset=5
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 4
  #|  i32.const 16
  #|  i32.shr_u
  #|  i32.store8 offset=6
  #|  local.get 0
  #|  local.get 1
  #|  i32.add
  #|  local.get 4
  #|  i32.const 24
  #|  i32.shr_u
  #|  i32.store8 offset=7
  #|  local.get 5
  #|  local.get 1
  #|  i32.const 8
  #|  i32.add
  #|  i32.store offset=4
  #|  local.get 1
  #|  i32.const 8
  #|  i32.add)

///|
#hol.wat
extern "wasm" fn block_size(left : Int) -> Int =
  #|(func (param i32) (result i32)
  #|  i32.const 32768
  #|  local.get 0
  #|  local.get 0
  #|  i32.const 32768
  #|  i32.gt_u
  #|  select)
