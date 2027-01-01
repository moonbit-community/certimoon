///|
/// Index the window in increasing order. prev[p] is exactly the head
/// before insertion of p, so even a lazy probe sees only older positions.
/// This includes both straddling history triples and all match interiors.
/// Heads use the Fast convention (p + 1). Narrowing old_head - 1 to u16
/// gives 0xffff for an empty chain. The last trigram starts at most at 65533.
#hol.wat
#borrow(work)
extern "wasm" fn standard_scan(
  hist_ptr : Int, hist_len : Int, block_ptr : Int, block_len : Int,
  work : FixedArray[Byte],
) -> Int =
  #|(func (param $hist i32) (param $hn i32) (param $src i32) (param $n i32)
  #|      (param $w i32) (result i32)
  #|  (local $heads i32) (local $links i32) (local $tokens i32)
  #|  (local $pos i32) (local $slot i32) (local $x i32) (local $y i32)
  #|  (local $count i32) (local $bits i32) (local $p i32) (local $q i32)
  #|  (local $len i32) (local $d i32) (local $limit i32) (local $from i32)
  #|  (local $cur i32) (local $probes i32) (local $k i32) (local $i i32)
  #|  (local $prevlen i32) (local $prevd i32)
  #|  (local $lk i32) (local $dk i32) (local $sym i32) (local $ds i32) (local $tok i32)
  #|  (local.set $heads (i32.add (local.get $w) (i32.const 131136)))
  #|  (local.set $links (i32.add (local.get $w) (i32.const 196672)))
  #|  (local.set $tokens (i32.add (local.get $w) (i32.const 64)))
  #|  (memory.fill (local.get $heads) (i32.const 0) (i32.const 65536))
  #|  (block $seeded (loop $seed
  #|    (br_if $seeded (i32.gt_u (i32.add (local.get $pos) (i32.const 3))
  #|      (i32.add (local.get $hn) (local.get $n))))
  #|    (if (i32.and (i32.ge_u (local.get $pos) (local.get $hn))
  #|                 (i32.le_u (i32.add (local.get $pos) (i32.const 4)) (i32.add (local.get $hn) (local.get $n)))) (then
  #|      (local.set $x (i32.and (i32.load (i32.add (local.get $src) (i32.sub (local.get $pos) (local.get $hn)))) (i32.const 16777215)))
  #|    ) (else
  #|      (if (i32.le_u (i32.add (local.get $pos) (i32.const 4)) (local.get $hn)) (then
  #|        (local.set $x (i32.and (i32.load (i32.add (local.get $hist) (local.get $pos))) (i32.const 16777215)))
  #|      ) (else
  #|        (local.set $p (i32.add (local.get $hist) (local.get $pos)))
  #|        (local.set $q (i32.add (local.get $src) (i32.sub (local.get $pos) (local.get $hn))))
  #|        (local.set $x (i32.load8_u (select (local.get $p) (local.get $q)
  #|          (i32.lt_u (local.get $pos) (local.get $hn)))))
  #|        (local.set $x (i32.or (local.get $x)
  #|          (i32.shl (i32.load8_u (i32.add (i32.const 1) (select (local.get $p) (local.get $q)
  #|            (i32.lt_u (i32.add (local.get $pos) (i32.const 1)) (local.get $hn))))) (i32.const 8))))
  #|        (local.set $x (i32.or (local.get $x)
  #|          (i32.shl (i32.load8_u (i32.add (i32.const 2) (select (local.get $p) (local.get $q)
  #|            (i32.lt_u (i32.add (local.get $pos) (i32.const 2)) (local.get $hn))))) (i32.const 16))))
  #|      ))
  #|    ))
  #|    (local.set $slot (i32.shr_u (i32.mul (local.get $x) (i32.const 506832829)) (i32.const 18)))
  #|    (local.set $slot (i32.add (local.get $heads) (i32.shl (local.get $slot) (i32.const 2))))
  #|    (i32.store16 (i32.add (local.get $links) (i32.shl (local.get $pos) (i32.const 1)))
  #|      (i32.sub (i32.load (local.get $slot)) (i32.const 1)))
  #|    (local.set $pos (i32.add (local.get $pos) (i32.const 1)))
  #|    (i32.store (local.get $slot) (local.get $pos))
  #|    (br $seed)
  #|  ))
  #|  (local.set $bits (i32.const 10))
  #|  (local.set $pos (i32.const 0))
  #|  (block $priced (loop $tokenize
  #|    (br_if $priced (i32.ge_u (local.get $pos) (local.get $n)))
  #|    (local.set $i (local.get $pos))
  #|    (block $chosen (loop $look
  #|      (local.set $len (i32.const 2))
  #|      (local.set $p (i32.add (local.get $src) (local.get $i)))
  #|      (local.set $limit (i32.sub (local.get $n) (local.get $i)))
  #|      (br_if $chosen (i32.lt_u (local.get $limit) (i32.const 3)))
  #|      (local.set $limit (select (local.get $limit) (i32.const 258)
  #|        (i32.lt_u (local.get $limit) (i32.const 258))))
  #|      (local.set $cur (i32.add (local.get $hn) (local.get $i)))
  #|      (local.set $from (local.get $cur))
  #|      (local.set $probes (select (i32.const 12) (i32.const 32) (i32.ne (local.get $i) (local.get $pos))))
  #|      (block $matched (loop $probe
  #|        (local.set $from (i32.load16_u
  #|          (i32.add (local.get $links) (i32.shl (local.get $from) (i32.const 1)))))
  #|        ;; The unsigned check also stops at the 0xffff sentinel.
  #|        (br_if $matched (i32.ge_u (local.get $from) (local.get $cur)))
  #|        (br_if $matched (i32.gt_u (i32.sub (local.get $cur) (local.get $from)) (i32.const 32768)))
  #|        ;; Reject without extending if this match cannot beat the best.
  #|        (local.set $q (i32.add (local.get $from) (local.get $len)))
  #|        (local.set $x (select (i32.add (local.get $hist) (local.get $q))
  #|          (i32.add (local.get $src) (i32.sub (local.get $q) (local.get $hn)))
  #|          (i32.lt_u (local.get $q) (local.get $hn))))
  #|        (if (i32.eq (i32.load8_u (local.get $x))
  #|          (i32.load8_u (i32.add (local.get $p) (local.get $len)))) (then
  #|          (local.set $k (i32.const 0))
  #|          (block $different
  #|            (if (i32.or (i32.ge_u (local.get $from) (local.get $hn))
  #|                        (i32.le_u (i32.add (local.get $from) (local.get $limit)) (local.get $hn))) (then
  #|              (local.set $q (select (i32.add (local.get $hist) (local.get $from))
  #|                                    (i32.add (local.get $src) (i32.sub (local.get $from) (local.get $hn)))
  #|                                    (i32.lt_u (local.get $from) (local.get $hn))))
  #|              (block $tail (loop $ext4
  #|                (br_if $tail (i32.gt_u (i32.add (local.get $k) (i32.const 4)) (local.get $limit)))
  #|                (br_if $tail (i32.ne (i32.load (i32.add (local.get $q) (local.get $k)))
  #|                                     (i32.load (i32.add (local.get $p) (local.get $k)))))
  #|                (local.set $k (i32.add (local.get $k) (i32.const 4)))
  #|                (br $ext4)
  #|              ))
  #|              (br_if $different (i32.ge_u (local.get $k) (local.get $limit)))
  #|            ))
  #|            (loop $extend
  #|              (local.set $q (i32.add (local.get $from) (local.get $k)))
  #|              (local.set $x (select (i32.add (local.get $hist) (local.get $q))
  #|                (i32.add (local.get $src) (i32.sub (local.get $q) (local.get $hn)))
  #|                (i32.lt_u (local.get $q) (local.get $hn))))
  #|              (br_if $different (i32.ne (i32.load8_u (local.get $x))
  #|                (i32.load8_u (i32.add (local.get $p) (local.get $k)))))
  #|              (local.set $k (i32.add (local.get $k) (i32.const 1)))
  #|              (br_if $extend (i32.lt_u (local.get $k) (local.get $limit)))
  #|            )
  #|          )
  #|          (if (i32.gt_u (local.get $k) (local.get $len)) (then
  #|            (local.set $len (local.get $k))
  #|            (local.set $d (i32.sub (local.get $cur) (local.get $from)))
  #|            (br_if $matched (i32.ge_u (local.get $len) (local.get $limit)))
  #|            (br_if $matched (i32.ge_u (local.get $len) (i32.const 128)))
  #|          ))
  #|        ))
  #|        (local.set $probes (i32.sub (local.get $probes) (i32.const 1)))
  #|        (br_if $probe (local.get $probes))
  #|      ))
  #|      (if (i32.and (i32.eq (local.get $len) (i32.const 3))
  #|                   (i32.gt_u (local.get $d) (i32.const 4096))) (then
  #|        (local.set $len (i32.const 2))
  #|      ))
  #|      (if (i32.ne (local.get $i) (local.get $pos)) (then
  #|        (if (i32.gt_u (local.get $len) (local.get $prevlen)) (then
  #|          ;; Commit the deferred literal and keep the winning next match.
  #|          (local.set $tok (i32.load8_u (i32.add (local.get $src) (local.get $pos))))
  #|          (local.set $bits (i32.add (local.get $bits) (i32.add (i32.const 8)
  #|            (i32.ge_u (local.get $tok) (i32.const 144)))))
  #|          (i32.store (i32.add (local.get $tokens) (i32.shl (local.get $count) (i32.const 2))) (local.get $tok))
  #|          (local.set $count (i32.add (local.get $count) (i32.const 1)))
  #|          (local.set $pos (local.get $i))
  #|        ) (else
  #|          (local.set $len (local.get $prevlen))
  #|          (local.set $d (local.get $prevd))
  #|        ))
  #|        (br $chosen)
  #|      ))
  #|      (br_if $chosen (i32.lt_u (local.get $len) (i32.const 3)))
  #|      (br_if $chosen (i32.ge_u (local.get $len) (i32.const 16)))
  #|      (br_if $chosen (i32.gt_u (i32.add (local.get $pos) (i32.const 4)) (local.get $n)))
  #|      (local.set $prevlen (local.get $len))
  #|      (local.set $prevd (local.get $d))
  #|      (local.set $i (i32.add (local.get $pos) (i32.const 1)))
  #|      (br $look)
  #|    ))
  #|    (local.set $p (i32.add (local.get $src) (local.get $pos)))
  #|    (if (i32.lt_u (local.get $len) (i32.const 3)) (then
  #|      (local.set $len (i32.const 1))
  #|      (local.set $tok (i32.load8_u (local.get $p)))
  #|      (local.set $bits (i32.add (local.get $bits) (i32.add (i32.const 8)
  #|        (i32.ge_u (local.get $tok) (i32.const 144)))))
  #|    ) (else
  #|      ;; Four buckets per length width, two per distance width.
  #|      (local.set $x (i32.sub (local.get $len) (i32.const 3)))
  #|      (local.set $y (i32.sub (local.get $d) (i32.const 1)))
  #|      (local.set $lk (i32.sub (i32.const 29) (i32.clz (i32.or (local.get $x) (i32.const 4)))))
  #|      (local.set $dk (i32.sub (i32.const 30) (i32.clz (i32.or (local.get $y) (i32.const 2)))))
  #|      (local.set $sym (i32.add (i32.const 257) (i32.add (i32.shr_u (local.get $x) (local.get $lk))
  #|        (i32.shl (local.get $lk) (i32.const 2)))))
  #|      (if (i32.eq (local.get $len) (i32.const 258)) (then
  #|        (local.set $sym (i32.const 285))
  #|        (local.set $lk (i32.const 0))
  #|      ))
  #|      (local.set $ds (i32.add (i32.shr_u (local.get $y) (local.get $dk))
  #|        (i32.shl (local.get $dk) (i32.const 1))))
  #|      (local.set $x (i32.and (local.get $x) (i32.sub (i32.shl (i32.const 1) (local.get $lk)) (i32.const 1))))
  #|      (local.set $y (i32.and (local.get $y) (i32.sub (i32.shl (i32.const 1) (local.get $dk)) (i32.const 1))))
  #|      (local.set $tok (i32.or (i32.or (local.get $sym) (i32.shl (local.get $x) (i32.const 9)))
  #|        (i32.or (i32.shl (local.get $ds) (i32.const 14)) (i32.shl (local.get $y) (i32.const 19)))))
  #|      (local.set $bits (i32.add (local.get $bits) (i32.add (i32.add (local.get $lk) (local.get $dk))
  #|        (i32.add (i32.const 12) (i32.ge_u (local.get $sym) (i32.const 280))))))
  #|    ))
  #|    (i32.store (i32.add (local.get $tokens) (i32.shl (local.get $count) (i32.const 2))) (local.get $tok))
  #|    (local.set $count (i32.add (local.get $count) (i32.const 1)))
  #|    (local.set $pos (i32.add (local.get $pos) (local.get $len)))
  #|    (br $tokenize)
  #|  ))
  #|  (i32.store offset=327744 (local.get $w) (local.get $bits))
  #|  (local.get $count))
