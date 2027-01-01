///|
/// Low byte = length, remaining bits = reversed canonical code. The same
/// representation is used for validated header fields. No builder weights
/// or queue links enter this pass.
#hol.wat
extern "wasm" fn validate_and_assign_codes(
  lens : Int, n : Int, depth : Int, allow_empty : Int, counts : Int,
) -> Int =
  #|(func (param $lens i32) (param $n i32) (param $d i32) (param $empty i32) (param $c i32) (result i32)
  #|  (local $i i32) (local $p i32) (local $w i32) (local $next i32)
  #|  (local $used i32) (local $v i32) (local $rev i32) (local $k i32)
  #|  (memory.fill (local.get $c) (i32.const 0) (i32.const 64))
  #|  (loop $hist
  #|    (local.set $w (i32.load (i32.add (local.get $lens) (i32.shl (local.get $i) (i32.const 2)))))
  #|    (if (i32.gt_u (local.get $w) (local.get $d)) (then (return (i32.const 0))))
  #|    (if (local.get $w) (then
  #|      (local.set $p (i32.add (local.get $c) (i32.shl (local.get $w) (i32.const 2))))
  #|      (i32.store (local.get $p) (i32.add (i32.load (local.get $p)) (i32.const 1)))
  #|      (local.set $used (i32.add (local.get $used) (i32.const 1)))
  #|    ))
  #|    (local.set $i (i32.add (local.get $i) (i32.const 1)))
  #|    (br_if $hist (i32.lt_u (local.get $i) (local.get $n)))
  #|  )
  #|  (local.set $i (i32.const 1))
  #|  (loop $slots
  #|    (local.set $p (i32.add (local.get $c) (i32.shl (local.get $i) (i32.const 2))))
  #|    (local.set $next (i32.shl (local.get $next) (i32.const 1)))
  #|    (i32.store offset=64 (local.get $p) (local.get $next))
  #|    (local.set $next (i32.add (local.get $next) (i32.load (local.get $p))))
  #|    (local.set $i (i32.add (local.get $i) (i32.const 1)))
  #|    (br_if $slots (i32.le_u (local.get $i) (local.get $d)))
  #|  )
  #|  (if (i32.ne (local.get $next) (i32.shl (i32.const 1) (local.get $d))) (then
  #|    (if (i32.eq (local.get $d) (i32.const 7)) (then (return (i32.const 0))))
  #|    (if (i32.eqz (local.get $used)) (then (return (local.get $empty))))
  #|    (if (i32.or (i32.ne (local.get $used) (i32.const 1))
  #|                (i32.ne (i32.load offset=4 (local.get $c)) (i32.const 1))) (then (return (i32.const 0))))
  #|  ))
  #|  (loop $assign
  #|    (local.set $w (i32.load (local.get $lens)))
  #|    (if (local.get $w) (then
  #|      (local.set $p (i32.add (local.get $c) (i32.shl (local.get $w) (i32.const 2))))
  #|      (local.set $v (i32.load offset=64 (local.get $p)))
  #|      (i32.store offset=64 (local.get $p) (i32.add (local.get $v) (i32.const 1)))
  #|      (local.set $rev (i32.const 0))
  #|      (local.set $k (local.get $w))
  #|      (loop $reverse
  #|        (local.set $rev (i32.or (i32.shl (local.get $rev) (i32.const 1)) (i32.and (local.get $v) (i32.const 1))))
  #|        (local.set $v (i32.shr_u (local.get $v) (i32.const 1)))
  #|        (local.set $k (i32.sub (local.get $k) (i32.const 1)))
  #|        (br_if $reverse (local.get $k))
  #|      )
  #|      (i32.store (local.get $lens) (i32.or (i32.shl (local.get $rev) (i32.const 8)) (local.get $w)))
  #|    ))
  #|    (local.set $lens (i32.add (local.get $lens) (i32.const 4)))
  #|    (local.set $n (i32.sub (local.get $n) (i32.const 1)))
  #|    (br_if $assign (local.get $n))
  #|  )
  #|  (i32.const 1))

///|
/// Check the omitted CL suffix and materialize H[LIT,DIST,CLEN] and
/// the permuted three-bit widths for the common field writer.
#hol.wat
extern "wasm" fn prepare_header(a : Int, nl : Int, nd : Int, nc : Int) -> Int =
  #|(func (param $a i32) (param $nl i32) (param $nd i32) (param $nc i32) (result i32)
  #|  (local $i i32) (local $s i32) (local $w i32)
  #|  (if (i32.eqz (i32.load8_u offset=2560 (local.get $a))) (then (return (i32.const 0))))
  #|  (i32.store offset=4608 (local.get $a)
  #|    (i32.or (i32.or (i32.const 14) (i32.shl (i32.sub (local.get $nl) (i32.const 257)) (i32.const 8)))
  #|      (i32.or (i32.shl (i32.sub (local.get $nd) (i32.const 1)) (i32.const 13))
  #|              (i32.shl (i32.sub (local.get $nc) (i32.const 4)) (i32.const 18)))))
  #|  (loop $order
  #|    (local.set $s (i32.load8_u offset=16 (i32.add (local.get $a) (local.get $i))))
  #|    (local.set $w (i32.load8_u offset=2816 (i32.add (local.get $a) (i32.shl (local.get $s) (i32.const 2)))))
  #|    (if (i32.lt_u (local.get $i) (local.get $nc)) (then
  #|      (i32.store offset=4612 (i32.add (local.get $a) (i32.shl (local.get $i) (i32.const 2)))
  #|        (i32.or (i32.const 3) (i32.shl (local.get $w) (i32.const 8))))
  #|    ) (else (if (local.get $w) (then (return (i32.const 0))))))
  #|    (local.set $i (i32.add (local.get $i) (i32.const 1)))
  #|    (br_if $order (i32.lt_u (local.get $i) (i32.const 19)))
  #|  )
  #|  (i32.const 1))

///|
/// Expand against the original two tables, independently of the joined
/// builder buffer. Only exact, covered runs reach the header field tape.
#hol.wat
extern "wasm" fn validate_runs(a : Int, nl : Int, nd : Int, nc : Int, nr : Int) -> Int =
  #|(func (param $a i32) (param $nl i32) (param $nd i32) (param $nc i32) (param $nr i32) (result i32)
  #|  (local $i i32) (local $j i32) (local $s i32) (local $x i32) (local $k i32)
  #|  (local $r i32) (local $prev i32) (local $field i32) (local $w i32)
  #|  (local $p i32) (local $sum i32) (local $out i32)
  #|  (local.set $out (i32.add (local.get $a) (i32.shl (local.get $nc) (i32.const 2))))
  #|  (loop $run
  #|    (local.set $x (i32.load offset=3072 (i32.add (local.get $a) (i32.shl (local.get $i) (i32.const 2)))))
  #|    (local.set $s (i32.and (local.get $x) (i32.const 255)))
  #|    (local.set $x (i32.shr_u (local.get $x) (i32.const 8)))
  #|    (if (i32.gt_u (local.get $s) (i32.const 18)) (then (return (i32.const 0))))
  #|    (local.set $field (i32.load offset=2816 (i32.add (local.get $a) (i32.shl (local.get $s) (i32.const 2)))))
  #|    (local.set $w (i32.and (local.get $field) (i32.const 255)))
  #|    (if (i32.eqz (local.get $w)) (then (return (i32.const 0))))
  #|    (if (i32.lt_u (local.get $s) (i32.const 16)) (then
  #|      (local.set $k (i32.const 0))
  #|      (local.set $r (i32.const 1))
  #|      (local.set $prev (local.get $s))
  #|    ) (else
  #|      (local.set $r (i32.add (local.get $x) (i32.const 3)))
  #|      (local.set $k (i32.const 2))
  #|      (if (i32.eq (local.get $s) (i32.const 16)) (then
  #|        (if (i32.eqz (local.get $j)) (then (return (i32.const 0))))
  #|      ) (else
  #|        (local.set $prev (i32.const 0))
  #|        (local.set $k (i32.const 3))
  #|        (if (i32.eq (local.get $s) (i32.const 18)) (then
  #|          (local.set $k (i32.const 7))
  #|          (local.set $r (i32.add (local.get $x) (i32.const 11)))
  #|        ))
  #|      ))
  #|    ))
  #|    (if (i32.ge_u (local.get $x) (i32.shl (i32.const 1) (local.get $k))) (then (return (i32.const 0))))
  #|    (if (i32.gt_u (i32.add (local.get $j) (local.get $r)) (i32.add (local.get $nl) (local.get $nd)))
  #|      (then (return (i32.const 0))))
  #|    (loop $repeat
  #|      (local.set $p (select
  #|        (i32.add (i32.const 1536) (i32.shl (local.get $j) (i32.const 2)))
  #|        (i32.add (i32.const 2688) (i32.shl (i32.sub (local.get $j) (local.get $nl)) (i32.const 2)))
  #|        (i32.lt_u (local.get $j) (local.get $nl))))
  #|      (if (i32.ne (i32.load8_u (i32.add (local.get $a) (local.get $p))) (local.get $prev))
  #|        (then (return (i32.const 0))))
  #|      (local.set $j (i32.add (local.get $j) (i32.const 1)))
  #|      (local.set $r (i32.sub (local.get $r) (i32.const 1)))
  #|      (br_if $repeat (local.get $r))
  #|    )
  #|    (i32.store offset=4612 (local.get $out) (i32.or (i32.add (local.get $field) (local.get $k))
  #|      (i32.shl (local.get $x) (i32.add (local.get $w) (i32.const 8)))))
  #|    (local.set $sum (i32.add (local.get $sum) (i32.add (local.get $k) (local.get $w))))
  #|    (local.set $out (i32.add (local.get $out) (i32.const 4)))
  #|    (local.set $i (i32.add (local.get $i) (i32.const 1)))
  #|    (br_if $run (i32.lt_u (local.get $i) (local.get $nr)))
  #|  )
  #|  (select (local.get $sum) (i32.const 0) (i32.eq (local.get $j) (i32.add (local.get $nl) (local.get $nd)))))

///|
/// Validate coverage against the actual tape. Return zero for a rejected
/// plan or if fixed/stored wins. A fixed/dynamic tie stays fixed.
#hol.wat
extern "wasm" fn price_dynamic(
  w : Int, count : Int, n : Int, nl : Int, nd : Int, header : Int, last : Int,
) -> Int =
  #|(func (param $w i32) (param $count i32) (param $n i32) (param $nl i32)
  #|  (param $nd i32) (param $bits i32) (param $last i32) (result i32)
  #|  (local $i i32) (local $v i32) (local $s i32) (local $k i32) (local $nb i32)
  #|  (local.set $bits (i32.add (local.get $bits) (i32.load8_u offset=330304 (local.get $w))))
  #|  (block $done (loop $token
  #|    (br_if $done (i32.ge_u (local.get $i) (local.get $count)))
  #|    (local.set $v (i32.load offset=64 (i32.add (local.get $w) (i32.shl (local.get $i) (i32.const 2)))))
  #|    (local.set $s (i32.and (local.get $v) (i32.const 511)))
  #|    (if (i32.or (i32.ge_u (local.get $s) (local.get $nl)) (i32.eq (local.get $s) (i32.const 256)))
  #|      (then (return (i32.const 0))))
  #|    (local.set $k (i32.load8_u offset=329280 (i32.add (local.get $w) (i32.shl (local.get $s) (i32.const 2)))))
  #|    (if (i32.eqz (local.get $k)) (then (return (i32.const 0))))
  #|    (local.set $bits (i32.add (local.get $bits) (local.get $k)))
  #|    (if (i32.gt_u (local.get $s) (i32.const 256)) (then
  #|      (if (i32.and (i32.ge_u (local.get $s) (i32.const 265)) (i32.lt_u (local.get $s) (i32.const 285))) (then
  #|        (local.set $bits (i32.add (local.get $bits) (i32.shr_u (i32.sub (local.get $s) (i32.const 261)) (i32.const 2))))
  #|      ))
  #|      (local.set $s (i32.and (i32.shr_u (local.get $v) (i32.const 14)) (i32.const 31)))
  #|      (if (i32.ge_u (local.get $s) (local.get $nd)) (then (return (i32.const 0))))
  #|      (local.set $k (i32.load8_u offset=330432 (i32.add (local.get $w) (i32.shl (local.get $s) (i32.const 2)))))
  #|      (if (i32.eqz (local.get $k)) (then (return (i32.const 0))))
  #|      (local.set $bits (i32.add (local.get $bits) (local.get $k)))
  #|      (if (i32.ge_u (local.get $s) (i32.const 4)) (then
  #|        (local.set $bits (i32.add (local.get $bits) (i32.shr_u (i32.sub (local.get $s) (i32.const 2)) (i32.const 1))))
  #|      ))
  #|    ))
  #|    (local.set $i (i32.add (local.get $i) (i32.const 1)))
  #|    (br $token)
  #|  ))
  #|  (if (i32.ge_u (local.get $bits) (i32.load offset=327744 (local.get $w))) (then (return (i32.const 0))))
  #|  (local.set $n (i32.add (local.get $n) (i32.const 5)))
  #|  (if (i32.ge_u (local.get $bits) (i32.shl (local.get $n) (i32.const 3))) (then (return (i32.const 0))))
  #|  (local.set $nb (i32.load offset=12 (local.get $w)))
  #|  (local.set $bits (i32.add (local.get $bits) (local.get $nb)))
  #|  (local.set $n (i32.add (local.get $n) (i32.gt_u (local.get $nb) (i32.const 5))))
  #|  (if (i32.ge_u (local.get $bits) (i32.shl (local.get $n) (i32.const 3))) (then (return (i32.const 0))))
  #|  (i32.shr_u (i32.add (local.get $bits) (i32.mul (local.get $last) (i32.const 7))) (i32.const 3)))

///|
/// Append at most 15 bits at a time. A distance code and its extra
/// bits are separate fields, so even a 15+13 pair cannot overflow.
#hol.wat
extern "wasm" fn emit_dynamic_block(
  w : Int, count : Int, n : Int, fields : Int, dst : Int, size : Int, last : Int,
) -> Int =
  #|(func (param $w i32) (param $count i32) (param $n i32) (param $fields i32)
  #|  (param $dst i32) (param $size i32) (param $last i32) (result i32)
  #|  (local $hold i32) (local $nb i32) (local $h i32) (local $i i32)
  #|  (local $tok i32) (local $s i32) (local $v i32) (local $k i32)
  #|  (local $extra i32) (local $width i32) (local $dist i32)
  #|  (local.set $nb (i32.load offset=12 (local.get $w)))
  #|  (local.set $hold (i32.or (i32.load offset=8 (local.get $w))
  #|    (i32.shl (i32.add (i32.const 4) (local.get $last)) (local.get $nb))))
  #|  (local.set $nb (i32.add (local.get $nb) (i32.const 3)))
  #|  (block $done (loop $next
  #|    (block $ready (loop $drain
  #|      (br_if $ready (i32.lt_u (local.get $nb) (i32.const 8)))
  #|      (i32.store8 (local.get $dst) (local.get $hold))
  #|      (local.set $hold (i32.shr_u (local.get $hold) (i32.const 8)))
  #|      (local.set $nb (i32.sub (local.get $nb) (i32.const 8)))
  #|      (local.set $dst (i32.add (local.get $dst) (i32.const 1)))
  #|      (br $drain)
  #|    ))
  #|    (block $append
  #|      (if (local.get $width) (then
  #|        (local.set $k (local.get $width))
  #|        (local.set $v (local.get $extra))
  #|        (local.set $width (i32.const 0))
  #|        (br $append)
  #|      ))
  #|      (block $packed
  #|        (if (i32.lt_u (local.get $h) (local.get $fields)) (then
  #|          (local.set $v (i32.load offset=332352 (i32.add (local.get $w) (i32.shl (local.get $h) (i32.const 2)))))
  #|          (local.set $h (i32.add (local.get $h) (i32.const 1)))
  #|          (br $packed)
  #|        ))
  #|        (if (local.get $dist) (then
  #|          (local.set $s (i32.and (i32.shr_u (local.get $tok) (i32.const 14)) (i32.const 31)))
  #|          (local.set $v (i32.load offset=330432 (i32.add (local.get $w) (i32.shl (local.get $s) (i32.const 2)))))
  #|          (local.set $extra (i32.shr_u (local.get $tok) (i32.const 19)))
  #|          (if (i32.ge_u (local.get $s) (i32.const 4)) (then
  #|            (local.set $width (i32.shr_u (i32.sub (local.get $s) (i32.const 2)) (i32.const 1)))
  #|          ))
  #|          (local.set $dist (i32.const 0))
  #|          (br $packed)
  #|        ))
  #|        (br_if $done (i32.gt_u (local.get $i) (local.get $count)))
  #|        (local.set $tok (i32.const 256))
  #|        (if (i32.lt_u (local.get $i) (local.get $count)) (then
  #|          (local.set $tok (i32.load offset=64 (i32.add (local.get $w) (i32.shl (local.get $i) (i32.const 2)))))
  #|        ))
  #|        (local.set $i (i32.add (local.get $i) (i32.const 1)))
  #|        (local.set $s (i32.and (local.get $tok) (i32.const 511)))
  #|        (local.set $v (i32.load offset=329280 (i32.add (local.get $w) (i32.shl (local.get $s) (i32.const 2)))))
  #|        (local.set $dist (i32.gt_u (local.get $s) (i32.const 256)))
  #|        (if (i32.and (i32.ge_u (local.get $s) (i32.const 265)) (i32.lt_u (local.get $s) (i32.const 285))) (then
  #|          (local.set $width (i32.shr_u (i32.sub (local.get $s) (i32.const 261)) (i32.const 2)))
  #|          (local.set $extra (i32.and (i32.shr_u (local.get $tok) (i32.const 9)) (i32.const 31)))
  #|        ))
  #|      )
  #|      (local.set $k (i32.and (local.get $v) (i32.const 255)))
  #|      (local.set $v (i32.shr_u (local.get $v) (i32.const 8)))
  #|    )
  #|    (local.set $hold (i32.or (local.get $hold) (i32.shl (local.get $v) (local.get $nb))))
  #|    (local.set $nb (i32.add (local.get $nb) (local.get $k)))
  #|    (br $next)
  #|  ))
  #|  (if (i32.and (local.get $last) (i32.ne (local.get $nb) (i32.const 0))) (then
  #|    (i32.store8 (local.get $dst) (local.get $hold))
  #|    (local.set $hold (i32.const 0))
  #|    (local.set $nb (i32.const 0))
  #|  ))
  #|  (i32.store (local.get $w) (i32.add (i32.load (local.get $w)) (local.get $n)))
  #|  (i32.store offset=4 (local.get $w) (i32.add (i32.load offset=4 (local.get $w)) (local.get $size)))
  #|  (i32.store offset=8 (local.get $w) (local.get $hold))
  #|  (i32.store offset=12 (local.get $w) (local.get $nb))
  #|  (i32.store offset=16 (local.get $w) (local.get $count))
  #|  (i32.store offset=20 (local.get $w) (i32.const 2))
  #|  (local.get $size))
