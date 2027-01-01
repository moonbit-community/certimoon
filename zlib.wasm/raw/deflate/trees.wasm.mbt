///|
/// All offsets are relative to work + 327744. Each alphabet has a frequency
/// array and a separate array of u32 lengths, later augmented with codes.
/// The tree builder never needs the output pointer or the control words.
#hol.wat
extern "wasm" fn count_symbols(tape : Int, count : Int, area : Int) -> Int =
  #|(func (param $t i32) (param $n i32) (param $a i32) (result i32)
  #|  (local $v i32) (local $s i32) (local $p i32) (local $matched i32)
  #|  (memory.fill (i32.add (local.get $a) (i32.const 64)) (i32.const 0) (i32.const 1360))
  #|  (i32.store offset=1088 (local.get $a) (i32.const 1)) ;; EOB
  #|  (block $done (loop $token
  #|    (br_if $done (i32.eqz (local.get $n)))
  #|    (local.set $v (i32.load (local.get $t)))
  #|    (local.set $s (i32.and (local.get $v) (i32.const 511)))
  #|    (if (i32.ge_u (local.get $s) (i32.const 286)) (then (return (i32.const 0))))
  #|    (local.set $p (i32.add (local.get $a) (i32.shl (local.get $s) (i32.const 2))))
  #|    (i32.store offset=64 (local.get $p) (i32.add (i32.load offset=64 (local.get $p)) (i32.const 1)))
  #|    (if (i32.gt_u (local.get $s) (i32.const 256)) (then
  #|      (local.set $s (i32.and (i32.shr_u (local.get $v) (i32.const 14)) (i32.const 31)))
  #|      (if (i32.ge_u (local.get $s) (i32.const 30)) (then (return (i32.const 0))))
  #|      (local.set $p (i32.add (local.get $a) (i32.shl (local.get $s) (i32.const 2))))
  #|      (i32.store offset=1216 (local.get $p) (i32.add (i32.load offset=1216 (local.get $p)) (i32.const 1)))
  #|      (local.set $matched (i32.const 1))
  #|    ))
  #|    (local.set $t (i32.add (local.get $t) (i32.const 4)))
  #|    (local.set $n (i32.sub (local.get $n) (i32.const 1)))
  #|    (br $token)
  #|  ))
  #|  (if (i32.eqz (local.get $matched)) (then (i32.store offset=1216 (local.get $a) (i32.const 1))))
  #|  (i32.const 1))

///|
/// Stable insertion sort of at most 286 active leaves. The high bits hold
/// the weight and the low nine bits the symbol. Return the queue size in bytes.
#hol.wat
extern "wasm" fn sort_leaves(freq : Int, n : Int, q : Int, scale : Int) -> Int =
  #|(func (param $f i32) (param $n i32) (param $q i32) (param $scale i32) (result i32)
  #|  (local $i i32) (local $j i32) (local $end i32) (local $x i32) (local $y i32)
  #|  (loop $symbol
  #|    (local.set $x (i32.load (local.get $f)))
  #|    (if (local.get $x) (then
  #|      (if (local.get $scale) (then
  #|        (local.set $x (i32.shr_u (i32.add (local.get $x) (i32.const 1)) (i32.const 1)))
  #|        (i32.store (local.get $f) (local.get $x))
  #|      ))
  #|      (local.set $x (i32.or (i32.shl (local.get $x) (i32.const 9)) (local.get $i)))
  #|      (local.set $j (local.get $end))
  #|      (block $placed (loop $insert
  #|        (br_if $placed (i32.eqz (local.get $j)))
  #|        (local.set $y (i32.load (i32.add (local.get $q) (i32.sub (local.get $j) (i32.const 4)))))
  #|        (br_if $placed (i32.le_u (local.get $y) (local.get $x)))
  #|        (i32.store (i32.add (local.get $q) (local.get $j)) (local.get $y))
  #|        (local.set $j (i32.sub (local.get $j) (i32.const 4)))
  #|        (br $insert)
  #|      ))
  #|      (i32.store (i32.add (local.get $q) (local.get $j)) (local.get $x))
  #|      (local.set $end (i32.add (local.get $end) (i32.const 4)))
  #|    ))
  #|    (local.set $f (i32.add (local.get $f) (i32.const 4)))
  #|    (local.set $i (i32.add (local.get $i) (i32.const 1)))
  #|    (br_if $symbol (i32.lt_u (local.get $i) (local.get $n)))
  #|  )
  #|  (local.get $end))

///|
/// Consume the two smallest weights from the leaf and internal queues.
/// A leaf wins ties. Parents follow their children, so one reverse pass
/// turns all parent offsets into depths. q[2304..4608) holds that array.
#hol.wat
extern "wasm" fn merge_queues(q : Int, leaves : Int, lens : Int, n : Int) -> Int =
  #|(func (param $q i32) (param $leaves i32) (param $lens i32) (param $n i32) (result i32)
  #|  (local $l i32) (local $r i32) (local $end i32) (local $root i32)
  #|  (local $sum i32) (local $i i32) (local $j i32) (local $depth i32) (local $max i32)
  #|  (memory.fill (local.get $lens) (i32.const 0) (i32.shl (local.get $n) (i32.const 2)))
  #|  (if (i32.eqz (local.get $leaves)) (then (return (i32.const 32))))
  #|  (local.set $r (local.get $leaves))
  #|  (local.set $end (local.get $leaves))
  #|  (local.set $root (i32.sub (i32.shl (local.get $leaves) (i32.const 1)) (i32.const 8)))
  #|  (block $merged (loop $merge
  #|    (br_if $merged (i32.gt_u (local.get $end) (local.get $root)))
  #|    (local.set $sum (i32.const 0))
  #|    (local.set $j (i32.const 2))
  #|    (loop $pop
  #|      (block $chosen (block $inner
  #|        (br_if $inner (i32.ge_u (local.get $l) (local.get $leaves)))
  #|        (if (i32.lt_u (local.get $r) (local.get $end)) (then
  #|          (br_if $inner (i32.gt_u (i32.load (i32.add (local.get $q) (local.get $l)))
  #|            (i32.load (i32.add (local.get $q) (local.get $r)))))
  #|        ))
  #|        (local.set $i (local.get $l))
  #|        (local.set $l (i32.add (local.get $l) (i32.const 4)))
  #|        (br $chosen)
  #|      )
  #|        (if (i32.ge_u (local.get $r) (local.get $end)) (then (return (i32.const 32))))
  #|        (local.set $i (local.get $r))
  #|        (local.set $r (i32.add (local.get $r) (i32.const 4)))
  #|      )
  #|      (local.set $sum (i32.add (local.get $sum)
  #|        (i32.and (i32.load (i32.add (local.get $q) (local.get $i))) (i32.const -512))))
  #|      (i32.store offset=2304 (i32.add (local.get $q) (local.get $i)) (local.get $end))
  #|      (local.set $j (i32.sub (local.get $j) (i32.const 1)))
  #|      (br_if $pop (local.get $j))
  #|    )
  #|    (i32.store (i32.add (local.get $q) (local.get $end)) (i32.or (local.get $sum) (i32.const 511)))
  #|    (local.set $end (i32.add (local.get $end) (i32.const 4)))
  #|    (br $merge)
  #|  ))
  #|  (local.set $i (local.get $root))
  #|  (local.set $depth (i32.eqz (local.get $root)))
  #|  (loop $walk
  #|    (i32.store offset=2304 (i32.add (local.get $q) (local.get $i)) (local.get $depth))
  #|    (if (i32.lt_u (local.get $i) (local.get $leaves)) (then
  #|      (local.set $j (i32.and (i32.load (i32.add (local.get $q) (local.get $i))) (i32.const 511)))
  #|      (if (i32.ge_u (local.get $j) (local.get $n)) (then (return (i32.const 32))))
  #|      (i32.store (i32.add (local.get $lens) (i32.shl (local.get $j) (i32.const 2))) (local.get $depth))
  #|      (if (i32.gt_u (local.get $depth) (local.get $max)) (then (local.set $max (local.get $depth))))
  #|    ))
  #|    (if (i32.eqz (local.get $i)) (then (return (local.get $max))))
  #|    (local.set $i (i32.sub (local.get $i) (i32.const 4)))
  #|    (local.set $j (i32.load offset=2304 (i32.add (local.get $q) (local.get $i))))
  #|    (if (i32.gt_u (local.get $j) (local.get $root)) (then (return (i32.const 32))))
  #|    (local.set $depth (i32.add (i32.load offset=2304 (i32.add (local.get $q) (local.get $j))) (i32.const 1)))
  #|    (br $walk)
  #|  )
  #|  (i32.const 32))

///|
/// The CL tree must be complete, even for a one-symbol RLE stream.
#hol.wat
extern "wasm" fn add_cl_leaf(q : Int, freq : Int) -> Int =
  #|(func (param $q i32) (param $f i32) (result i32)
  #|  (local $i i32)
  #|  (local.set $i (i32.eqz (i32.and (i32.load (local.get $q)) (i32.const 511))))
  #|  (i32.store (i32.add (local.get $f) (i32.shl (local.get $i) (i32.const 2))) (i32.const 1))
  #|  (i32.const 1))

///|
#hol.wat
extern "wasm" fn trim_lengths(lens : Int, n : Int, min : Int) -> Int =
  #|(func (param $p i32) (param $n i32) (param $min i32) (result i32)
  #|  (block $done (loop $trim
  #|    (br_if $done (i32.le_u (local.get $n) (local.get $min)))
  #|    (br_if $done (i32.load (i32.add (local.get $p)
  #|      (i32.shl (i32.sub (local.get $n) (i32.const 1)) (i32.const 2)))))
  #|    (local.set $n (i32.sub (local.get $n) (i32.const 1)))
  #|    (br $trim)
  #|  ))
  #|  (local.get $n))

///|
/// Construct the RFC permutation in scratch, avoiding a module data segment.
#hol.wat
extern "wasm" fn cl_order_size(a : Int) -> Int =
  #|(func (param $a i32) (result i32)
  #|  (local $i i32) (local $s i32)
  #|  (i32.store offset=16 (local.get $a) (i32.const 1184016))
  #|  (i32.store offset=20 (local.get $a) (i32.const 101254920))
  #|  (i32.store offset=24 (local.get $a) (i32.const 67831050))
  #|  (i32.store offset=28 (local.get $a) (i32.const 34407180))
  #|  (i32.store offset=32 (local.get $a) (i32.const 983310))
  #|  (local.set $i (i32.const 19))
  #|  (block $done (loop $trim
  #|    (br_if $done (i32.le_u (local.get $i) (i32.const 4)))
  #|    (local.set $s (i32.load8_u offset=15 (i32.add (local.get $a) (local.get $i))))
  #|    (br_if $done (i32.load offset=2816 (i32.add (local.get $a) (i32.shl (local.get $s) (i32.const 2)))))
  #|    (local.set $i (i32.sub (local.get $i) (i32.const 1)))
  #|    (br $trim)
  #|  ))
  #|  (local.get $i))

///|
/// Concatenate the two trimmed alphabets before finding runs. Each record
/// in the tape at +3072 is sym | (extra << 8). The CL histogram starts at +1344.
#hol.wat
extern "wasm" fn rle_encode_lengths(a : Int, nll : Int, nd : Int) -> Int =
  #|(func (param $a i32) (param $nl i32) (param $nd i32) (result i32)
  #|  (local $p i32) (local $n i32) (local $cnt i32) (local $r i32)
  #|  (local $s i32) (local $x i32) (local $prev i32) (local $len i32) (local $f i32)
  #|  (local.set $p (i32.add (local.get $a) (i32.const 6656)))
  #|  (local.set $n (i32.add (local.get $nl) (local.get $nd)))
  #|  (memory.copy (local.get $p) (i32.add (local.get $a) (i32.const 1536))
  #|    (i32.shl (local.get $nl) (i32.const 2)))
  #|  (memory.copy (i32.add (local.get $p) (i32.shl (local.get $nl) (i32.const 2)))
  #|    (i32.add (local.get $a) (i32.const 2688)) (i32.shl (local.get $nd) (i32.const 2)))
  #|  (local.set $prev (i32.const -1))
  #|  (loop $run
  #|    (local.set $len (i32.load (local.get $p)))
  #|    (if (i32.gt_u (local.get $len) (i32.const 15)) (then (return (i32.const 0))))
  #|    (local.set $r (i32.const 1))
  #|    (local.set $s (local.get $len))
  #|    (local.set $x (i32.const 0))
  #|    (if (i32.or (i32.eqz (local.get $len)) (i32.eq (local.get $len) (local.get $prev))) (then
  #|      (block $end (loop $same
  #|        (br_if $end (i32.ge_u (local.get $r) (local.get $n)))
  #|        (br_if $end (i32.ge_u (local.get $r) (select (i32.const 6) (i32.const 138) (local.get $len))))
  #|        (br_if $end (i32.ne (local.get $len)
  #|          (i32.load (i32.add (local.get $p) (i32.shl (local.get $r) (i32.const 2))))))
  #|        (local.set $r (i32.add (local.get $r) (i32.const 1)))
  #|        (br $same)
  #|      ))
  #|      (if (i32.lt_u (local.get $r) (i32.const 3)) (then
  #|        (local.set $r (i32.const 1))
  #|      ) (else
  #|        (local.set $s (select (i32.const 16) (i32.const 17) (local.get $len)))
  #|        (local.set $x (i32.sub (local.get $r) (i32.const 3)))
  #|        (if (i32.ge_u (local.get $r) (i32.const 11)) (then
  #|          (local.set $s (i32.const 18))
  #|          (local.set $x (i32.sub (local.get $r) (i32.const 11)))
  #|        ))
  #|      ))
  #|    ))
  #|    (local.set $f (i32.add (local.get $a) (i32.shl (local.get $s) (i32.const 2))))
  #|    (i32.store offset=1344 (local.get $f) (i32.add (i32.load offset=1344 (local.get $f)) (i32.const 1)))
  #|    (i32.store offset=3072 (i32.add (local.get $a) (i32.shl (local.get $cnt) (i32.const 2)))
  #|      (i32.or (local.get $s) (i32.shl (local.get $x) (i32.const 8))))
  #|    (local.set $prev (local.get $len))
  #|    (local.set $cnt (i32.add (local.get $cnt) (i32.const 1)))
  #|    (local.set $p (i32.add (local.get $p) (i32.shl (local.get $r) (i32.const 2))))
  #|    (local.set $n (i32.sub (local.get $n) (local.get $r)))
  #|    (br_if $run (local.get $n))
  #|  )
  #|  (local.get $cnt))
