///|
/// Length headers precede the payload on linear Wasm. Reject before the
/// first store, including when both the size and format are invalid.
/// Format 0 = Raw (phase 1), 1 = Zlib (phase 12, adler=1), 2 = Gzip (phase 15).
#hol.wat
#borrow(state)
pub extern "wasm" fn inflate_init(
  state : FixedArray[Byte],
  format : Int32,
) -> Int32 =
  #|(func (param i32 i32) (result i32)
  #|  (if (result i32)
  #|    (i32.lt_u (i32.load (i32.sub (local.get 0) (i32.const 4))) (i32.const 40960))
  #|    (then (i32.const -8))
  #|    (else
  #|      (if (result i32) (i32.gt_u (local.get 1) (i32.const 2))
  #|        (then (i32.const -1))
  #|        (else
  #|          (memory.fill (local.get 0) (i32.const 0) (i32.const 256))
  #|          (i32.store offset=24 (local.get 0) (local.get 1))
  #|          (i32.store8 offset=45 (local.get 0) (i32.const 128))
  #|          (if (i32.eqz (local.get 1))
  #|            (then (i32.store8 offset=12 (local.get 0) (i32.const 1)))
  #|            (else
  #|              (if (i32.eq (local.get 1) (i32.const 1))
  #|                (then
  #|                  (i32.store8 offset=12 (local.get 0) (i32.const 12))
  #|                  (i32.store8 offset=36 (local.get 0) (i32.const 1)))
  #|                (else
  #|                  (i32.store8 offset=12 (local.get 0) (i32.const 15))))))
  #|          (i32.const 0))))))

///|
#hol.wat
#borrow(state)
pub extern "wasm" fn read(state : FixedArray[Byte], off : Int32) -> Int32 =
  #|(func (param i32 i32) (result i32)
  #|  (i32.load (i32.add (local.get 0) (local.get 1))))

///|
#hol.wat
#borrow(state)
extern "wasm" fn put(
  state : FixedArray[Byte],
  off : Int32,
  value : Int32,
) -> Unit =
  #|(func (param i32 i32 i32)
  #|  (i32.store (i32.add (local.get 0) (local.get 1)) (local.get 2)))

///|
#hol.wat
#borrow(state)
extern "wasm" fn width(state : FixedArray[Byte], off : Int32) -> Int32 =
  #|(func (param i32 i32) (result i32)
  #|  (i32.load8_u (i32.add (local.get 0) (local.get 1))))

///|
#hol.wat
#borrow(src)
extern "wasm" fn byte_at(src : Bytes, off : Int32) -> Int32 =
  #|(func (param i32 i32) (result i32)
  #|  (i32.load8_u (i32.add (local.get 0) (local.get 1))))

///|
/// Borrow a mutable output buffer as bytes for read-only checksum updates.
fn payload(buf : FixedArray[Byte]) -> Bytes = "%identity"

///|
/// Return the offset k <= len of the first zero byte in src[off..off+len),
/// or len if none is present.
#hol.wat
#borrow(src)
extern "wasm" fn scan_nul(src : Bytes, off : Int32, len : Int32) -> Int32 =
  #|(func (param i32 i32 i32) (result i32)
  #|  (local i32)
  #|  (local.set 0 (i32.add (local.get 0) (local.get 1)))
  #|  (block
  #|    (loop
  #|      (br_if 1 (i32.ge_u (local.get 3) (local.get 2)))
  #|      (br_if 1 (i32.eqz (i32.load8_u (i32.add (local.get 0) (local.get 3)))))
  #|      (local.set 3 (i32.add (local.get 3) (i32.const 1)))
  #|      (br 0)))
  #|  (local.get 3))

///|
#hol.wat
#borrow(state)
extern "wasm" fn fill(
  state : FixedArray[Byte],
  off : Int32,
  v : Int32,
  n : Int32,
) -> Unit =
  #|(func (param i32 i32 i32 i32)
  #|  (memory.fill (i32.add (local.get 0) (local.get 1)) (local.get 2) (local.get 3)))

///|
#hol.wat
#borrow(dst, src)
extern "wasm" fn copy(
  dst : FixedArray[Byte],
  off : Int32,
  src : Bytes,
  start : Int32,
  n : Int32,
) -> Unit =
  #|(func (param i32 i32 i32 i32 i32)
  #|  (memory.copy (i32.add (local.get 0) (local.get 1))
  #|               (i32.add (local.get 2) (local.get 3)) (local.get 4)))

///|
/// A match reads the ring after each preceding write, even when the read
/// and write heads coincide (distance 32768). Distance zero emits a literal.
/// The caller limits n to the space remaining in the destination slice.
#hol.wat
#borrow(state, dst)
extern "wasm" fn emit(
  state : FixedArray[Byte],
  dst : FixedArray[Byte],
  off : Int32,
  pos : Int32,
  distance : Int32,
  literal : Int32,
  n : Int32,
) -> Unit =
  #|(func (param i32 i32 i32 i32 i32 i32 i32)
  #|  (local.set 0 (i32.add (local.get 0) (i32.const 8192)))
  #|  (local.set 1 (i32.add (local.get 1) (local.get 2)))
  #|  (loop
  #|    (if (local.get 4) (then
  #|      (local.set 5 (i32.load8_u (i32.add (local.get 0)
  #|        (i32.and (i32.sub (local.get 3) (local.get 4)) (i32.const 32767)))))))
  #|    (i32.store8 (local.get 1) (local.get 5))
  #|    (i32.store8 (i32.add (local.get 0) (local.get 3)) (local.get 5))
  #|    (local.set 3 (i32.and (i32.add (local.get 3) (i32.const 1)) (i32.const 32767)))
  #|    (local.set 1 (i32.add (local.get 1) (i32.const 1)))
  #|    (br_if 0 (local.tee 6 (i32.sub (local.get 6) (i32.const 1))))))
