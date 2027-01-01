///|
/// The input weights are at most 32768. After fifteen rescalings every
/// active weight is one. The extra bounded attempt also covers a dummy CL
/// leaf. A zero result rejects the proposal and selects the usual fallback.
fn build_huffman_lengths(
  freq : Int, lens : Int, n : Int, depth : Int, q : Int,
) -> Int {
  let mut attempt = 0
  for ;; {
    let leaves = sort_leaves(freq, n, q, attempt)
    if leaves < 4 || leaves > 4 * n { return 0 }
    if depth == 7 && leaves == 4 {
      if add_cl_leaf(q, freq) == 0 { return 0 }
    } else if merge_queues(q, leaves, lens, n) <= depth {
      return 1
    }
    attempt += 1
    if attempt == 17 { return 0 }
  }
}

///|
/// The candidate is private until all three trees, the RLE expansion and
/// token coverage have been checked. Zero means use the M16 decision.
/// Every dynamic block has a positive byte charge, even with a carry.
fn try_dynamic(
  w : Int, count : Int, n : Int, dst : Int, cap : Int, last : Int,
) -> Int {
  let a = w + 327744
  let q = a + 8192
  let ll = a + 1536
  let dist = a + 2688
  let cl = a + 2816
  if count_symbols(w + 64, count, a) == 0 { return 0 }
  if build_huffman_lengths(a + 64, ll, 286, 15, q) == 0 { return 0 }
  if build_huffman_lengths(a + 1216, dist, 30, 15, q) == 0 { return 0 }
  let nl = trim_lengths(ll, 286, 257)
  let nd = trim_lengths(dist, 30, 1)
  if nl < 257 || nl > 286 || nd < 1 || nd > 30 { return 0 }
  let nr = rle_encode_lengths(a, nl, nd)
  if nr < 1 || nr > nl + nd { return 0 }
  if build_huffman_lengths(a + 1344, cl, 19, 7, q) == 0 { return 0 }
  let nc = cl_order_size(a)
  if nc < 4 || nc > 19 { return 0 }
  let counts = a + 6144
  if validate_and_assign_codes(cl, 19, 7, 0, counts) == 0 { return 0 }
  if validate_and_assign_codes(ll, nl, 15, 0, counts) == 0 { return 0 }
  if validate_and_assign_codes(dist, nd, 15, 1, counts) == 0 { return 0 }
  if prepare_header(a, nl, nd, nc) == 0 { return 0 }
  let runs = validate_runs(a, nl, nd, nc, nr)
  if runs == 0 { return 0 }
  let size = price_dynamic(w, count, n, nl, nd, 17 + 3 * nc + runs, last)
  if size == 0 { return 0 }
  if size > cap { return -2 }
  emit_dynamic_block(w, count, n, 1 + nc + nr, dst, size, last)
}

///|
/// A rejected proposal leaves the tape and fixed price intact. The
/// fixed/stored transaction uses the count directly, with no second scan.
#borrow(work)
fn encode_block(
  hist_ptr : Int, hist_len : Int, block_ptr : Int, block_len : Int,
  dst_ptr : Int, dst_cap : Int, mode : Int, last : Int, work : FixedArray[Byte],
) -> Int {
  if mode == 2 {
    let count = standard_scan(hist_ptr, hist_len, block_ptr, block_len, work)
    let size = try_dynamic(output_ptr(work), count, block_len, dst_ptr, dst_cap, last)
    if size != 0 { return size }
    return basic_block(hist_ptr, count, block_ptr, block_len, dst_ptr, dst_cap, 2, last, work)
  }
  basic_block(hist_ptr, hist_len, block_ptr, block_len, dst_ptr, dst_cap, mode, last, work)
}

///|
/// Only the WAT leaves may access this interior pointer. It has no object
/// header. Consume the temporary view explicitly without a reference-count
/// operation, after the borrowed call has returned.
fn work_view(ptr : Int) -> FixedArray[Byte] = "%identity"

///|
#hol.wat
#owned(view)
extern "wasm" fn end_view(view : FixedArray[Byte], result : Int) -> Int =
  #|(func (param i32 i32) (result i32) local.get 1)

///|
pub fn encode_block_raw(
  hist_ptr : Int, hist_len : Int, block_ptr : Int, block_len : Int,
  dst_ptr : Int, dst_cap : Int, mode : Int, last : Int, work_ptr : Int,
) -> Int {
  let work = work_view(work_ptr)
  let result = encode_block(hist_ptr, hist_len, block_ptr, block_len, dst_ptr,
    dst_cap, mode, last, work)
  end_view(work, result)
}
