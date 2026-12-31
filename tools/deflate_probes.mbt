// White-box exports compiled only in a temporary copy of raw/deflate.
// Keep the production package and the public ABI under test unchanged.

///|
#export_name("build")
pub fn probe_build(freq : Int, lens : Int, n : Int, depth : Int, q : Int) -> Int {
  build_huffman_lengths(freq, lens, n, depth, q)
}

///|
#export_name("rle")
pub fn probe_rle(a : Int, nl : Int, nd : Int) -> Int {
  rle_encode_lengths(a, nl, nd)
}

///|
#export_name("assign")
pub fn probe_assign(lens : Int, n : Int, depth : Int, empty : Int, counts : Int) -> Int {
  validate_and_assign_codes(lens, n, depth, empty, counts)
}

///|
#export_name("order")
pub fn probe_order(a : Int) -> Int {
  cl_order_size(a)
}

///|
#export_name("header")
pub fn probe_header(a : Int, nl : Int, nd : Int, nc : Int) -> Int {
  prepare_header(a, nl, nd, nc)
}

///|
#export_name("runs")
pub fn probe_runs(a : Int, nl : Int, nd : Int, nc : Int, nr : Int) -> Int {
  validate_runs(a, nl, nd, nc, nr)
}

///|
#export_name("price")
pub fn probe_price(
  w : Int, count : Int, n : Int, nl : Int, nd : Int, header : Int, last : Int,
) -> Int {
  price_dynamic(w, count, n, nl, nd, header, last)
}

///|
#export_name("scan")
#borrow(work)
pub fn probe_scan(
  hist : Int, hn : Int, src : Int, n : Int, work : FixedArray[Byte],
) -> Int {
  standard_scan(hist, hn, src, n, work)
}

///|
#export_name("propose")
pub fn probe_propose(
  w : Int, count : Int, n : Int, dst : Int, cap : Int, last : Int,
) -> Int {
  try_dynamic(w, count, n, dst, cap, last)
}

///|
#export_name("basic")
#borrow(work)
pub fn probe_basic(
  hist : Int, count : Int, src : Int, n : Int, dst : Int, cap : Int,
  mode : Int, last : Int, work : FixedArray[Byte],
) -> Int {
  basic_block(hist, count, src, n, dst, cap, mode, last, work)
}
