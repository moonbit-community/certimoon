///|
/// Binary search in a sorted `FixedArray[UInt]`.
/// Returns an index `i` with `xs[i] == target`, or `-1` if `target` is absent.
#export_name("binary_search")
pub fn binary_search(xs : FixedArray[UInt], target : UInt) -> Int {
  let mut lo = 0
  let mut hi = xs.length()
  while lo < hi {
    let mid = lo + ((hi - lo) >> 1)
    let v = xs[mid]
    if v == target {
      return mid
    } else if v < target {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  -1
}
