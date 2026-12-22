// Raw RFC 1951 DEFLATE, without a wrapper or checksum.

///|
/// Minimum workspace for the kernel, including canonical Huffman tables.
pub const WORKSPACE_BYTES : Int = 4096

///|
/// Negative status codes returned by the low-level `flate_inflate` Wasm kernel.
/// Any nonnegative return value `n >= 0` indicates success with `n` output bytes.
pub const STATUS_INVALID : Int = -1

///|
pub const STATUS_OUTPUT_FULL : Int = -2

///|
pub const STATUS_WORKSPACE_TOO_SMALL : Int = -4

///|
/// Typed error surfaced by the safe MoonBit convenience API.
#derive(Eq, Debug)
pub(all) enum DecodeError {
  Invalid
  OutputFull
  WorkspaceTooSmall
}

///|
/// Result of `decode_prefix`: decompressed output bytes and the number of
/// consumed input bytes (rounded up to the next byte boundary).
#derive(Eq, Debug)
pub(all) struct DecodePrefixResult {
  output : Bytes
  consumed : Int
}
