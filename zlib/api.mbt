// Public types and kernel status codes for the verified zlib decompressor.
// See zlib/PLAN.md for the full ABI, specification, and milestone roadmap.

///|
/// Minimum workspace for the kernel, including canonical Huffman tables.
pub const WORKSPACE_BYTES : Int = 4096

///|
/// Negative status codes returned by the low-level `zlib_inflate` Wasm kernel.
/// Any nonnegative return value `n >= 0` indicates success with `n` output bytes.
pub const STATUS_INVALID : Int = -1

///|
pub const STATUS_OUTPUT_FULL : Int = -2

///|
pub const STATUS_UNSUPPORTED_DICTIONARY : Int = -3

///|
pub const STATUS_WORKSPACE_TOO_SMALL : Int = -4

///|
pub const STATUS_NEED_DICTIONARY : Int = -5

///|
pub const STATUS_WRONG_DICTIONARY : Int = -6

///|
pub const STATUS_CHECKSUM_MISMATCH : Int = -7

///|
/// Typed error surfaced by the safe MoonBit convenience API.
#derive(Eq, Debug)
pub(all) enum DecodeError {
  Invalid
  OutputFull
  UnsupportedDictionary
  WorkspaceTooSmall
  NeedDictionary(UInt)
  WrongDictionary(UInt)
  ChecksumMismatch
}

///|
/// Result of `decode_prefix`: decompressed output bytes and the number of
/// consumed input bytes (including the 4-byte Adler-32 trailer).
#derive(Eq, Debug)
pub(all) struct DecodePrefixResult {
  output : Bytes
  consumed : Int
}
