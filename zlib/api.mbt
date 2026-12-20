// Public types and kernel status codes for the verified zlib decompressor.
// See zlib/PLAN.md for the full ABI, specification, and milestone roadmap.

///|
/// Workspace reserved by the safe API. The compact fixed decoder requires 16 bytes.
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
/// Typed error surfaced by the safe MoonBit convenience API.
#derive(Eq, Debug)
pub(all) enum DecodeError {
  Invalid
  OutputFull
  UnsupportedDictionary
  WorkspaceTooSmall
}

///|
/// Result of `decode_prefix`: decompressed output bytes and the number of
/// consumed input bytes (including the 4-byte Adler-32 trailer).
#derive(Eq, Debug)
pub(all) struct DecodePrefixResult {
  output : Bytes
  consumed : Int
}
