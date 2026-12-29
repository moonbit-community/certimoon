///|
/// Scratch and metadata bytes required by either decoder.
pub const WORKSPACE_BYTES : Int = 4096

///|
/// Bytes in the reusable slice-by-eight IEEE CRC-32 table.
pub const TABLE_BYTES : Int = 8192

///|
pub const STATUS_INVALID : Int = -1

///|
pub const STATUS_OUTPUT_FULL : Int = -2

///|
pub const STATUS_WORKSPACE_TOO_SMALL : Int = -4

///|
pub const STATUS_CHECKSUM_MISMATCH : Int = -7

///|
#derive(Eq, Debug)
pub(all) enum DecodeError {
  Invalid
  OutputFull
  WorkspaceTooSmall
  ChecksumMismatch
}

///|
#derive(Eq, Debug)
pub(all) struct DecodePrefixResult {
  output : Bytes
  consumed : Int
}
