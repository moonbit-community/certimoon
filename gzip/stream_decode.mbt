///|
/// Includes the history ring and all scratch space for a gzip member.
pub const STREAM_DECODE_STATE_BYTES : Int32 = 40960

///|
#derive(Eq, Debug)
pub(all) enum StreamDecodeError {
  Invalid
  StateTooSmall
  WorkspaceTooSmall
  ChecksumMismatch
}

///|
/// A decoder for RFC 1952 gzip streams. Low-level `step` decodes one member
/// and stops at the exact end of its 8-byte trailer (call `reset` to start
/// the next concatenated member). High-level `push`/`finish` automatically
/// decode concatenated members when `concatenated=true` (default).
#cfg(target="wasm")
struct IncrementalDecoder {
  state : FixedArray[Byte]
  table : FixedArray[Byte]
  concatenated : Bool
}

///|
/// Start a gzip streaming decoder. The optional CRC-32 table can be reused
/// across decoders and members.
#cfg(target="wasm")
pub fn IncrementalDecoder::new(
  table? : @crc32.Table,
  concatenated~ : Bool = true,
) -> IncrementalDecoder {
  let state = FixedArray::make(STREAM_DECODE_STATE_BYTES, b'\x00')
  guard @decoder.inflate_init(state, 2) == 0 else {
    abort("invalid gzip decoder configuration")
  }
  {
    state,
    table: (match table {
      Some(t) => t
      None => @crc32.Table::new()
    }).borrow_bytes(),
    concatenated,
  }
}

///|
/// Reinitialize the member state for the next concatenated gzip member,
/// reusing the existing 40 KiB state buffer and 8 KiB CRC-32 table.
#cfg(target="wasm")
pub fn IncrementalDecoder::reset(self : IncrementalDecoder) -> Unit {
  guard @decoder.inflate_init(self.state, 2) == 0 else {
    abort("invalid gzip decoder configuration")
  }
}

///|
#cfg(target="wasm")
fn decode_error_of_code(code : Int32) -> StreamDecodeError {
  match code {
    -4 => WorkspaceTooSmall
    -7 => ChecksumMismatch
    -8 => StateTooSmall
    _ => Invalid
  }
}

///|
/// Advance one gzip member using caller-provided slices. On NeedOutput,
/// advance by consumed and resubmit the suffix. Done stops at the exact end
/// of the 8-byte CRC32+ISIZE trailer with zero over-consumption.
#cfg(target="wasm")
pub fn IncrementalDecoder::step(
  self : IncrementalDecoder,
  src : Bytes,
  src_off : Int32,
  src_len : Int32,
  dst : FixedArray[Byte],
  dst_off : Int32,
  dst_cap : Int32,
  eof~ : Bool = false,
) -> Result[StreamProgress, StreamDecodeError] {
  @flate.stream_decode_step_with(
    self.state,
    src,
    src_off,
    src_len,
    dst,
    dst_off,
    dst_cap,
    None,
    self.table,
    eof,
    decode_error_of_code,
  )
}

///|
/// Collect newly decoded bytes from a chunk. When `concatenated=true`,
/// automatically resets after each completed member if more input arrives;
/// at EOF, stops cleanly after at least one complete member with zero unread
/// bytes.
#cfg(target="wasm")
pub fn IncrementalDecoder::push(
  self : IncrementalDecoder,
  chunk : Bytes,
  eof~ : Bool = false,
) -> Result[Bytes, StreamDecodeError] {
  if self.concatenated &&
    @decoder.read(self.state, 12) == 10 &&
    chunk.length() > 0 {
    self.reset()
  }
  @flate.stream_decode_collect_with(
    chunk,
    (off, len, dst) => self.step(chunk, off, len, dst, 0, dst.length(), eof~),
    on_done=i => {
      if self.concatenated && i < chunk.length() {
        self.reset()
        true
      } else {
        false
      }
    },
  )
}

///|
/// Signal end of input. Requires at least one complete member and no
/// trailing truncated member when `concatenated=true`.
#cfg(target="wasm")
pub fn IncrementalDecoder::finish(
  self : IncrementalDecoder,
) -> Result[Bytes, StreamDecodeError] {
  self.push(b"", eof=true)
}
