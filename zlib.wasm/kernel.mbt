///|
/// Wasm-only entry for the binary verification root.
#cfg(target="wasm")
pub using @kernel {zlib_inflate}

///|
/// Decode with the RFC 1950 dictionary policy. has_dict == 0 requests
/// discovery. A supplied empty dictionary has identifier 1.
#cfg(target="wasm")
pub using @kernel {inflate_into_dict, zlib_inflate_dict}
