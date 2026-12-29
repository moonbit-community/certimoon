name = "moonbit-community/certimoon"

version = "0.1.0"

import {
  "moonbitlang/hol_light@0.1.0",
  "moonbitlang/hol_light_library@0.1.0",
  "moonbitlang/hol_light_solvers@0.1.0",
  "moonbitlang/hol_light_theories@0.1.0",
  "moonbit-community/zlib.wasm@0.1.0",
}

readme = "README.md"

repository = "https://github.com/moonbit-community/certimoon"

license = "BSD-2-Clause"

keywords = [ "theorem-prover", "hol", "verification", "moonbit", "webassembly", "wasm" ]

preferred_target = "wasm-gc"

description = "Verifying compiled MoonBit programs through WebAssembly and porting CompCert's compiler proofs to HOL Light in MoonBit"
