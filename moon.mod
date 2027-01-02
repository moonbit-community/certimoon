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

rule(
  name: "lift_spec",
  command: "root=$PWD; set --; for f in $input; do set -- \"$@\" \"$root/$f\"; done; moon -C ../hol-light.mbt run tools/lift -- --mode certimoon --private --prefix \"\" --source-root \"$root\" -o \"$root/$output\" \"$@\"",
)

rule(
  name: "lift_wat",
  command: "root=$PWD; set --; for f in $input; do set -- \"$@\" \"$root/$f\"; done; moon -C tools/lift_wat run . -- --private --source-root \"$root\" -o \"$root/$output\" \"$@\"",
)
