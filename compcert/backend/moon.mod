name = "moonbit-community/compcert_backend"

version = "0.1.0"

import {
  "moonbitlang/hol_light@0.1.0",
  "moonbitlang/hol_light_library@0.1.0",
  "moonbitlang/hol_light_theories@0.1.0",
  "moonbit-community/certimoon@0.1.0",
  "moonbit-community/compcert_common@0.1.0",
}

readme = "../PLAN.md"

repository = "https://github.com/moonbit-community/certimoon"

license = "LicenseRef-INRIA-CompCert-Non-Commercial"

keywords = [ "theorem-prover", "hol", "verification", "compcert", "moonbit" ]

preferred_target = "wasm-gc"

description = "The CompCert RISC-V and RTL backend port to HOL Light in MoonBit"
