name = "moonbit-community/compcert_common"

version = "0.1.0"

import {
  "bobzhang/hol_light@0.1.0",
  "moonbit-community/certimoon@0.1.0",
}

readme = "../PLAN.md"

repository = "https://github.com/moonbit-community/certimoon"

license = "LGPL-2.1-or-later"

keywords = [ "theorem-prover", "hol", "verification", "compcert", "moonbit" ]

preferred_target = "wasm-gc"

description = "CompCert's lib/ and common/ (the LGPL part), ported to HOL Light in bobzhang/hol_light"
