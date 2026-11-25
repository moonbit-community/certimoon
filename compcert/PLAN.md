# Plan: a vertical slice of CompCert in HOL Light

How the port of [CompCert](https://github.com/AbsInt/CompCert) to HOL Light
(hol-light.mbt) starts: the smallest piece that runs from start to finish,
built so that each hard part of the port is met once.

## Building

A port, from CompCert release **v3.18**, of:

- `lib/` and `common/`: values, the memory model, global environments,
  finite traces and external calls, small-step semantics and simulations,
  linking.
- RTL, with RISC-V's `Op.v`.
- One compiler pass, Renumber, with its proof.

It ends with two results:

- CompCert's own top-level statement for that pass,
  `forward_simulation (RTL.semantics p) (RTL.semantics tp)`.
- The pass extracted to MoonBit and run.

Small-step semantics and simulations come first. Infinite traces and
behaviors (`traceinf`, the `forever*` predicates, Behaviors.v) come after
the slice: Renumber's theorem is a forward simulation and does not need
them, and they are where all of the slice's coinduction is.

The slice meets each hard part once: records that carry proofs, functors,
classical reasoning, the trusted extractor, and the cost of replaying
proofs. It does not depend on the wasm work in this repository.

**Size:** about 34k lines of Coq. About 31k are dual-licensed LGPL; about
3k (Op, Registers, RTL, Renumber and its proof) are INRIA-only.

## Not building

- Float arithmetic. Flocq, `IEEE754_extra` and `Floats.v` add up to about
  30k lines, as much as the rest of the slice (see decision 4).
- Any other pass, the C front end, Clight, the parser, the register
  allocator, Asm.
- Infinite traces and behaviors: `traceinf` and its predicates in
  Events.v, the `forever*` predicates in Smallstep.v, Behaviors.v, and so
  the coinductive-definition tool.
- Other architectures; `Determinism`, `Separation`, `Subtyping`,
  `Unityping`, `Switch`.
- Proof caching, which is a separate project in hol-light.mbt.

## Phases

Each phase can be merged on its own and leaves something usable behind.
Line counts are Coq lines.

| # | Package | Contents | Coq | Usable on its own as |
|---|---|---|---|---|
| 1 | `compcert/common` → `lib` | Coqlib (the parts used), `positive`, Zbits, Integers, Maps, Iteration, Postorder, Intv, BoolEqual, Errors | ~11.1k | a library of machine integers and finite maps |
| 2 | `compcert/common` → `common` | AST, Values, Memdata, Memtype, Memory | ~10.8k | CompCert's memory model in HOL |
| 3 | `compcert/common` → `common` | Globalenvs, Events (finite traces, external calls), Smallstep (transition systems, `star`/`plus`, simulation diagrams), Linking, Builtins0, Builtins | ~7k | the semantics framework: small steps and simulations |
| 4 | `compcert/backend` (INRIA) | RISC-V Archi and Op, Registers, RTL, Renumber, Renumberproof | ~3.0k | the first verified pass |
| 5 | `extract` (BSD-2) and `compcert/backend/extracted` | the HOL → MoonBit extractor MVP, and Renumber extracted with it | none | an executable pass |

```
hol-light kernel ─┬─ compcert/common (LGPL-2.1+)   lib → common
                  │        │
                  │        ▼
                  ├─ compcert/backend (INRIA NC)   Op, RTL, Renumber(proof)
                  │        │ HOL definitions
                  │        ▼
                  └─ extract (BSD-2) ──generates──► compcert/backend/extracted (INRIA NC)
```

There are no cycles: the extractor reads definitions and never proofs.

## Key decisions

1. **Two new workspace modules, split by license.** `compcert/common` is
   `LGPL-2.1-or-later`; `compcert/backend` carries the INRIA Non-Commercial
   License Agreement. Each has its own `moon.mod`, `LICENSE` and
   `CONTRIBUTORS` crediting INRIA and AbsInt, so the split is
   machine-readable. `wasm`, `logic` and `tlsf` stay BSD-2 and untouched.
   CertiMoon is open source and makes no profit, which the INRIA license
   allows for research use. Its derived files must keep the INRIA terms
   (§4), and publications using them cite the CompCert project (§6).
2. **A port you can trace back to the source.** One MoonBit file per `.v`
   file. CompCert's names are kept, with a lowercase module prefix:
   `Int.add` becomes `int_add`, `Mem.load_store_same` becomes
   `mem_load_store_same`. Each file's header comment says where it differs
   from the Coq, as `wasm/reduction.mbt` does for Isabelle, so moving to a
   newer CompCert is a diff.
3. **How Coq's types map into HOL:**

   | Coq | HOL Light |
   |---|---|
   | `Prop`, `bool`, `{P}+{~P}` | `bool` |
   | `Z` | `int` |
   | `nat`, `N` | `num` |
   | `positive` | a datatype with Coq's constructors (`XH`, `XO`, `XI`), so Maps' PTree proofs keep their structural induction; `pos_to_num` relates it to `num` |
   | `Int`, `Int64`, `Ptrofs` | `:(32)word` and `:(64)word` from `library/words` |
   | records that carry proofs (`mem`) | subtypes |
   | `traceinf` | a stream, `:num->event`; `traceinf_sim` becomes equality |
   | functors (`IMap(X)`, `PMap`, `ZMap`) | definitions that take the index injection as an argument |
   | `Axioms.v` (funext, proof irrelevance), `Classical`, `ClassicalEpsilon` | theorems from HOL's three axioms; `check_axioms` still passes |

   For Integers, the rejected alternative was close: a literal port over
   `Z` with a range field is more faithful. Words win because `WORD_RULE`,
   `WORD_BLAST` and `BITBLAST_RULE` automate most of Integers.v's 5k lines.
   Its lemma interface is kept unchanged.
4. **Floats are bit patterns, with opaque arithmetic.** `float` is
   `:(64)word` and `float32` is `:(32)word`, so `to_bits` and `of_bits` are
   the identity, which Memdata needs. Comparisons are defined exactly, so
   the `cmp_swap` and `cmp_ne_eq` lemmas that Values and Op use can be
   proved. Arithmetic and conversions are introduced with `new_constant`,
   which adds no axioms. The proofs then hold for every interpretation of
   the arithmetic, and a later phase can define it on hol-light.mbt's
   `ieee` library without breaking any proof. The extractor maps these
   operations to MoonBit `Double` operations; that mapping is trusted.
5. **Coinduction as a gfp-based tool, after the slice.** `coinductive_def`
   (BSD-2, in this repository, to be upstreamed to hol-light.mbt later)
   defines a predicate as a greatest fixpoint, proves its coinduction rule
   and its cases theorem, and reuses `ind_defs`' monotonicity proofs. It is
   for `forever`, `forever_N`, `forever_plus`, `forever_silent`,
   `forever_reactive`, `traceinf_sim`, and later the mutual big-step
   divergence predicates of ClightBigstep and Cstrategy. It is built in
   parallel but nothing in the slice uses it. The CoFixpoints
   (`traceinf_of_traceinf'`, `build_traceinf'`) are corecursive functions,
   not predicates: with traces as streams they become recursion on the
   stream's index.
6. **Extractor MVP.** It works from defining equations, not from how a
   definition was built, so it does not care that `Postorder` is defined by
   well-founded recursion. It covers `define_type` datatypes, recursive
   functions, `num` and `int` as `BigInt`, words as `UInt` and `UInt64`,
   and `list`, `option` and pairs. The mapping table is the trusted part;
   it stays small and is documented in the package.
7. **The existing machinery is reused:** `logic/defs.mbt`'s `thm`,
   `lemma`, `def` and `record`; the theory listing and its snapshot;
   `check_axioms`; the non-vacuity checks; the `render` review site. The
   review site matters because what has to be trusted is that the
   definitions of RTL and Behaviors are faithful to CompCert; the proofs do
   not need that trust.

## Fragile assumptions

- **Replaying the whole slice (about 30k Coq lines of proofs) on wasm-gc is
  fast enough to iterate on.** If it is not, phases 1–3 still ship as
  libraries, but phase 4 waits for proof caching. One package per phase
  limits how much each phase's tests replay, but without a cache a package
  always replays its dependencies.
- **The slice needs only the bit encoding of floats and float
  comparisons.** If a ported lemma needs an arithmetic fact, stop and define
  that one operation on the `ieee` library rather than adding an axiom.

## Verification

Every phase must pass these:

- `moon check` on the new packages only. Do not run `moon fmt` (see the
  README).
- `ulimit -s 65520 && moon test -p moonbit-community/compcert_common/lib`,
  and the same for each new package.
- The theory listing's snapshot test, and `check_axioms`.
- Every ported lemma keeps its Coq name. Each package keeps a list of the
  Coq lemmas it does not port, with the reason.
- Integers edge cases, run with `compute` and checked against CompCert's
  values: `divs min_signed (-1)`, shifts by 32 or more, `Ptrofs` with
  `ptr64` true.
- Phase 3: the simulation diagrams (`forward_simulation_step`,
  `forward_simulation_star`, `forward_simulation_plus`, `..._opt`) are each
  used once on a toy pair of transition systems.
- Phase 4: `transf_program_correct`. Non-vacuity: instantiate it on a
  concrete RTL program with a loop and a call.
- Phase 5: a differential test on about 10 RTL functions, covering an empty
  function, straight-line code, a loop and unreachable nodes. The extracted
  `transf_function`'s output must equal the result of HOL `compute`.
- Each phase reports its load time and its ratio of HOL lines to Coq lines.
  Together they give a measured estimate for the full port.

## Scope and rollback

- About 30 or more new files across two modules, plus the extractor
  package. Nothing in `wasm`, `logic` or `tlsf` changes. Rolling back means
  deleting the new directories and their `moon.work` entries.
- No credentials or services are needed beyond read access to
  `AbsInt/CompCert` on GitHub.
- `moon.mod`'s description and the top-level PLAN.md say CertiMoon is about
  WebAssembly. Phase 1 updates the description to the wider scope; the
  top-level PLAN.md stays the plan for the wasm logic.

## Deferred

- **Infinite traces and behaviors:** after the slice, on the coinduction
  tool: `traceinf`, the `forever*` predicates, Behaviors.v and its
  `forward_simulation_behavior_improves`.
- **Float arithmetic:** decided after the slice: port Flocq, or bridge
  `Floats.v` to the `ieee` library.
- **Proof caching:** a separate project in hol-light.mbt.
- **The `monadInv` tactic:** Renumber does not use the error monad, so it
  waits for the first pass that does.
