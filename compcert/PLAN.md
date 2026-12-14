# Porting CompCert to HOL Light

The [prioritized roadmap](#prioritized-roadmap) sets the order of work.
[Status](#status) records what is verified, [Phase 9](#phase-9-the-passes)
tracks individual passes, and [Contributing](#contributing) explains how
to port and check a proof.

## Prioritized roadmap

**Current goal — connect Clight's two function entry conventions.**
The smaller compiler now has a [forward simulation from Clight `semantics2`
to RV64 Asm](backend/compiler_asm.mbt). It starts after SimplLocals and
passes RTLgen's output directly to Allocation. The [next task](#simpllocals-tasks)
is to implement SimplLocals. It moves eligible locals into temporaries
and rewrites functions so their parameters arrive in temporaries
as required by `semantics2`.

| Priority | Work | What the kernel should establish |
|---|---|---|
| 1 | **Selection** · Cminor → CminorSel | Done. The kernel checks [`selection_transf_program_correct`](backend/selection_simulation.mbt) for every successful RV64 translation. |
| 2 | **RTLgen** · CminorSel → RTL | Done. The kernel checks [RTLgen](backend/rtlgen_simulation.mbt) and the composed Clight → RTL simulation. The [two-function example](backend/compiler_rtlgen_test.mbt) includes all 15 runtime declarations and checks both RTL graphs. |
| 3 | **Allocation** · RTL → LTL | Done. The [Allocation proof](backend/allocation_simulation.mbt) covers every accepted allocation. The [composed proof](backend/compiler_linear.mbt) reaches Linear via Tunneling, Linearize, CleanupLabels and optional Debugvar. |
| 4 | **Stacking and Asmgen** · Linear → Mach → RV64 Asm | Done. The [composed proof](backend/compiler_asm.mbt) reaches RV64 Asm from Clight `semantics2`. It uses the same relocation function for Selection and Asmgen. |
| 5 | **SimplLocals and SimplExpr** · CompCert C → Clight | Connect the two Clight entry conventions with SimplLocals, then prepend SimplExpr from Cstrategy. Prove the composed translation through Asm for this subset of passes. |
| 6 | **RTL optimizations** · Inlining, Constprop, CSE and Deadcode | Prove the four passes and integrate them with Tailcall, Renumber and Unusedglob in upstream order, including the second Renumber when constant propagation runs. |
| 7 | **Whole-compiler correctness and extraction** | Finish the C strategy and backward simulation proofs, observable behaviors and linking. Prove semantic preservation for the full driver and separate compilation. Extract the pipeline to MoonBit and compare it with HOL computations. |

Priorities describe the order of implementation. The first compiler can
feed RTLgen's output directly to Allocation. In the
[v3.18 driver](https://github.com/AbsInt/CompCert/blob/v3.18/driver/Compiler.v#L120-L167),
Inlining runs unconditionally. Skipping it defines a smaller compiler.
Keep that distinction explicit until the driver follows the upstream
pass order and option flags.

Work on the first unfinished priority and its prerequisites. Record each
verified step in [Phase 9](#phase-9-the-passes) and apply the existing
[verification checks](#verification). Update the current goal when the
composed proof reaches the next milestone.

## Initial vertical slice

The initial port covers these parts of [CompCert v3.18](https://github.com/AbsInt/CompCert/tree/v3.18).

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

**After the slice: every IR, then the passes.** Phases 6–8 port the
syntax and semantics of each of CompCert's languages between C and RISC-V
assembly: LTL, Linear, Mach and Asm; Cminor, CminorSel and Csharpminor;
CompCert C and Clight. These language definitions cover about 12.5k Coq
lines without the coinductive parts (decision 8). The roadmap orders the
passes that connect them.

### Outside the initial slice

- Float arithmetic. Flocq, `IEEE754_extra` and `Floats.v` add up to about
  30k lines, as much as the rest of the slice (see decision 4).
- Any other pass before phases 6–8 are done; the parser; the
  architectures other than RISC-V.
- Infinite traces and behaviors: `traceinf` and its predicates in
  Events.v, the `forever*` predicates in Smallstep.v, Behaviors.v, and the
  coinductive parts of the IRs (see [Deferred](#deferred)).
- `Determinism` and `Subtyping`.

## Status

As of 2026-12-14, fourteen of the 20 distinct passes in CompCert v3.18 have
forward simulation proofs. Task 9.49 composes the smaller compiler
from Clight `semantics2` to RV64 Asm. The next pass is SimplLocals,
which connects Clight `semantics1` to `semantics2`.
The kernel verified 6,812 declarations with three HOL axioms and zero
trusted interfaces. All 43 common and 187 backend tests passed.
[Tracking issue](https://github.com/moonbit-community/certimoon/issues/1).

### Initial slice results

| # | Package | State |
|---|---|---|
| 1 | `compcert/common` → `lib` | **Done** for what the slice uses. PTree is also extracted to MoonBit and run (`lib/ptree_extract_test.mbt`). |
| 2 | `compcert/common` → `common` | The RV64 memory model includes typed and byte reads and writes, allocation, permissions, extensions, injections and `unchanged_on`. |
| 3 | `compcert/common` → `common` | Builtins, linking, global environments, external-call dispatch and finite forward simulations are ported. The four diagram tests exercise observable events and silent steps. |
| 4 | `compcert/backend` (INRIA) | RTL has all 13 transition rules. The kernel proves `renumber_transf_program_correct`. A closed program with two functions exercises a call, a loop back edge and the top-level theorem. |
| 5 | `extract` and `compcert/backend/extracted` | The extracted whole-program `renumber_transf_program` builds in the INRIA-licensed backend. The regeneration test checks the emitted source. Ten complete RTL functions agree with HOL computation. |

At the end of phase 5, the wasm-gc verifier replayed 2,149 declarations
with the three approved HOL axioms. All 1,347 individual lemma checks and all 16 package tests
passed. All 111 names
referenced directly as `Mem.*` by Globalenvs, Events, RTL and RISC-V Op
were accounted for in phase 5. Nine closed computations cover signed
division overflow, shift counts at the word boundary and RV64 pointer
wraparound.
The phase 3 fixtures exercise lockstep, multiple target steps and a
decreasing source measure for silent steps.

| Phase | HOL port lines | Upstream Coq lines | Ratio | Incremental load |
|---|---:|---:|---:|---:|
| 1 | 4,676 | 12,588 | 0.37 | 96.2 s |
| 2 | 7,109 | 10,650 | 0.67 | 21.7 s |
| 3 | 3,272 | 7,577 | 0.43 | 13.9 s |
| 4 | 2,134 | 2,444 | 0.87 | 21.5 s |

This measurement counts physical lines in the corresponding v3.18 source
files, including comments and the portions outside the slice. The HOL
column counts the port and its proof helpers. Test fixtures, package
initialization, registration helpers and the Coq standard-library bridge
are excluded. The phase 1 time includes HOL library initialization.
Phase 5 adds a 220-line extraction recipe. Once the theory had loaded,
deriving its executable equations and generating 814 lines of MoonBit
took 0.26 s. This phase adds no corresponding Coq source.

### Files

Every MoonBit file starts with a header that lists where it differs from
Coq and what it does not port, with the reason. The table summarizes
them; the headers are authoritative.

| Coq file (v3.18) | Lines | MoonBit file | State |
|---|---|---|---|
| Coq's standard library (`positive`, `Z.pos`, ...) | | `lib/coqstd.mbt` | what CompCert uses |
| `lib/Coqlib.v` | 1426 | `lib/coqlib.mbt`, `coqlib_lists.mbt`, `coqlib_z.mbt` | what the slice uses; the lists header names what is not yet ported |
| `lib/Zbits.v` | 1187 | `lib/zbits*.mbt` | Congruence, extension, set-bit decomposition and power-of-two recognition. |
| `lib/Integers.v` | 5012 | `lib/integers*.mbt` | Machine integers, bitfield identities, set-bit enumeration and the power-of-two laws for multiplication, division and remainder. |
| `lib/Maps.v` | 2023 | `lib/maps*.mbt` | PTree, its elements/lookup correspondence, extensionality and traversal under value maps, PMap, IMap, ZIndexed, ZMap and `of_list_related` |
| Coq's `FSetAVL.Make(OrderedPositive)` | | `lib/pset.mbt` | Positive sets and the specification lemmas used by CleanupLabels, Unusedglob and Linearize |
| `lib/Iteration.v` | 466 | `lib/iteration.mbt` | WfIter and PrimIter; GenIter and CountedLoop are not ported |
| `lib/Lattice.v` | 878 | `lib/lattice.mbt` | Semilattice signatures and the Boolean instance. Other lattices wait for the analyses. |
| `lib/Heaps.v` | 573 | `lib/heaps.mbt` | Positive splay heaps, with the binary-search-tree subtype and its operations. |
| `lib/UnionFind.v` | 715 | `lib/unionfind.mbt` | Persistent union-find, path compression, the `MAP` and `UNIONFIND` predicates, and the PTree instance. |
| `lib/Postorder.v` | 352 | `lib/postorder*.mbt` | Postorder traversal, well-founded iteration, permutation of sorted successors, and correctness on reachable nodes |
| `lib/Intv.v` | 274 | `lib/intv.mbt` | done, without `elements` and the section FORALL |
| `lib/BoolEqual.v` | 183 | `lib/boolequal.mbt` | not ported, on purpose (the header says why) |
| `lib/Floats.v` | 1464 | `lib/floats.mbt` | Bit encoding, comparisons and conversion of signed integer zero to positive zero at both widths. Arithmetic remains opaque (decision 4). |
| `common/Errors.v` | 201 | `lib/errors.mbt` | done |
| `riscV/Archi.v` | 73 | `common/archi.mbt` | what common/ uses; `ptr64` is true |
| `common/AST.v` | 799 | `common/ast.mbt` | types, signatures, chunks, init data, programs, transformations, external functions |
| `common/Values.v` | 2729 | `common/values.mbt` | operations, lessdef, injections and the scalar and pointer comparison laws needed by Op |
| `common/Memdata.v` | 1139 | `common/memdata.mbt` | encoding, decoding, injection and shape lemmas for RV64 |
| `common/Memtype.v` | 1245 | `common/memtype.mbt` | permissions; the module type `MEM` is restated by Memory |
| `common/Memory.v` | 4665 | `common/memory.mbt` | memory operations, permissions, generic and full injections, extensions, translated pointers and `unchanged_on`. Companion files are named `memory_*.mbt` |
| `common/Builtins0.v`, `common/Builtins.v`, `riscV/Builtins1.v` | 711 | `common/builtins*.mbt` | All 27 standard constructors and 32 name/signature entries, with result typing and injection laws |
| `common/Linking.v` | 936 | `common/linking*.mbt` | Linkers, program matching, total and partial transformations |
| `common/Globalenvs.v` | 1929 | `common/globalenvs*.mbt` | Environments and their invariants, symbol and definition lookup, initial-memory contents, permissions, injections and existence, and transformation lemmas |
| `common/Events.v` | 1816 | `common/events*.mbt` | Finite traces, observable event values, builtin arguments and external calls. The contract covers result typing, symbols, memory, trace length, receptiveness and determinism |
| `common/Separation.v` | 929 | `common/separation*.mbt` | Memory assertions, disjoint ranges, typed contents, and preservation under parallel loads, stores, allocation, freeing and external calls. |
| `common/Smallstep.v` | 2185 | `common/smallstep*.mbt` | Finite star/plus closures, bounded silent execution (`eventually`), forward simulations with well-founded stuttering and arbitrary index types, and `smallstep_compose_forward_simulations`. |
| `common/Switch.v` | 350 | `common/switch*.mbt` | Switch tables, targets, comparison trees, jump tables and validation through `switch_validate_switch_correct`. |
| `common/Unityping.v` | 438 | `common/unityping*.mbt` | Polymorphic type constraint solver with proofs of termination, soundness and completeness. |
| `backend/Cminor.v` | 1250 | `cminor/cminor*.mbt` | Small-step syntax and semantics, receptiveness, determinacy and outcomes through line 709. |
| `cfrontend/Ctypes.v` | 2016 | `cfrontend/ctypes*.mbt` | Type syntax, layout, composite environments and programs through line 1576, plus block-copy alignment and size, field-layout stability, completeness of compiled composite members, and the linkers and program order used by Cshmgen. |
| `cfrontend/Cop.v` | 1857 | `cfrontend/cop*.mbt` | Operators, casts, truth values, switch arguments and bit-field access relations through line 1143, plus the cast-result properties Cshmgenproof uses. |
| `cfrontend/Ctyping.v` | 2289 | `cfrontend/ctyping.mbt` | Value typing and its cast and return-type lemmas for Cshmgenproof. The type checker is outside this slice. |
| `cfrontend/Csyntax.v` | 226 | `cfrontend/csyntax.mbt` | All CompCert C syntax, including derived expressions and the Ctypes program specialization. |
| `cfrontend/Csem.v` | 865 | `cfrontend/csem*.mbt` | All head reductions and transition rules, mutual reduction contexts, and `semantics_single_events`. The derived lemma `red_selection` waits for Cop's cast results. |
| `cfrontend/Clight.v` | 757 | `cfrontend/clight*.mbt` | All syntax, expression evaluation and transition rules, both parameter-binding semantics, and `semantics_receptive`. |
| `cfrontend/Cstrategy.v` | 3054 | `cfrontend/cstrategy*.mbt` | Simple evaluation, left contexts, all expression transitions, safety and inversion through line 687, and `semantics`. The later correctness, receptiveness and big-step sections are deferred. |
| `backend/CminorSel.v` | 669 | `backend/cminorsel*.mbt` | Small-step syntax and semantics, de Bruijn lifting, argument binding and evaluation preservation through `cminorsel_eval_bind_exprs`. |
| `backend/Cminortyping.v` | 803 | `backend/cminortyping*.mbt` | Type inference, completeness for consistent typings, initial-state typing, subject reduction and safe-expression evaluation. |
| `backend/Selection.v`, `backend/Selectionproof.v` | 2061 | `backend/selection*.mbt` | Recursive expressions and argument lists, all unary and binary operations, conditions, conditional selection, loads and stores, builtin calls, if-conversion, validated switches, all statements, typed functions, continuations, label lookup, runtime helper checks, program translation and the forward simulation through `selection_transf_program_correct`. |
| `backend/SelectDiv.vp`, `backend/SelectDivproof.v` | 1316 | `backend/selectdiv*.mbt` | Signed and unsigned integer division and remainder at both widths, including folding, shifts, masks, multiplier search, size optimization and fallback. Floating-point division uses the direct instruction by default. |
| `riscV/SelectOp.vp`, `riscV/SelectOpproof.v` | 1437 | `backend/selectop*.mbt` | Addition, subtraction, ordinary and high products, integer comparisons, bitwise operations, shifts, casts, negation, stack and symbol addresses, base division and remainder, floating-point arithmetic and comparisons, conversions, conditional selection, addressing modes and builtin arguments. |
| `riscV/SelectLong.vp`, `riscV/SelectLongproof.v` | 984 | `backend/selectlong*.mbt`, `backend/selectop*.mbt` | Native RV64 constants, addition, subtraction, multiplication, integer comparisons, casts, negation, bitwise operations, shifts, high products by constants, floating-point conversions and base division and remainder. |
| `cfrontend/Csharpminor.v` | 495 | `backend/csharpminor*.mbt` | All syntax and small-step semantics, including local allocation and labeled switch cases. |
| `cfrontend/Cshmgen.v`, `cfrontend/Cshmgenproof.v` | 2785 | `backend/cshmgen*.mbt` | Translation from Clight to Csharpminor, program matching, signatures, layout, casts, unary and binary operations, memory accesses, call-result normalization, environment matching, expression evaluation, switch selection, continuation and state matching, label resolution, step preservation, and the forward simulation through `transl_program_correct`. |
| `cfrontend/Cminorgen.v`, `cfrontend/Cminorgenproof.v` | 2511 | `backend/cminorgen*.mbt` | Csharpminor to Cminor translation and forward simulation through `cminorgen_transf_program_correct`. Includes stack layout and memory injections, switch execution, label lookup and all 23 cases of the simulation diagram. |
| `driver/Compiler.v` | 481 | `backend/compiler_clight*.mbt`, `backend/compiler_selection*.mbt`, `backend/compiler_rtlgen*.mbt`, `backend/compiler_linear*.mbt`, `backend/compiler_mach.mbt`, `backend/compiler_asm.mbt` | Composed forward simulations from Clight `semantics2` to Cminor, CminorSel, RTL, Linear, Mach and RV64 Asm. The final driver preserves errors on both sides of the Mach boundary. |
| `backend/Registers.v` | 99 | `backend/registers.mbt` | Pseudo-registers and register maps |
| `riscV/Op.v` | 1386 | `backend/op*.mbt` | All 94 operations, 12 conditions, three addressing modes, move recognition and builtin argument constraints. The evaluators preserve symbols and respect memory extensions and injections |
| `backend/RTLgen.v`, `backend/RTLgenspec.v`, `backend/RTLgenproof.v` | 3652 | `backend/rtlgen*.mbt` | CminorSel to RTL translation, graph specifications and forward simulation for any branch-order heuristic. The HOL state and its preservation proof are separate. |
| `backend/RTLtyping.v` | 1004 | `backend/rtltyping*.mbt` | Type inference, soundness and completeness, initial-state typing, subject reduction and instruction inversion. |
| `backend/Allocation.v`, `backend/Allocproof.v` | 3919 | `backend/allocation*.mbt`, `backend/allocproof.mbt` | RV64 block matching, register and location equations, move and builtin constraints, calling conventions and entry compatibility. The validator and its whole-program forward simulation cover every accepted candidate. |
| `backend/RTL.v` | 610 | `backend/rtl*.mbt` | Instruction syntax, states, successors, instruction-wise function transformation, operational semantics and receptiveness |
| `backend/Renumber.v`, `backend/Renumberproof.v` | 349 | `backend/renumber*.mbt` | Total transformation of functions and programs and the RTL forward simulation through `transf_program_correct`. Commutation with linking is omitted. |
| `backend/Tailcall.v`, `backend/Tailcallproof.v` | 714 | `backend/tailcall*.mbt` | Tail-call recognition, transformation of functions and programs, and the forward simulation of their RTL semantics |
| `backend/CleanupLabels.v`, `backend/CleanupLabelsproof.v` | 429 | `backend/cleanuplabels*.mbt` | Removal of unused labels, transformation of functions and programs, and the forward simulation of their Linear semantics |
| `backend/Debugvar.v`, `backend/Debugvarproof.v` | 929 | `backend/debugvar*.mbt` | Availability analysis, Linear debug live ranges and their forward simulation |
| `backend/Unusedglob.v`, `backend/Unusedglobproof.v` | 1584 | `backend/unusedglob*.mbt` | Whole-program RTL global reachability, filtering, and the forward simulation through `transf_program_correct`. Commutation with linking is deferred. |
| `backend/Kildall.v` | 1645 | `backend/kildall*.mbt` | Reachability, predecessors, forward and backward solvers and both heap-based node sets. The extended basic-block solver is deferred. |
| `backend/Lineartyping.v` | 461 | `backend/lineartyping*.mbt`, `backend/conventions_bounds.mbt` | Linear checker, stack argument bounds, call and return invariants, type preservation and the inversion lemmas for Stacking. |
| `backend/Bounds.v` | 475 | `backend/bounds*.mbt` | Stack bounds for all Linear instructions, a sorted set of callee-save registers, saved-area size and the frame environment record. |
| `riscV/Stacklayout.v` | 147 | `backend/stacklayout*.mbt` | RV64 frame offsets, ordered and disjoint regions, alignment, and bounds on the stack data. |
| `backend/Stacking.v` | 220 | `backend/stacking.mbt`, `backend/stacking_program.mbt` | Linear to Mach translation for RV64, including the type and frame size checks. |
| `backend/Stackingproof.v` | 2227 | `backend/stacking_*.mbt` | Stack frames, saved registers, matching call stacks, label and argument translation, and the Linear → Mach forward simulation under the return-offset hypothesis. |
| `riscV/Asmgen.v` | 942 | `backend/asmgen.mbt`, `backend/asmgen_{regs,immediate,cond,op,memory}.mbt` | RV64 translation of instructions, functions and programs. Selection and Asmgen share a symbol relocation parameter. |
| `backend/Asmgenproof0.v` | 1040 | `backend/asmgen_{regs_proof,agree,undef,args,pc,positions,tail,program,return,straight,steps,stack}.mbt` | Register agreement, code suffixes, translator equivalence, return addresses, straight-line execution and the stack invariant. |
| `riscV/Asmgenproof1.v` | 1401 | `backend/asmgen_{immediate_sound,immediate_exec,branch,cbranch,cond_int,condimm,cond_op,cast,shrx,op_run,op_select,op_exec,memory_exec,memory_access,epilogue}.mbt` | Execution of the emitted RV64 sequences through `make_epilogue_correct`. |
| `riscV/Asmgenproof.v` | 1031 | `backend/asmgen_{program,steps,immediate_labels,cond_labels,memory_proof,op_proof,labels,return}.mbt`, `backend/asmgen_{states,continue,goto,regular,jumps,calls*,entry*,resume,cases,inversion,diagram,endpoints,simulation}.mbt` | Program matching, global lookups, code size, straight-line execution, labels and return offsets. The forward simulation covers all 18 Mach step rules, including the silent return to a caller. |
| `backend/Linearize.v`, `backend/Linearizeproof.v` | 955 | `backend/linearize*.mbt` | LTL control-flow graph linearization, validation of the enumeration, and forward simulation |
| `backend/Tunneling.v`, `backend/Tunnelingproof.v` | 906 | `backend/tunneling*.mbt` | LTL branch tunneling, termination and branch-map correctness, and the forward simulation. |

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
| 6 | `compcert/backend` (INRIA) | Machregs, Locations, Conventions, LTL, Linear, Mach, RISC-V Asm | ~3.8k | the languages after RTL |
| 7 | `compcert/common` → `cminor` (LGPL); `compcert/backend` (INRIA) | Switch, Cminor; CminorSel, Csharpminor | ~2.2k | the languages before RTL |
| 8 | `compcert/common` → `cfrontend` (LGPL) | Ctypes, Cop, Csyntax, Csem, Clight, Cstrategy's semantics | ~6.4k | CompCert C and Clight |

```
hol-light kernel ─┬─ compcert/common (LGPL-2.1+)   lib → common → cminor → cfrontend
                  │        │
                  │        ▼
                  ├─ compcert/backend (INRIA NC)   Op, RTL, Renumber(proof), the other IRs
                  │        │ HOL definitions
                  │        ▼
                  └─ extract (BSD-2) ──generates──► compcert/backend/extracted (INRIA NC)
```

There are no cycles: the extractor reads definitions and never proofs.

## Open work

Use the [roadmap](#prioritized-roadmap) to choose the next task. The
numbers below identify dependencies and completed work. Port supporting
lemmas as the current pass needs them and document omissions in the
file's header. For phases 6–8, see [Porting an IR](#porting-an-ir).

Before you start a task, open an issue (or a draft pull request) titled
with its number, such as "2.3: Memory storebytes", so that two people do
not port the same lines.

### Phase 1: leftovers

| # | Task | Needs | Notes |
|---|---|---|---|
| 1.1 | Say in the root `moon.mod`'s description that CertiMoon also ports CompCert | — | Done |

Phase 1's files list lemmas they do not port yet. Port one when a later
task needs it, in the task that needs it.

### Phase 2: the memory model

| # | Task | Coq source | Needs | Notes |
|---|---|---|---|---|
| 2.1 | Memdata's shapes: `quantity_chunk`, `shape_encoding`, `encode_val_shape`, `shape_decoding`, `decode_val_shape` | Memdata.v from line 681 | — | Done for RV64. |
| 2.2 | `store`, `storev`, and section STORE with the `storev` lemmas | Memory.v 534–566, 944–1378 | 2.1 | Done for this slice. Includes same-location and disjoint readback. |
| 2.3 | `storebytes` and section STOREBYTES | Memory.v 568–588, 1379–1655 | — | Done for this slice. Includes typed/byte readback. |
| 2.4 | `drop_perm` and section DROP | Memory.v 590–613, 2070–2216 | — | Done. Permissions, block validity and reads are covered. |
| 2.5 | Generic injections: `mem_inj`, `meminj_no_overlap` and their lemmas | Memory.v 2218–2825 | 2.2, 2.3, 2.4 | Done. Covers reads, writes, allocation, free and permission drops. |
| 2.6 | Memory extensions: `extends` and its lemmas | Memory.v 2826–3127 | 2.5 | Done for this slice. Includes parallel allocation and free. |
| 2.7 | Memory injections: `inject`, `flat_inj`, `inject_neutral` and their lemmas | Memory.v 3128–4370 | 2.5 | Done for the slice, including pointer bounds, areas, memory updates and neutral injections. |
| 2.8 | Section UNCHANGED_ON | Memory.v 4371–4584 | 2.2, 2.3, 2.4 | Done for this slice. |
| 2.9 | The rest of Values: the algebraic theorems, `cmpu_bool_inject`, ... | Values.v (see the header) | — | Pointer comparisons and the value-injection facts used by RISC-V Op are ported. |

The names the slice uses from Memory.v, and which of them are missing, can
be listed with the command in [Finding what the slice uses](#finding-what-the-slice-uses).

### Phase 3: the semantics framework

| # | Task | Coq source | Needs | Notes |
|---|---|---|---|---|
| 3.1 | Linking | common/Linking.v (936) | — | Done for Renumber, including total and partial program matching. |
| 3.2 | Builtins | common/Builtins0.v (584), Builtins.v (88), riscV/Builtins1.v | — | Done for RISC-V, including the result and injection obligations. |
| 3.3 | Global environments | common/Globalenvs.v (1929) | 3.1, 2.2–2.4, 2.7, 2.8 | Done for Renumber, including all five environment-transformation lemmas. |
| 3.4 | Events: finite traces and external calls | common/Events.v (1816) without `traceinf` | 3.2, 3.3, 2.5–2.8 | Done for the slice. `external_call_spec` proves all ten fields for the concrete dispatcher, including memory extensions and injections. |
| 3.5 | Smallstep: `star`, `plus`, the simulation diagrams | common/Smallstep.v (2185) without the `forever*` predicates | 3.4 | Done for the four diagrams, finite `simulation_star` and `simulation_plus`, and composition. The composed order uses the transitive closure of the second simulation’s order and the first simulation’s order lexicographically. |
| 3.6 | Unityping | common/Unityping.v (438) | 1 | Done. A round that discovers a type consumes at least one queued equality. The kernel checks propagation across rounds, defaulting a cycle, a conflicting move and an arity error. |
| 3.7 | Bounded silent executions | common/Smallstep.v lines 467–516 and 764–925 | 3.5 | Done. Includes the four `eventually` simulation diagrams. The kernel checks a silent transition, a visible alternative, a premature final state and a stuck nonfinal state. |

### Phase 4: the first pass (a new module)

| # | Task | Coq source | Needs | Notes |
|---|---|---|---|---|
| 4.1 | Create `compcert/backend`: `moon.mod`, the INRIA `LICENSE`, `CONTRIBUTORS`, a `moon.work` entry, and a `cmd/check` like common's | — | — | Done. The module has its own license and verifier. |
| 4.2 | RISC-V `Op.v` | riscV/Op.v (1386) | 3.3, 3.4, 2.6, 2.7, 2.9 | Done for the slice. Covers evaluation, result typing, stack shifts, symbol preservation, memory extensions and injections. |
| 4.3 | Registers: `Reg` and `Regmap` | backend/Registers.v (99) | 4.1 | Done for RTL and Renumber. |
| 4.4 | RTL | backend/RTL.v (610) | 4.2, 4.3, 3.5 | Done for the operational semantics used by Renumber. |
| 4.5 | Renumber and its proof | backend/Renumber.v (80), Renumberproof.v (269) | 4.4 | Done. The kernel proves `renumber_transf_program_correct` and its closed program instance. |

### Phase 5: the executable pass

| # | Task | Needs | Notes |
|---|---|---|---|
| 5.1 | Extract Renumber with `extract/`, into `compcert/backend/extracted` | 4.5 | Done. The regeneration test is `backend/renumber_extraction_test.mbt`. |
| 5.2 | The differential test (see Verification) | 5.1 | Done. Ten fixtures cover all ten RTL instruction forms. The comparison includes every operand, the full code tree, signature, parameters, stack size and entry point. |

### Porting an IR

Phases 6–8 port languages before the passes that use them, so "what the
slice uses" cannot decide which lemmas to port. For each IR file:

- **Port** its syntax, its semantics (`step`, `initial_state`,
  `final_state`, `semantics`) and the facts Coq proves about the
  semantics as a whole: receptiveness, determinacy, single events.
- **Leave for the pass that needs them** its other lemmas (evaluation,
  injection, linking helpers). The header lists each with the pass it
  waits for, such as "waits for Tailcall".
- **Defer** its coinductive definitions and the proofs about them (see
  [Deferred](#deferred)).
- **Test** it with a closed program: the kernel proves a run from
  `initial_state` through `star` to `final_state`, with its trace, as
  RTL's two-function program does. Use a call and a memory access where
  the language has them.

Section variables, such as Mach's `return_address_offset` and Clight's
`function_entry`, become ordinary arguments. A Coq `Parameter` with an
`Axiom` about it, such as Asm's `low_half`, `high_half` and
`low_high_half`, becomes a constant of a subtype introduced with
`new_constant`, as `events_external_contract.mbt` does for external
calls, so `verify` still reports 3 axioms. Every `Float` and `Float32`
operation that Asm.v, Cop.v and Cminor.v name is already in
`lib/floats.mbt`; if another is needed, add it with `new_constant`
(decision 4).

### Phase 6: the languages after RTL

In `compcert/backend` (INRIA). Each needs only Op, which is done.

| # | Task | Coq source | Needs | Notes |
|---|---|---|---|---|
| 6.1 | Machine registers | riscV/Machregs.v (274) | — | Done for RISC-V. Includes register names, clobbers, builtin constraints, and the register map using Maps.v's `EMap`. |
| 6.2 | Locations and location maps | backend/Locations.v (586) | 6.1 | Done for RISC-V. Includes stack slot sizes and alignments, location overlap, and location map updates. The location order and its bounds characterize disjoint locations, including partially overlapping stack slots. |
| 6.3 | Calling conventions | riscV/Conventions1.v (443), backend/Conventions.v (223) | 6.2 | Done for RISC-V. Includes register allocation preferences, argument and result locations, tail-call eligibility, and `fe_ofs_arg` for Mach and Asm. Task 9.39 adds the argument bounds and the correspondence between incoming and outgoing slots. Allocation also proves the result location and callee-save lemmas. Task 9.42 completes the layout proofs. |
| 6.4 | LTL | backend/LTL.v (322) | 6.3 | Done. Includes all 16 transition rules and the kernel-checked run of a closed program with a call, stack-slot accesses and memory accesses. |
| 6.5 | Linear | backend/Linear.v (267) | 6.4 | Done. Includes all 17 transition rules and the kernel-checked run of a closed program with a call, stack-slot and memory accesses, and label-based control flow. `is_label_correct` is used by Linearize. |
| 6.6 | Mach | backend/Mach.v (504) | 6.5 | Done. Includes all 18 transition rules and the kernel-checked run of a closed program with a call, linked stack frames, stack accesses, and label-based control flow. Section `WF_STATES` waits for the passes that use it. |
| 6.7 | RISC-V Asm | riscV/Asm.v (1197) | 6.3 | Done. Includes all 168 instruction cases, all three transition rules, determinacy, and the kernel-checked run of a closed program with stack accesses, a call and return, and a label jump. Smallstep's `determinate` and Events' builtin argument determinacy are in `compcert/common`. [Asmgen](backend/asmgen_tail.mbt) proves `asm_is_label_correct`. |

### Phase 7: the languages before RTL

| # | Task | Coq source | Needs | Notes |
|---|---|---|---|---|
| 7.1 | Create the LGPL package `compcert/common/cminor` | — | — | Done. The LGPL package loads after common and is included in both CompCert verifiers. |
| 7.2 | Switch | common/Switch.v (350) | — | Done. The kernel proves that every accepted comparison tree is well formed and agrees with the source table for all in-range keys. Tests cover duplicate keys, missing entries, singleton intervals, wraparound and malformed trees. |
| 7.3 | Cminor | backend/Cminor.v up to line 709 (of 1250) | 7.1, 7.2 | Done. Includes all 23 transition rules, receptiveness, determinacy, and the kernel-checked run of a closed program with a call, stack accesses, locals and a switch. Section `NATURALSEM` onward is deferred with the coinductive parts. |
| 7.4 | CminorSel | backend/CminorSel.v (669) | 7.3 | Done. Includes all 23 transition rules and the lifting and argument binding proofs. The kernel checks a closed program with a call, stack accesses, a let binding, a conditional and a jump-table switch. A nested binding test checks variable capture and operand order for subtraction. |
| 7.5 | Csharpminor | cfrontend/Csharpminor.v (495) | 7.3 | Done in the INRIA-licensed `compcert/backend`. Includes all 22 transition rules and the kernel-checked run of a closed program with a parameterized call, local allocation and memory access, temporaries and a labeled switch. |

### Phase 8: CompCert C and Clight

In a new LGPL package, `compcert/common/cfrontend`.

| # | Task | Coq source | Needs | Notes |
|---|---|---|---|---|
| 8.1 | Create the package | — | — | Done. The LGPL package loads after Cminor and is included in both CompCert verifiers. |
| 8.2 | C types, layout and composite environments | cfrontend/Ctypes.v up to line 1576 (of 2016) | 8.1 | Done. Includes C types, struct and union layout, composite environments and program construction. The kernel proves the composite and program invariants and computes the size, alignment and member offset of a closed struct. STABILITY and the linking sections wait for the front-end passes. |
| 8.3 | C operators | cfrontend/Cop.v up to line 1143 (of 1857) | 8.2 | Done. Includes casts, operator classification and semantics, `switch` arguments and bit-field loads and stores. The kernel computes an integer cast, integer addition and comparison, a truth value, a switch argument and pointer addition scaled by the size of a struct. GENERIC_INJECTION and the later properties wait for the front-end passes. |
| 8.4 | CompCert C syntax | cfrontend/Csyntax.v (226) | 8.3 | Done. Includes mutually recursive expressions and statements, all three derived expression forms, and the specialization of Ctypes functions and programs. |
| 8.5 | CompCert C semantics | cfrontend/Csem.v (865) | 8.4 | Done. Includes all expression and statement transition rules, the three selection context lemmas, and `semantics_single_events`. The kernel checks a closed two-function run with parameter binding, local reads and writes, integer addition, a conditional and local deallocation. The derived lemma `red_selection` waits for Cop's cast results. |
| 8.6 | Clight | cfrontend/Clight.v (757) | 8.3 | Done. Includes all 25 transition rules, both parameter-binding semantics and `semantics_receptive`. The kernel checks a closed two-function run under `semantics2` with a temporary argument, local reads and writes, integer addition, a conditional and a switch. A separate entry instance binds the callee parameter in memory under `function_entry1`. |
| 8.7 | Cstrategy's semantics | cfrontend/Cstrategy.v up to line 687, and `semantics` (line 1427) | 8.5 | Done. Includes simple evaluation, left contexts, all 16 expression transitions, and the safety and inversion lemmas. The kernel checks a closed two-function run with a conditional inside a comma expression, a parameter read and integer addition. SIMPLE_EVAL, DECOMPOSITION, `estep_simulation`, `can_estep`, `step_simulation` and `progress` wait for the strategy correctness port. Receptiveness and `strategy_simulation` wait for Smallstep's backward simulations. BIGSTEP is deferred with the coinductive semantics. |

After phase 8, [Phase 9](#phase-9-the-passes) tracks the passes between
languages whose semantics are already ported.

### Phase 9: the passes

| # | Task | Coq source | Needs | Notes |
|---|---|---|---|---|
| 9.1 | Tailcall | backend/Tailcall.v (104), backend/Tailcallproof.v (610) | 4.4, 6.3 | Done. Includes bounded recognition of nop, move and return chains, the RTL transformation, and its forward simulation. The kernel checks a call converted across a nop and a move, a function with a nonempty stack frame that stays unchanged, and the simulation theorem instantiated on a closed two-function program. The linking instance `TransfTailcallLink` is omitted, as with Renumber. |
| 9.2 | CleanupLabels | backend/CleanupLabels.v (71), backend/CleanupLabelsproof.v (358) | 1, 6.5 | Done. Includes the Linear transformation and its forward simulation. The kernel checks that a closed function keeps the targets of its goto, conditional branch and jump table and drops two unused labels. It also checks the simulation theorem on a closed program. The linking instance is omitted, as with Tailcall. |
| 9.3 | Debugvar | backend/Debugvar.v (369), backend/Debugvarproof.v (560) | 1, 6.5 | Done. Includes bounded availability analysis, insertion of live-range annotations and the Linear forward simulation. The kernel checks the insertion of an end-of-range annotation after a register overwrite and instantiates the simulation on a closed program. The linking instance is omitted, as with Tailcall. |
| 9.4 | Globalenvs' initial memory | common/Globalenvs.v 451–462 and 611–1652 | 3.3 | Done. Needed by Unusedglob. Includes initial-memory contents and permissions, neutral injections, and the necessary and sufficient conditions for initialization. The kernel instantiates existence and reads back a global integer in a closed program. |
| 9.5 | Unusedglob | backend/Unusedglob.v (142), backend/Unusedglobproof.v through line 1272 (of 1442) | 4.4, 9.4 | Done. Includes global reachability, filtering, initial-memory injection, and the lockstep RTL forward simulation. The kernel computes a closed program that retains main, its callee, and the global it reads, then instantiates the simulation on that program. Commutation with linking is deferred. |
| 9.6 | Kildall's forward solver | backend/Kildall.v through line 796 and lines 1525–1645, lib/Lattice.v (parts), lib/Heaps.v (573) | 1 | Done. Needed by Linearize. Includes the Boolean lattice, positive splay heaps, and the forward solver with its entry, node-set and all-node initializations. The kernel computes reachability on a five-node graph. |
| 9.7 | Linearize | backend/Linearize.v (217), backend/Linearizeproof.v (738) | 6.4, 6.5, 9.6 | Done. Includes reachability analysis, enumeration validation, and the LTL-to-Linear forward simulation. The kernel checks branch fall-through and rejection of an incomplete enumeration, then instantiates the simulation on the closed program. Commutation with linking is omitted. |
| 9.8 | Renumber | lib/Postorder.v (352), backend/Renumber.v (80), backend/Renumberproof.v (269) | 1, 4.4 | Done. Completes the Postorder sort proofs and uses the existing RTL renumbering and forward simulation. The kernel computes the numbering and the transformed program for a branch and join with an unreachable node, then instantiates the simulation on the computed target. Commutation with linking is omitted. |
| 9.9 | Tunneling | backend/Tunneling.v (192), backend/Tunnelingproof.v (714), lib/UnionFind.v (715) | 1, 6.4 | Done. Includes the well-founded union-find subtype, path compression, the PTree instance, and the LTL forward simulation. The kernel checks that path compression shortens a chain, computes tunneling on a closed program whose conditional targets coalesce, and instantiates the simulation on that program. Commutation with linking is omitted. |
| 9.10 | Cshmgen | cfrontend/Cshmgen.v (783), cfrontend/Cshmgenproof.v through line 1972 (of 2002), cfrontend/Ctyping.v (parts) | 7.5, 8.6 | Done. Includes the Clight-to-Csharpminor translation, the value-typing lemmas, and the forward simulation from Clight `semantics2` to Csharpminor. The kernel computes the translation of a closed program with a local, a temporary, arithmetic, a conditional, a call and a return, checks the error for an incomplete local type, and instantiates the simulation on the closed program. Commutation with linking is omitted. |
| 9.11 | Cminorgen | cfrontend/Cminorgen.v (275), cfrontend/Cminorgenproof.v (2236) | 7.3, 7.5 | Done. The kernel proves forward simulation for every successful translation. It checks the translation and simulation on the two-function Cshmgen fixture, argument evaluation in a fresh stack frame, mixed-size locals, the RV64 stack limit, switch dispatch before and after a default, and a jump into the default case. |
| 9.12 | Compose Cshmgen and Cminorgen | common/Smallstep.v, driver/Compiler.v (parts) | 3.5, 9.10, 9.11 | Done. `compiler_clight_to_cminor_correct` covers both passes for any successful translation. The input uses Clight `semantics2` after SimplLocals. The kernel checks a two-function program and propagation of the function context on an incomplete-type error. |
| 9.13 | Cminor type inference | backend/Cminortyping.v through line 411 (of 803) | 3.6, 7.3 | Done. The kernel checks both functions emitted by the Cminorgen fixture, a delayed move from a 64-bit parameter, the type of a shift count, call arity and an exact tail-call result mismatch. |
| 9.14 | Cminor semantic type safety | backend/Cminortyping.v lines 412–803 | 9.13 | Done. Each of the 23 Cminor step rules preserves typing. The kernel checks a two-step execution with a local assignment and tests the safety check on arithmetic, undeclared variables, loads, conversions, division and long comparisons. |
| 9.15 | Call and statement classification | backend/Selection.v and Selectionproof.v (parts) | 3.7, 7.3, 9.14 | Done for the two classifiers. Includes `classify_call_correct` under linking, `classify_stmt_sound` with a uniform silent step bound, and the typing and label lemmas. The kernel checks zero and nonzero symbol offsets, inline and ordinary calls, debug annotations, self-assignment and branches that cannot be converted. Task 9.25 uses these results in the full simulation. |
| 9.16 | RISC-V operations and constant selection | riscV/SelectOp.vp, riscV/SelectLong.vp, backend/Selection.v and their proofs (parts) | 4.2, 7.4 | The kernel proves evaluation of 27 SelectOp constructors and the native long constant. `selection_sel_constant_correct` preserves the exact value of all six constant forms under symbol preservation. Tests check which comparisons require swapping the operands and instantiate conditional selection over translated constants. |
| 9.17 | Memory and builtin selection | riscV/Op.v, riscV/SelectOp.vp, backend/Selection.v and their proofs (parts) | 4.2, 7.4, 9.16 | Includes all RV64 addressing and builtin argument patterns, the load and store proofs, environment preservation and default builtin calls given evaluated target arguments. Tests cover relocation, stack and indexed access, split and folded longs, and constraint fallback. Tasks 9.23 and 9.24 cover recursive expressions and specialized builtins. |
| 9.18 | RV64 unary operations, bitwise operations and shifts | riscV/SelectOp.vp, riscV/SelectLong.vp, backend/Selection.v and their proofs (parts) | 9.16, 9.17 | All 33 unary operations with `eval_sel_unop` and `eval_unop_lessdef`. Includes folding of masks and casts, XOR cancellation, native long conversions, high products by constants, base long division and remainder, immediate and variable shifts, and signed shifts with rounding. The kernel checks 32-bit and 64-bit shift limits, operand order and wrapping count sums. |
| 9.19 | RV64 addition, subtraction and comparisons | riscV/SelectOp.vp, riscV/SelectLong.vp and their proofs (parts) | 9.17, 9.18 | Covers 32-bit and 64-bit arithmetic on constants and offsets, stack and symbol address folding, signed and unsigned comparisons, and tests of Boolean results. The kernel checks wrapping arithmetic, reassociation, swapped operands and signedness. |
| 9.20 | Set bits of integer constants | lib/Zbits.v and lib/Integers.v | 1 | Done. The kernel proves that every shift count is in range and the sum of the shifted ones recovers the word. This covers `Int.one_bits` and the 32-bit counts returned by `Int64.one_bits'`. Six examples check zero, the top bit and the order of multiple bits at both widths. |
| 9.21 | RV64 multiplication | riscV/SelectOp.vp, riscV/SelectLong.vp and their proofs | 9.18–9.20 | Done. The kernel proves 32-bit and 64-bit multiplication, including the shared let binding for two shifts, and signed and unsigned high products by widening to 64 bits. Eighteen examples check folding, wrapping, shifts by 31 and 63, operand order and signedness. |
| 9.22 | Division and remainder | backend/SelectDiv.vp and SelectDivproof.v | 9.21 | The kernel proves all eight RV64 integer selectors for both size settings, including power-of-two cases, signed rounding, literal folding, multiplication and fallback. Tests cover sign bits, zero divisors and failed searches. Both floating-point selectors are proved with direct division. The optional reciprocal optimization still needs the IEEE inverse law (decision 4). |
| 9.23 | Binary operations and expressions | backend/Selection.v and Selectionproof.v | 9.16–9.22 | Done. The kernel proves evaluation of all 40 binary operations and preservation under memory extension. The recursive expression and argument list proofs cover both size settings and any symbol relocation predicate. Both condition conversions, hardware selection and the branch fallback are proved. |
| 9.24 | Statements | backend/Selection.v and Selectionproof.v | 7.2, 9.15, 9.17, 9.23 | Done. Covers all 15 statement forms, including inline calls, tail calls, if-conversion and validated switches at both widths. The kernel checks switch execution, matching continuations and label lookup. Tests include rejected trees, error order and a jump inside a loop and block. |
| 9.25 | Whole-program Selection | backend/Selection.v, Selectionproof.v and driver/Compiler.v | 3.5, 3.7, 9.12–9.14, 9.24 | Done. All 23 Cminor rules are proved in 25 cases, including the extra call and return cases for inline builtins. A decreasing measure handles silent calls and returns. Bounded silent execution handles if-conversion. The kernel checks `compiler_clight_to_cminorsel_correct` on a closed program declaring all 15 runtime helpers and returning 42, and checks error propagation when the declarations are absent. |

#### RTLgen tasks

| # | Task | Coq source | Needs | Check |
|---|---|---|---|---|
| 9.26 | RTL generation state | backend/RTLgen.v through `new_reg` and RTLgenspec.v (parts) | 4.3, 4.4 | Done. HOL represents the state separately from the proof of well-formedness. Successful operations preserve the graph invariant, both counter bounds and earlier instructions. The kernel checks a loop, rejects duplicate and out-of-range updates and verifies rollback on error. |
| 9.27 | Variables and registers | backend/RTLgen.v, RTLgenspec.v and RTLgenproof.v (parts) | 7.4, 9.26 | Done. The kernel checks validity and freshness for parameters, locals, let bindings, temporary registers and return values. It proves environment matching through function entry and register updates. Tests cover shadowing, lookup failures, register reuse and allocation order. |
| 9.28 | Expressions and exits | backend/RTLgen.v, RTLgenspec.v and RTLgenproof.v (parts) | 9.27 | Done. Successful translations meet their graph specifications, including assignments and register reuse. Execution proofs cover all 13 expression, list and condition rules and all four exit rules. Tests check argument order, builtin operands, external calls, nested branches and jump tables. |
| 9.29 | Statements and functions | backend/RTLgen.v and RTLgenspec.v (remaining definitions and specifications) | 9.28 | Done. All 18 statement rules and the function specification hold for every branch-order heuristic. Tests check both orders, loops, forward jumps, label and return errors, register allocation and a whole program returning 42. |
| 9.30 | Whole-program RTLgen | backend/RTLgenproof.v and driver/Compiler.v | 3.5, 9.25, 9.29 | Done. The kernel checks 25 cases for all 23 CminorSel transitions, including both forms of calls and tail calls. A lexicographic measure handles silent steps. The composed proof checks the two-function example with 15 runtime declarations, eight instructions in the caller and two in the callee. |

#### Allocation tasks

CompCert v3.18 runs RTL type inference before asking an external allocator
for an LTL function. The validator checks the proposed code. The proof
quantifies over the allocator and covers every candidate the validator
accepts.

| # | Task | Coq source | Needs | Check |
|---|---|---|---|---|
| 9.31 | RTL type inference | backend/RTLtyping.v through line 772 | 3.6, 4.4, 6.3 | Done. The kernel checks soundness and completeness of Unityping on all ten instruction forms and whole functions. Tests infer both functions from 9.30 and check invalid successors, duplicate parameters, type conflicts and error order. |
| 9.32 | RTL type preservation | backend/RTLtyping.v lines 773–1004 | 9.31 | Done. The kernel checks well-typed initial states, preservation across all 13 RTL step rules and finite executions, and instruction inversion. A test executes the generated helper’s assignment and types the return instruction. |
| 9.33 | Backward dataflow | backend/Kildall.v lines 798–1076 | 9.6 | Done. Both backward solvers satisfy their edge inequalities. Starting at all nodes allows arbitrary transfer at missing instructions. Tests exercise a loop without an exit and a missing successor. |
| 9.34 | RTL and LTL block matching | backend/Allocation.v through line 360 and Allocproof.v through line 381 | 4.4, 6.4 | Done. The kernel checks that accepted pairs reconstruct the RTL instruction and LTL block, and that the entry moves reach the RTL entry point. Tests include spills, reloads, live and dead instructions, and rejected candidates. |
| 9.35 | Register and location equations | backend/Allocation.v lines 361–928 and Allocproof.v lines 382–1693 | 6.2, 6.3, 9.31, 9.34 | Done. The kernel checks both orders and overlap bounds, substitutions, parallel assignments, builtins, caller-save restrictions, and entry and return values. A single finite set gives two sorted views with identical membership. |
| 9.36 | Allocation validator | backend/Allocation.v lines 929–1374 and Allocproof.v lines 1694–1779 | 9.33–9.35 | Done. The validator handles all 20 block shapes. The kernel checks propagation to successors and proves that every accepted candidate satisfies the function specification. The generated helper passes with `R10`. Rejections cover a wrong register, a missing return, the entry branch, stack size and signature. |
| 9.37 | Whole-program Allocation | backend/Allocproof.v lines 1780–2545 | 9.32, 9.36 | Done. The kernel checks the 16 RV64 simulation cases, including moves, frames, calls and returns. Tests execute a copy, spill and reload of 42 and apply the theorem to an allocated helper. |
| 9.38 | Compose through Linear | driver/Compiler.v (parts) | 9.2, 9.3, 9.7, 9.9, 9.30, 9.37 | Done. The kernel checks `compiler_clight_to_linear_correct` for both Debugvar settings. The [two-function example](backend/compiler_linear_test.mbt) includes all 15 runtime declarations and checks that an invalid allocation reports the unmatched block at PC 8 in main. |

#### Stacking and Asmgen tasks

Stacking checks each Linear function before translating it to Mach.
Its general proof takes a return-address predicate. The [RV64 proof](backend/compiler_mach.mbt)
uses Asmgen's offsets for the translated continuations.

| # | Task | Coq source | Needs | Check |
|---|---|---|---|---|
| 9.39 | Linear typing | backend/Lineartyping.v | 6.3, 6.5 | Done. The kernel checks initial-state typing, all 17 step rules and finite runs. A 15-step run returns 42 in a well-typed final state. Tests check both functions from 9.38, the ninth argument, incoming writes, slot alignment, tail calls and nested builtin operands. |
| 9.40 | Stack bounds | backend/Bounds.v | 9.39 | Done. The kernel checks nonnegative sizes and coverage of every Linear instruction. Tests distinguish four-byte slots from stack data in bytes, check the larger of outgoing slots and call arguments, and verify saved register order, duplicate removal, alignment, builtin clobbers and a slot nested in a split-long argument. |
| 9.41 | Memory separation | common/Separation.v | 2.5–2.8, 3.3, 3.4 | Done. The kernel checks assertion invariants, separation and framing, typed loads and stores, and parallel memory operations and external calls under injection. Tests write two adjacent words and read both back, and distinguish adjacency from a one-byte overlap. |
| 9.42 | RV64 frame layout | riscV/Stacklayout.v | 9.40, 9.41 | Done. The kernel proves disjointness, bounds, slot alignment and 16-byte frame size alignment. Tests check the exact byte ranges of a 16-byte frame and a 96-byte frame with three outgoing words, mixed local slots, saved R18 and F8, and 13 bytes of data. |
| 9.43 | Linear to Mach | backend/Stacking.v | 6.6, 9.39, 9.42 | Done. All 13 Linear instruction forms, nested builtin operands, functions and programs translate to Mach. The kernel checks both 9.38 variants with all 15 runtime declarations, saves and restores, tail calls, the largest aligned RV64 frame, overflow and the priority of typing errors. |
| 9.44 | Stack frames and saved registers | backend/Stackingproof.v through line 1314 | 9.41, 9.43 | Done. The kernel checks register and slot agreement, frame contents, and the prologue and epilogue. [Tests](backend/stacking_frame_test.mbt) recover R18 and F8 after clobbering both, read the saved parent and return address and free the entire frame, including padding. A second case uses no callee-save registers. |
| 9.45 | Whole-program Stacking | backend/Stackingproof.v from line 1315 | 9.44 | Done. The kernel verifies all 17 Linear step rules under the return-offset hypothesis. The [translated program](backend/stacking_run_test.mbt) preserves the empty trace and result of 42. [Clight through Mach](backend/compiler_linear_test.mbt) covers both Debugvar settings, 15 external declarations and the allocation error at PC 8. |
| 9.46 | RV64 code generation and return offsets | riscV/Asmgen.v, backend/Asmgenproof0.v, riscV/Asmgenproof.v (parts) | 6.6, 6.7, 9.45 | Done. The translator handles all 14 Mach instruction forms and 94 operation cases. The kernel proves register agreement properties, the code size bound, translator equivalence and label preservation. [The example](backend/asmgen_program_test.mbt) calls at PC 8 and resumes at PC 9. [The compiler tests](backend/compiler_linear_test.mbt) use the proved RV64 offsets with Debugvar on and off. |
| 9.47 | RV64 instruction sequences | backend/Asmgenproof0.v, riscV/Asmgenproof1.v, riscV/Asmgenproof.v (parts) | 9.46 | Done. The kernel connects straight-line execution to Asm steps and proves the operation, branch, memory access and epilogue lemmas. Tests cover [immediate boundaries and casts](backend/asmgen_immediate_exec_test.mbt), [signed zeros](backend/asmgen_op_exec_test.mbt), [both branch outcomes](backend/asmgen_branch_test.mbt) and [a store at offset 2³², a reload and frame restoration](backend/asmgen_memory_exec_test.mbt). |
| 9.48 | Whole-program Asmgen | riscV/Asmgenproof.v | 9.46, 9.47 | Done. [`asmgen_transf_program_correct`](backend/asmgen_simulation.mbt) covers all 18 Mach step rules and preserves event traces. The [driver test](backend/compiler_linear_test.mbt) checks the theorem on both functions and all 15 runtime declarations. The [return test](backend/asmgen_resume_test.mbt) checks that Mach resumes the caller while the RV64 PC stays at 9, just after the call at PC 8. |
| 9.49 | Compose through RV64 Asm | driver/Compiler.v (parts) | 9.38, 9.45, 9.48 | Done. [`compiler_clight_to_asm_correct`](backend/compiler_asm.mbt) proves the forward simulation from Clight `semantics2` for every successful run of the smaller compiler. The [driver test](backend/compiler_linear_test.mbt) checks both Debugvar settings, the generated RV64 functions and preservation of the allocation error at PC 8. The error theorem covers failures in Asmgen as well. |

#### SimplLocals tasks

[Clight](common/cfrontend/clight.mbt) has two function entry conventions.
In `semantics1` parameters are local variables in memory. In `semantics2`
they arrive in temporaries. [SimplLocals](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/SimplLocals.v)
also moves eligible local variables to temporaries. Its [proof](https://github.com/AbsInt/CompCert/blob/v3.18/cfrontend/SimplLocalsproof.v)
relates the two memories by injection.

| # | Task | Coq source | Needs | Check |
|---|---|---|---|---|
| 9.50 | **Next** · SimplLocals translation | cfrontend/SimplLocals.v, SimplLocalsproof.v lines 24–76 and 493–585 | 8.6 | Translate programs and prove the properties of the compilation environment and global lookups. Test a lifted scalar, an address-taken parameter, debug annotations and a rejected temporary. |
| 9.51 | Variables and temporary values | SimplLocalsproof.v lines 77–492 | 9.50 | Relate environments before and after lifting. Prove cast, debug and assignment lemmas, including preservation by external calls. |
| 9.52 | Function entry and exit | SimplLocalsproof.v lines 586–1372 | 9.51 | Prove that allocation, parameter stores and freeing local blocks preserve the injection. Test a function that retains a parameter in memory. |
| 9.53 | Expressions, continuations and states | SimplLocalsproof.v lines 1373–2029 | 9.52 | Prove expression evaluation and label lookup, then relate continuations and execution states. |
| 9.54 | Whole-program SimplLocals | SimplLocalsproof.v lines 2032–2319, driver/Compiler.v (parts) | 9.49, 9.53 | Prove the simulation from `semantics1` to `semantics2`. Compose it with the smaller compiler through RV64 Asm and check both debug settings before starting SimplExpr. |

For **9.50**, start with `addr_taken_expr`, `addr_taken_stmt` and
`cenv_for`. A local or parameter may be lifted only when its access mode
is `By_value` and its address is never taken. Check the rewritten body
and the new lists of variables and temporaries together. Use the same
debug flag for SimplLocals and Debugvar in the driver.

## Contributing

### Setup

1. Clone certimoon and hol-light.mbt side by side, as the top-level
   README says (the `perf` branch of hol-light.mbt).
2. Get CompCert's sources at the release the port follows, to read next to
   the MoonBit:

   ```bash
   git clone -b v3.18 https://github.com/AbsInt/CompCert
   ```

3. Work from `compcert/common`. Its commands:

   ```bash
   cd compcert/common
   moon check --target wasm-gc
   ```

   ```bash
   ulimit -s 65520 && moon run cmd/check --target wasm-gc -- verify
   ```

   ```bash
   ulimit -s 65520 && moon test --target wasm-gc -j 1 \
     -p moonbit-community/compcert_common/lib \
     -p moonbit-community/compcert_common/common \
     -p moonbit-community/compcert_common/cminor \
     -p moonbit-community/compcert_common/cfrontend
   ```

   A package's tests fast-load its dependencies from their checked-in
   `.holi` interfaces and prove only the package itself, so a change
   reproves one package at a time. Regenerate the interfaces after
   changing declarations ([Updating theory interfaces](#updating-theory-interfaces)).
   `verify` turns fast-loading off and proves everything in a fresh
   process. Do not run `moon fmt` (it formats hol-light.mbt too).

4. From the repository root, verify the backend and its dependencies, build
   the generated pass, and run the differential test.

   ```bash
   ulimit -s 65520
   moon -C compcert/backend run cmd/check --target wasm-gc -- verify
   moon build compcert/backend/extracted --target wasm-gc
   moon test compcert/backend --target wasm-gc --filter 'extracted Renumber agrees with HOL compute on ten complete RTL functions'
   ```

### Updating theory interfaces

Each package checks in a generated `interface.mbt`. Its `theory_interface`
string contains the HOL Light `.holi` export. An ordinary `load()` imports
it and the kernel records the theory as trusted. For a proof audit, run
`verify` in a fresh process. It disables imports for the entire dependency
chain, including HOL Light libraries, and fails if the kernel has trusted
any interface.

After changing declarations, regenerate from the repository root. Use
`--all` for the complete chain in dependency order, or pass the affected
package directories if the other interfaces are current.

```bash
python3 tools/gen_interface.py --all
python3 tools/gen_interface.py compcert/common/cfrontend compcert/backend
```

The generator proves each selected package in a fresh process using the
interfaces of its dependencies. Review the generated diff and commit it
with the source. The black-box tests prove their own package and compare
the export byte for byte. The white-box tests load the checked-in
interfaces in a separate process and check trusted theories, restored
parser aliases, and closed theorems.

### The layout of a file

One MoonBit file per Coq file (a large Coq file may span a few, such as
`coqlib*.mbt` or `memory*.mbt`; then the first of them, named after the
Coq file, lists in its header what the whole Coq file does not port). A
file has a header comment, then pairs of functions per section of the
Coq file:

- `define_x()` makes the definitions, datatypes and inductive relations,
  with `def`, `datatype` and `inductive`.
- `prove_x()` proves the lemmas, with `lemma(name, statement, tactic)`.

`init.mbt` calls them in the order of CompCert's dependencies; add yours
there. Everything `def` and `lemma` record goes into the package's `.holi`
interface (`interface.mbt`), which the interface tests compare byte for byte.

### Conventions

- **Names.** Keep Coq's names, with a lowercase module prefix: `Mem.load`
  is `mem_load`, `Int.add` is `integers_add`, `Val.add` is `val_add`.
  Coq names with a capital become lowercase (`Vtrue` is `vtrue`), since a
  capital starts a constructor in the term syntax. A lemma keeps its
  name, primes included (`mem_load_alloc_same'`).
- **Statements.** Keep Coq's statements and the order of their
  quantifiers. A section's variables and hypotheses lead each of its
  statements, as `∀ m1 lo hi m2 b, mem_alloc(m1, lo, hi) == (m2, b) → ...`.
- **Types** follow decision 3. `Prop` and `bool` are both `Bool`, so the
  decision procedures (`eq_dec`, `perm_dec`, ...) are not ported: HOL's
  `if` takes the proposition. Coq's `_` in a match is a variable pattern,
  and an or-pattern is written as one arm per case.
- **Records with proofs** are subtypes, like `Mem`: the data fields are
  the representation and the proof fields a predicate (`mem_wf`). A
  `Program Definition`'s obligations become lemmas (`mem_alloc_wf`).
- **Helpers not in Coq** are allowed when a proof needs a fact that Coq
  gets by computation or inversion (`mem_alloc_access`,
  `mem_free_perm`). Name them in the header.
- **The header** lists every difference from Coq and every lemma left
  out, with the reason. Someone moving the port to a newer CompCert reads
  the headers and the Coq diff side by side.

### Translating a proof

Statements carry over almost one to one; proof scripts do not. Coq's
proofs lean on automation (`auto with mem`, `eauto`, `lia`, `congruence`,
`inv`), so read what a proof establishes and rewrite it. The helpers are
in `common/defs.mbt` (and `lib/defs.mbt`):

| Coq | Here |
|---|---|
| `intros` | `strip()`, or `@tactics.repeat_tac(@tactics.gen_tac)` to stop at the first `→` |
| `unfold f`, `simpl` | `rw([thm("f")])` with the defining equations |
| `rewrite H` | `rw([...])`, `asm_rw([...])`; `asm_simp([...])` for conditional rewrites |
| `destruct x` (a datatype) | `@tactics.struct_cases_tac(@bool.ispec(tm("(x : T)"), @ind_types.cases("t")))` |
| `destruct (dec ...)`, `destruct (zle ...)` | `@class.cond_cases_tac` on an `if`, or `@class.asm_cases_tac(tm("..."))` |
| `induction l` | `@lists.list_induct_tac`; `@nums.induct_tac` on `Num`; `induct(th)` with an induction theorem |
| `lia`, `omega` | `int_arith()`; `asm_int_arith()` uses the assumptions too; `int_arith_rule("...")` states a fact to give to other tactics |
| `auto`, `eauto`, `tauto` | `meson([...])` (MESON with the assumptions) |
| `congruence`, `inv H` on constructors | `rw` with `@ind_types.injectivity("t")` and `distinctness("t")`, then `subst_vars()` |
| `assert (P) by tac` | `have("P", tac)` |
| `exploit L; eauto; intros H` | `@tactics.assume_tac(@drule.match_mp(L)(h))` inside `@tactics.disch_then(h => ...)` |
| `apply L` | `@tactics.match_mp_tac(L)` |
| `exists x` | `@tactics.exists_tac(tm("x"))` |
| `f_equal`, `decEq` | `@tactics.ap_term_tac` |

### Pitfalls

These cost the most reruns so far.

- **MESON and equations.** MESON gets lost ("Too deep") when an equation
  is in scope, such as `b' == b` or a section's hypothesis
  `mem_free(m1, bf, lo, hi) == SOME(m2)`: it adds the equality axioms. Use
  the hypothesis through `disch_then` and `match_mp` rather than as an
  assumption, substitute variables away with `subst_vars()`, generalize
  an equation to a Boolean with `@tactics.spec_tac`, or give each case
  only the facts it needs.
- **MESON and arithmetic.** MESON knows no arithmetic. State the
  arithmetic step as an `int_arith_rule` and pass it to `meson`. When a
  witness is needed (a byte of an access inside an interval), prove an
  existence fact first and give MESON that.
- **`asm_int_arith` takes every assumption**, quantified ones included.
  When the assumptions hold other formulas, move only the arithmetic ones
  into the goal (`@tactics.first_x_assum(th => @tactics.mp_tac(th))`, once
  per assumption) and call `int_arith()`.
- **Unannotated terms default to `Num`.** `have("lo <= ofs && ofs < hi",
  ...)` is about `Num` variables, which do not match the goal's `Int`
  ones, and the failure only shows as MESON giving up. Annotate one
  variable: `"(lo : Int) <= ofs && ofs < hi"`.
- **Check a library lemma's direction** before rewriting with it:
  `@int.int_of_num_suc()` is `&n + &1 = &(SUC n)`, so rewriting
  `&(SUC n)` needs `@equal.gsym` of it.
- **`strip()` splits conjunctions in the goal** and disjunctions in the
  assumptions into separate goals; every later tactic in a `seq` runs on
  each of them. Use one `@tactics.strip_tac` to strip only the
  antecedent.
- **Rewrite before you unfold, or after.** A rewrite about `mem_perm`
  does nothing until `mem_valid_access` and `mem_range_perm` are
  unfolded.
- **`match_mp_tac` leaves existentials** for the variables of a lemma's
  antecedent that are not in its conclusion; close them with `meson([])`.
- **Debugging.** `show_goal("label")` prints the goal and its
  assumptions where it stands in a `seq`; remove it before committing.

### Finding what the slice uses

From a CompCert checkout, the names that later files take from Memory.v:

```bash
grep -oh 'Mem\.[a-zA-Z_0-9'"'"']*' common/Globalenvs.v common/Events.v backend/RTL.v riscV/Op.v | sort -u
```

Look up the corresponding `mem_x` declaration in
`compcert/common/common/interface.mbt`. This includes definitions
and lemmas registered from all the `memory*.mbt` files. For example,
`Mem.load_store_same` is listed as `mem_load_store_same`.

### Before you commit

1. `moon check --target wasm-gc` with no new warnings in your files.
2. `verify` prints `VERIFIED` with `"axioms":3` and `"trusted":0`.
3. [Regenerate affected interfaces](#updating-theory-interfaces) and run
   the tests; review the `interface.mbt` diff to check that only the
   expected declarations changed.
4. `moon info`, then commit only the `pkg.generated.mbti` files of the
   packages you changed.
5. The header of each file you touched is up to date.

One block per commit, with a message in the style of the history: "Port
Memory's getN, setN, load and loadbytes, and their properties".

## Key decisions

1. **Two new workspace modules, split by license.** `compcert/common` is
   `LGPL-2.1-or-later`; `compcert/backend` carries the INRIA Non-Commercial
   License Agreement. Each has its own `moon.mod`, `LICENSE` and
   `CONTRIBUTORS` crediting INRIA and AbsInt, so the split is
   machine-readable. `wasm`, `logic` and `tlsf` stay BSD-2 and untouched.
   CertiMoon is open source and makes no profit, which the INRIA license
   allows for research use. Its derived files must keep the INRIA terms
   (§4), and publications using them cite the CompCert project (§6).
   Extracted CompCert code is a derivative of CompCert, so it stays in the
   module of its source, not in `extract/`.
2. **A port you can trace back to the source.** One MoonBit file per `.v`
   file. CompCert's names are kept, with a lowercase module prefix:
   `Int.add` becomes `integers_add`, `Mem.load_store_same` becomes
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
   proved. RV64 loads positive zero by converting X0 with `fcvt.d.w`
   or `fcvt.s.w`. Accordingly, [`float_of_int` and `float32_of_int`](common/lib/floats.mbt)
   map signed integer zero to positive zero. Negative zero uses a literal
   load. Nonzero inputs, other conversions and arithmetic remain abstract
   via `new_constant`, which adds no axioms. A later phase can implement
   them using hol-light.mbt's `ieee` library. The extractor maps these
   operations to MoonBit `Double` operations. That mapping is trusted.
   SelectDiv proves reciprocal multiplication correct for any provider
   that proves `div(x, n) = mul(x, r)` for all dividends whenever it
   returns `r` for `n`. The default provider always returns `NONE`.
   Enabling this optimization requires proving the inverse law for both
   IEEE widths, including exceptional inputs.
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
7. **The existing machinery is reused.** Each package's `defs.mbt`
   provides `thm`, `lemma`, `def` and `record`. The package tests compare
   fresh proofs with the [checked-in interface](#updating-theory-interfaces).
   Full verification through `cmd/check` audits the axioms. Closed examples
   and review against the Coq source check that the definitions model
   CompCert faithfully.
8. **Every IR before the remaining passes.** Once each language has its
   semantics, every pass is an independent task with a fixed source and
   target, which suits several contributors. The rejected alternative
   was to port each IR together with the first pass that uses it: that
   tests each definition at once, but makes the passes wait on one
   another. The closed-program test of each IR stands in for that early
   use. Coinductive definitions and the proofs about them (Cminor's and
   Cstrategy's big-step semantics, Behaviors.v) wait until the passes
   need them.
9. **Finite sets of positives.** FSetAVL sets of positives become
   `pset_*` over `Ptree_tree[Unit]`. Their operations are computable and
   extractable, with proofs of the FSet specification lemmas the passes use.
10. **Module types and functors.** A carrier becomes a HOL type variable,
    operations become arguments, and a predicate conjoins the module type's
    laws. Functor definitions take the operations as leading arguments and
    their theorems assume the predicates. Implementations prove the laws for
    concrete operations. A functor application supplies those operations to
    the generic definitions.
11. **Checked external oracles.** A Coq `Parameter` without an axiom, such as
    Linearize’s untrusted enumeration oracle, becomes a leading argument
    of the definitions that use it. The definitions check the oracle’s
    result and the theorems quantify over all oracles.
12. **Theory interfaces.** Each package uses a slash-qualified name such
    as `CompCert/cminor` between `begin_theory` and `end_theory`. This lets
    HOL Light scope the private constants created by `define_type`. A proof
    following an import can then create datatypes without reusing an
    imported constant's name. The shared `compcert/common/holi` package
    restores parser type aliases from `interface_aliases`. The statements
    themselves come from the HOL store.
    For `Operation` and `Asm_instruction`, `backend/large_type.mbt` uses
    HOL conjunction to group the pairwise constructor inequalities into
    a balanced tree. This keeps both export and import within the wasm-gc
    stack limit.

## Fragile assumptions

- **Proving the whole slice (about 30k Coq lines of proofs) on wasm-gc is
  fast enough to iterate on.** The phase timings are in [Status](#status).
  Package tests fast-load their dependencies from `.holi` interfaces, so
  the loop reproves one package; `verify` still measures the cost of
  proving the entire chain.
- **An IR's definitions are right before any pass uses them.** A rule
  with a mistake can make a semantics vacuous without any proof failing.
  The closed-program test of each IR, the review site, and reading the
  definitions next to the Coq are what catch it; the first pass on an IR
  is the real test, and may send fixes back.
- **The slice needs only the bit encoding of floats and float
  comparisons.** If a ported lemma needs an arithmetic fact, stop and define
  that one operation on the `ieee` library rather than adding an axiom.

## Verification

Every phase must pass these:

- The checks in [Before you commit](#before-you-commit).
- Every ported lemma keeps its Coq name. Each file's header lists the Coq
  lemmas it does not port, with the reason.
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
- Phases 6–8: each IR runs a closed program from its initial state to
  its final state in the kernel (see [Porting an IR](#porting-an-ir)).
- Each phase reports its load time and its ratio of HOL lines to Coq lines.
  Together they give a measured estimate for the full port.

## Scope and rollback

- About 30 or more new files across two modules, plus the extractor
  package. Nothing in `wasm`, `logic` or `tlsf` changes. Rolling back means
  deleting the new directories and their `moon.work` entries.
- Phases 6–8 add about a dozen files to `compcert/backend`, and Switch
  plus two packages, `cminor` and `cfrontend`, to `compcert/common`.
  Each phase can be reverted by deleting its files and its calls in
  `init.mbt`.
- No credentials or services are needed beyond read access to
  `AbsInt/CompCert` on GitHub.
- The root module description covers both ports. The top-level PLAN.md
  describes the WebAssembly logic.

## Deferred

- **Infinite traces and behaviors:** after the slice, on the coinduction
  tool: `traceinf`, the `forever*` predicates, Behaviors.v and its
  `forward_simulation_behavior_improves`.
- **The coinductive parts of the IRs:** Cminor's big-step semantics
  (Cminor.v from section NATURALSEM, with `evalinf_funcall` and
  `bigstep_semantics_sound`) and Cstrategy's (from section BIGSTEP, with
  `evalinf_expr`). They need the `coind` package; within those files
  they serve only the big-step soundness theorems.
- **Backward simulations:** Smallstep.v's, and with them Cstrategy's
  `strategy_simulation`; they wait for the first pass that needs them.
- **Float arithmetic:** decided after the slice: port Flocq, or bridge
  `Floats.v` to the `ieee` library.
- **Proof caching:** a separate project in hol-light.mbt.
- **The `monadInv` tactic:** Renumber does not use the error monad, so it
  waits for the first pass that does.
