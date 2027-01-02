# Authoring the zlib reference theory

`init.mbt` replays the theory in dependency order. Each registration site
supplies the documentation and source location used in the review snapshots.

## Executable equations

Write pure MoonBit in [internal/model](internal/model). Use `@hol_model.Nat`
for natural numbers and the model's word conversions for byte operations.
Match arms become separate HOL equations. Keep the field names even for
unused fields in projections, since the names appear in the printed rules.

`moon.pkg` wires `dev_build(rule: "lift_spec", ...)` so `moon check`,
`moon test`, and `moon run` on `zlibproof/spec` automatically regenerate
`lifted.mbt` whenever an existing file in [internal/model](internal/model)
changes (add any newly created `.mbt` file in `internal/model` to `input` in
`moon.pkg`). You can also invoke `tools/lift` directly from the CertiMoon root:

```sh
moon check --deny-warn zlibproof/spec/internal/model
moon -C ../hol-light.mbt run tools/lift -- \
  --mode certimoon --private --prefix "" \
  --source-root "$PWD" \
  -o "$PWD/zlibproof/spec/lifted.mbt" \
  "$PWD/zlibproof/spec/internal/model"
```

Add `--check` to verify `lifted.mbt` is up to date without rewriting it.
Annotate lifted declarations in [internal/model](internal/model) with `#hol.spec`
(and `#hol.spec(name=...)` / `#hol.rename(...)` where HOL names differ from
MoonBit names). The lifter emits one `lift_…` builder per declaration directly
so proofs can stay interleaved with definitions. Call the new `lift_…` builder
at the appropriate place in the theory and include the regenerated `lifted.mbt`
with the model change.

## Quoted equations and proofs

Use `def_q` and `prim_q` for equations that depend on HOL's unspecified
out-of-range list operations, recursion on `SUC(n)`, or operations outside
the executable subset. This keeps `EL`, `HD`, `TL` and `LAST` unchanged.
Use `lemma_q` for propositions and goal-contextual tactics such as
`have_q`, `mp_at` and `@quote.with_inst` for proof steps. In evaluation tests,
use `apply_q` to supply computed arguments as kernel terms.

```sh
moon check --deny-warn zlibproof/spec
ulimit -s 65520 && moon test --target wasm-gc -p moonbit-community/certimoon/zlibproof/spec
ulimit -s 65520 && moon test --target wasm -p moonbit-community/certimoon/zlibproof/spec -f 'executable Adler model agrees with the live zlib.wasm kernel'
```

The Wasm GC suite compares executable models with kernel evaluation and checks
the theory and dependency snapshots. The linear-memory Wasm test runs the
same Adler vectors against the production implementation.
