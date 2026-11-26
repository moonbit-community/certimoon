# extract: HOL Light → MoonBit

The extractor turns HOL Light definitions into MoonBit source, so that a
function defined and verified in HOL can run (decision 6 of
[compcert/PLAN.md](../compcert/PLAN.md); its first user is the Renumber
pass). It plays the part of Coq's extraction to OCaml in CompCert.

```moonbit
let ext = @extract.Extraction::new()
ext.add_datatype("tree")                 // made by define_type
ext.add_definition(@define.define_(...)) // equations, however proved
ext.rename("APPEND", "append")           // optional
ext.rename_type("tree", "Tree")          // optional
let source = ext.to_moonbit()            // one self-contained .mbt file
```

## Input and output

- **Datatypes** made by `define_type` become `pub(all) enum`s, with
  `#derive(Eq)` when every constructor argument has decidable equality.
  The constructors are read from the type's recursion theorem.
- **Functions** are given by their defining equations, a theorem
  `|- (!xs. f p1 ... pn = rhs) /\ ...`, as `define` returns it. How the
  theorem was proved does not matter, so functions defined by
  well-founded recursion extract like any other. The equations for `f`
  become one `pub fn f`, with one `match` arm per equation, in order.
  When there is one equation with distinct variables on the left, it
  becomes the function's body.
- The right sides may use lambdas (closures), `if`, `let` (`LET`), partial
  application (eta-expanded), and any constant that is extracted or in the
  table below.

## Why the output is right

Every arm is an instance of a theorem, so whichever arm matches computes
the value HOL gives. Overlapping equations agree, since all of them are
theorems, which is why the first match is enough. If no equation covers an
argument, the generated code aborts: such a value is unspecified in HOL
(`HD []`). This is partial correctness: if the extracted code returns a
value, HOL proves that value is the result.

The extractor checks the input before it relies on it:

- the theorem has no hypotheses;
- each equation is about the constant at its own generic type, not an
  instance;
- the right side's free variables all occur on the left;
- patterns are variables and fully applied constructors, and no variable
  occurs twice;
- every constant on a right side is extracted, a constructor, or in the
  table;
- `=` is only used at types where MoonBit's `==` is HOL's equality (no
  function types).

Names are mapped injectively (`names.mbt`), and a variable is renamed when
another variable with the same name is in scope, so a generated program
never binds one HOL entity under another's name.

## The trusted table

This is what must be right, and it is kept small. It is in `mapping.mbt`.
The differential test checks every entry.

| HOL type | MoonBit type |
|---|---|
| `bool` | `Bool` |
| `num` | `BigInt` (always ≥ 0) |
| `int` | `BigInt` |
| `:(32)word`, `:(64)word` | `UInt`, `UInt64` |
| `(A)list` | `@list.List[A]` (`NIL`, `CONS`) |
| `(A)option` | `Option[A]` (`NONE`, `SOME`) |
| `A # B` | `(A, B)` |
| `A -> B` | `(A) -> B` |

| HOL constants | MoonBit |
|---|---|
| `T`, `F`, `~`, `/\`, `\/`, `==>`, `COND`, `=` | `true`, `false`, `!`, `&&`, `\|\|`, `!a \|\| b`, `if`, `==` |
| numerals, `SUC`, `PRE`, `+`, `-`, `*`, `DIV`, `MOD`, `EXP`, `<`, `<=`, `>`, `>=` | `BigInt` arithmetic; `-` truncates at 0, `n DIV 0 = 0`, `n MOD 0 = n` |
| `int_of_num`, `num_of_int`, `int_neg`, `int_abs`, `int_add`, `int_sub`, `int_mul`, `div`, `rem`, `int_pow`, `int_lt`, `int_le`, `int_gt`, `int_ge` | `BigInt` arithmetic; `div`/`rem` are Euclidean (`0 <= rem < abs n`), `m div 0 = 0`, `m rem 0 = m`; `num_of_int` aborts on a negative |
| `word`, `val`, `word_add`, `word_sub`, `word_mul`, `word_neg`, `word_not`, `word_and`, `word_or`, `word_xor` | wrapping `UInt`/`UInt64` operations; `word n` is `n mod 2^k` |
| `word_shl`, `word_ushr`, `word_ishr` | shifts; a shift by `k` or more gives 0 (or the sign, for `word_ishr`) |
| `word_udiv`, `word_umod` | unsigned; by zero gives 0 and the dividend |
| `word_ult` … `word_uge`, `word_ilt` … `word_ige` | unsigned and signed comparisons |
| `word_zx`, `word_sx` | between 32 and 64 bits |

Other library functions (`APPEND`, `MAP`, `LENGTH`, `MIN`, …) are not in
the table: extract them from their definitions like any other.

## Not supported yet

- Numeral and `SUC` patterns (`f 0 = … /\ f (SUC n) = …`): the extractor
  rejects them. Write the function with `if` instead, or add the pattern
  translation, with differential tests.
- `match` and `function` terms (`_MATCH`, `_FUNCTION`), and lambdas over
  tuples (`\(x, y). …`).
- Word widths other than 32 and 64, `real`, sets.
- `Eq` bounds come from the equalities a function makes and from those its
  callees need. A case this misses is a MoonBit compile error, never wrong
  code.

## The tests

`extract_test.mbt` extracts about 30 definitions to
`__snapshot__/sample.mbt`: list functions (some from the `lists` library),
functions on a recursive datatype, word functions, two functions defined
by well-founded recursion, and selectors that reach every entry of the
table. `sample/generated.mbt` is a link to that file, so the package
`sample` compiles exactly what the extractor produced. The test then runs
each compiled function on sample inputs and checks the result against HOL
`compute` on the same call (458 checks). It also checks that the
extractor rejects input it cannot vouch for.

`tautology_test.mbt` extracts the verified tautology checker of HOL
Light's tutorial ("HOL as a functional programming language"): the
formula type `Ite`, `norm` (nested well-founded recursion), `taut`,
`tautology` and `holds`, with `MEM` from the `lists` library. The output
is `__snapshot__/tautology.mbt`, compiled as the package `tautology`. The
tutorial proves `TAUTOLOGY: ∀ e, tautology(e) == (∀ v, holds(v, e))`. The
test checks the extracted `tautology` and `norm` against `compute` on 146
calls, and checks `tautology` against brute force over `holds` on 2000
pseudo-random formulas and on the tutorial's 6-atom example. `norm` is
exponential in the worst case, so the random formulas have depth at most 4.

After changing the extractor, run `moon test -u` on this package to update
the snapshots. If the new output changes `sample`'s interface so that the
test no longer compiles, cut the differential test out, update the
snapshot, then put the test back.

`compute` in hol-light.mbt uses a lot of stack on wasm-gc: about a hundred
reduction steps, or a term of a few hundred nodes (a list of five 64-bit
words), overflows it. So the samples are small, and each call to it
makes one number.
