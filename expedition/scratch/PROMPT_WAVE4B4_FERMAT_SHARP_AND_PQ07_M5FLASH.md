You are a Lean 4 formalization engineer building TWO surgical, standalone Lean 4 unlock modules derived from our Wave 4A-1 SOP-27 Why-Peel (`WAVE4_SUMMARY.md`).

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks`
DO NOT modify anything inside `../repo/` (read-only)! Write new `.lean` files ONLY inside `astra_unlocks/` and compile `.olean` outputs into `astra_unlocks/.verify/4.36.0/`.

Lean environment (exact v4.36.0 — ALREADY COMPILED):
```bash
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
LEAN_BIN="$LEAN_SYSROOT/bin/lean"
LEANCHECKER="$LEAN_SYSROOT/bin/leanchecker"
P="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake"
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/.verify/4.36.0"
MATH0_SP="[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0/studies/strassen-positivstellensatz-converse"
export LEAN_PATH="$OUT:$P/build/lib/lean"
for d in "$P"/packages/*/; do export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"; done
export LEAN_PATH="$LEAN_PATH:$MATH0_SP/.lake/build/lib/lean:$LEAN_SYSROOT/lib/lean"
```

### Target 1 — `FermatSharp.lean` (Tightened Explicit Fermat's Last Theorem Threshold!)
- Read `../repo/src/Theorems/Fermat.lean` and the proof file it calls (`FermatEquation.lean` — find exact path with `rg -n "2\^2\^89|12\*0\+89" ../repo/src/`).
- Read `Astra/Rational.lean` (already compiled in `$OUT/Astra/Rational.olean`!).
- Notice `WAVE4_SUMMARY.md`: `FermatEquation.lean:19-22` proves `fermat_last_theorem` for `n > 2^(2^89) + 6` using `abc_explicit` at `n = 0` (`12*0+89 = 89`).
- Write `FermatSharp.lean` importing `Astra.Rational` (plus whatever Mathlib/repo modules `FermatEquation.lean` needs) proving:
  * **`FermatSharp.fermat_last_theorem_sharp`**: for every natural number `n > 2 ^ (2 ^ 84) + 6` and positive integers `x y z : ℕ` (`0 < x`, `0 < y`, `0 < z` — matching `Theorems.Fermat`'s exact signature!), `x ^ n + y ^ n ≠ z ^ n`!
  * Verify `0` `sorry`/`admit`/`axiom`/`native_decide`, compile to `$OUT/FermatSharp.olean`, run `#print axioms FermatSharp.fermat_last_theorem_sharp` (must be subset of `[propext, Classical.choice, Quot.sound]`), and run `"$LEANCHECKER" FermatSharp` (must exit 0!).

### Target 2 — `PQ07SquareObstruction.lean` (Law-5 Stage A→B Bare Theorem Purely in `math0` Language!)
- Read `PQ07TightMoves.lean` and `SeedCatalytic.lean` and check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0/studies/strassen-positivstellensatz-converse/` (specifically `StrassenPositivstellensatz` imports used by `PQ07TightMoves.lean`).
- Write `PQ07SquareObstruction.lean` importing ONLY `PQ07TightMoves` / `StrassenPositivstellensatz.*` (ZERO imports from `../repo/` or `New.Seed`! Pure `math0`-native!).
- Formalize the bare-form catalytic square obstruction directly in `StrassenPositivstellensatz`:
  * Given any `TensorProfile` preorder and any monotone multiplicative functional (or profile witness) separating `a` and `b` strictly, prove:
    1. A clean characterization of tight catalytic moves and strict catalytic obstruction (`catalytic_square_obstruction` / `not_catalytic_of_strict_separator`) without needing `New.Seed` — `New.Seed` only provides one concrete instance of the separator hypothesis!
    2. Keep it as constructive as possible (target `[propext, Quot.sound]` if feasible, or at most `[propext, Classical.choice, Quot.sound]`).
  * Compile to `$OUT/PQ07SquareObstruction.olean`, run `#print axioms`, AND run `"$LEANCHECKER" --fresh PQ07SquareObstruction` (must exit 0!).

### Deliverables
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/WAVE4B4_SUMMARY.md` (STRICTLY `<=28` lines) containing:
- Exact theorem signatures, file paths, line counts, SHA-256 hashes,
- Exact `#print axioms` output and `leanchecker` exit codes (`RC=0`) for BOTH `FermatSharp` and `PQ07SquareObstruction`.
