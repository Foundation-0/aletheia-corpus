You are **Wave-2 Strike A** (`LPI-162`): Formalize and fresh-verify **Silverman's Quantitative Non-Wieferich Primes Theorem (1909 open problem!)** in Lean 4 (`v4.36.0`) directly on top of our local pre-built `abc-lean` checkout!

Working directory for your deliverables: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/wieferich/` (create it).
Complete in <= 480 seconds.

## References (Read ONLY the relevant sections fast!)
1. Read the Silverman / Strike 1 section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/hunt/REPORT_HEADLINE_HUNT.md`.
2. Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/Theorems/Abc.lean` (for exact `Theorems.abc` & `Theorems.abc_explicit` signatures) and check `PrimeFactors.lean` (ensure zero duplication!).

## Fast Lean Compilation (DO NOT RUN `lake build` ON MATHLIB!)
Use the ALREADY-BUILT `.olean` cache in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`:
```bash
dest=$(mktemp -d)
export LEAN_PATH="$dest:$(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo && lake env printenv LEAN_PATH)"
lean +leanprover/lean4:v4.36.0 -o "$dest/WieferichCount.olean" WieferichCount.lean
leanchecker +leanprover/lean4:v4.36.0 --fresh -v WieferichCount
```
Verify `0 sorry`, `0 admit`, `0` custom `axiom`s (`#print axioms` shows ONLY `propext`, `Classical.choice`, `Quot.sound` — note clearly that it imports `Theorems.Abc` from `abc-lean@6b1a33c`).

## Targets in `WieferichCount.lean`
1. **Main Headline Theorem 1 (`infinitely_many_non_wieferich`):**
   For every integer/natural base $a \ge 2$, the set of non-Wieferich primes `{p : ℕ | p.Prime ∧ ¬ p ∣ a ∧ ¬ p ^ 2 ∣ a ^ (p - 1) - 1}` is infinite (`Set.Infinite`).
2. **Main Headline Theorem 2 (`silverman_non_wieferich_lower_bound`):**
   Explicit quantitative Silverman lower bound: for every base $a \ge 2$, past an explicit threshold $X_0(a)$ (derived from `Theorems.abc_explicit 1`), the count $W_a(X)$ of non-Wieferich primes $p \le X$ satisfies
   `W_a(X) ≥ Real.log X / (12 * Real.log a)` (or the exact tight explicit constant from the proof — state the exact constant honestly!).
3. If time allows, also prove a clean corollary for base `a = 2` (`infinitely_many_non_wieferich_base2`) and verify the numerical threshold/constants with a small zero-bare-assert `3x R4` Python sanity script `verify_wieferich_threshold.py`.

## Required Deliverables (Write Early!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/wieferich/WieferichCount.lean` (compiled & `leanchecker --fresh` PASS!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/wieferich/SUMMARY_WIEFERICH.md` (**STRICTLY <= 25 lines**: exact theorem names/signatures, `lean` + `leanchecker --fresh` exit codes, `#print axioms`, SHA-256, honest Law-4 scope noting `Theorems.Abc` dependency).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/strikes/wieferich/receipt.txt` (5 lines).
