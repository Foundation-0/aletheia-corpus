[FRONTIER_SCIENCE / Palomar #8 Formalization Wave 2 — Complete Universal Bala Theorem B in Pure-Init Lean 4.36.0]
Hard constraints:
- PRIV=0, H4 (0 Claude), 0 chabi/ access, 0 internal IDs (`Track *`, `EXP-*`, `LPI-*`, `SOP-*`, `AUDIT-*`) or host paths (`[REDACTED_SECRET:unix_home_path]`) in Lean files.
- Build directly on top of your verified Wave-1 package in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bala_full_lean/` (`116` public theorems, `0` sorry, `0` warnings, `leanchecker --fresh RC=0`).
- Lean toolchain: `leanprover/lean4:v4.36.0`, Pure-`Init` ONLY (ZERO Mathlib, `0` sorry, `0` warnings; keep axioms strictly `[]` or `[propext]` only — ZERO `Classical.choice`, ZERO `Quot.sound`!).
- Serialize all `lake build` & `leanchecker --fresh` invocations with `flock /tmp/lean_build.lock` (NEVER pass `-j 1` to Lean v4.36.0 `lake build`).

Mission (finish within 19 minutes — close the remaining gaps toward full universal Theorem B `iff`!):
1. **Priority 1 (COMPLETE UNIVERSAL SUFFICIENCY — ALL SIGNED `m ∈ ℤ`, `n ≥ 1`, PRIME `p ≥ 5`, `r ≥ 1`):**
   - You already proved `c = 0` (all `s, m, n, p, r`), `c = -4` at `m = 0` (all `s`), signed reflections, and prime-power half-block sums.
   - Now close **general signed `m ∈ ℤ` for `c = -4, s = 1`** (`∀ m : Int, ∀ p ≥ 5 prime, n r ≥ 1, p^(3*r) ∣ (v m 1 (n*p^r) (-4) - v m 1 (n*p^(r-1)) (-4))`) AND **general signed `m ∈ ℤ` for `c = -4, s = 2`** (`∀ m : Int, ∀ p ≥ 5 prime, n r ≥ 1, p^(3*r) ∣ (v m 2 (n*p^r) (-4) - v m 2 (n*p^(r-1)) (-4))`) with ALL hypotheses discharged!
2. **Priority 2 (COMPLETE GENERAL NECESSITY & FULL `iff`):**
   - Once Priority 1 builds with `0` sorry and `leanchecker --fresh RC=0`:
   - Prove **rational numerator/perturbation necessity**: for any rational `c = a / b` (`b ≥ 1`, `gcd(|a|, b) = 1`) with `c ≠ 0` and `c ≠ -4`, there exist `m, n, r` and prime `p ≥ 5` violating `p^(3*r)` divisibility (combine your already-proved denominator prime `p ≥ 5` obstruction + the remaining `b ∈ {1, 2, 3, 2^u 3^v}` perturbation cases!).
   - Prove **$c = -4, s ≥ 3$ general necessity**: prove the clean conditional theorem (`∀ s ≥ 3, ∀ p prime, s < 2*p → p ≤ s → p ≥ 5 → ...` violating `p^3` at `r=1`) AND if time permits, include Erdős's short elementary Pure-`Init` proof of Bertrand's postulate to discharge the witness prime `p ∈ (s/2, s]` for all `s ≥ 10` (combining with your already-proved `s ∈ 3..9` exclusions for a **100% unconditional universal `iff` theorem**!).
3. **Verification & Honesty Gate (MANDATORY):**
   - Run `flock /tmp/lean_build.lock lake build` (`0` errors, `0` warnings, `0` sorry).
   - Run `#print axioms` on EVERY top-level theorem and `flock /tmp/lean_build.lock "$HOME/.local/bin/leanchecker" --fresh` (`RC=0`).
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bala_full_lean/FINDINGS.md` with exact theorem names, exact universal quantifiers proved, exact `#print axioms` counts, and honest statement of any remaining gap (if any!).
   - Write a <=15-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bala_full_lean_w2_receipt.txt`.
