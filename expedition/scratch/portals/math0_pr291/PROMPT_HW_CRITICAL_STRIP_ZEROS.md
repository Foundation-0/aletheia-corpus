# Frontier Hasse–Weil Strike (`SOP-22`): Critical Strip Confinement, Exact Simple Trivial Zeros, and Zero-Multiplicity Symmetry for Every Elliptic Curve over `ℚ`

**STRICT RULES:** Do NOT push, do NOT run `gh`, NEVER modify `$HOME/Projects/expedition/scratch/portals/bsd_further_1337/repo` or its `.lake/`! Build/verify strictly against the warm read-only Lean 4.34.1 cache in `$HOME/Projects/expedition/scratch/portals/math0_pr291/pr291_repo/studies/bsd-further-transfers/hasse-weil/` (writing ONLY into `$HOME/Projects/expedition/scratch/portals/math0_pr291/`).

## Context
In `$HOME/Projects/expedition/scratch/portals/math0_pr291/HasseWeilFEDraft.lean` and `HasseWeilParityDraft.lean` (shipped in `Foundation-0/math0#294`), we proved and `leanchecker -v`-verified (using ONLY 1,378 OAI modules, zero modularity premise beyond `(E : WeierstrassCurve ℚ) [E.IsElliptic]`):
- Entire `L : ℂ → ℂ` with `∀ s, 3/2 < s.re → L s = E.LSeries s`,
- Entire removable completion `Lambda N L` (`1 < N`) with `Lambda N L (2 - s) = w * Lambda N L s` (`w = 1 ∨ w = -1`),
- Analytic root-number parity `(-1 : ℂ) ^ analyticOrderNatAt L 1 = w` and `w = -1 → L 1 = 0`.

## New Frontier Target: `HasseWeilZerosDraft.lean` (Zero Extra OAI Modules!)
Prove and `leanchecker -v`-verify ALL FOUR of the following theorems for every `(E : WeierstrassCurve ℚ) [E.IsElliptic]` (zero `sorry`, zero custom axioms, `-DautoImplicit=false -DwarningAsError=true`, `#print axioms = [propext, Classical.choice, Quot.sound]`):

1. **Right Half-Plane Zero-Free Region (`LSeries_ne_zero_of_three_halves_lt`):**
   - For every `s : ℂ` with `3 / 2 < s.re`, **`L s ≠ 0`** AND **`Lambda N L s ≠ 0`**!
   - Proof path: check how `E.LSeries` / `LSeries A.tune s` has an absolutely convergent Euler product on `Re(s) > 3/2` (`EulerProduct` in Mathlib or `bsd-further`'s `AtlasEuler` / `Song.lean` — check if the finite-product / `tprod` Euler product formula with nonzero local factors `(1 - a_p p^{-s} + ε_p p^{1-2s})⁻¹ ≠ 0` is already available or short to prove from `A.Strong` + `|a_p| ≤ 2√p` / Hecke bound!). Verify carefully what bound on `a_p` gives `‖a_p p^{-s} - ε_p p^{1-2s}‖ < 1` on `Re(s) > 3/2` (note: Hasse bound `|a_p| ≤ 2√p` gives `2 p^{1/2 - σ} + p^{1 - 2σ}`; at `p = 2, σ > 3/2`, `2·2^{-1} + 2^{-2} = 1.25 > 1` so you MUST factor the local quadratic `1 - a_p X + p X² = (1 - α_p X)(1 - β_p X)` with `|α_p| = |β_p| = √p` so `|α_p p^{-s}| = p^{1/2 - σ} < 2^{-1} = 1/2 < 1`!! THAT's why `Re(s) > 3/2` works cleanly at EVERY prime including `p = 2`, whereas naive triangle inequality fails at `p = 2`!).
   - Also check `1337isnot1337/bsd-further`'s `XL/Classic/Song.lean` / `BSD/AtlasEuler.lean` — it may ALREADY prove `LSeries A.tune s ≠ 0` or the local Euler factor factorization on `Re(s) > 3/2`!

2. **Left Half-Plane Non-Vanishing of `Lambda` & Critical Strip Confinement (`lambda_ne_zero_outside_critical_strip`):**
   - By `Lambda N L (2 - s) = w * Lambda N L s` (`w = ±1`):
     - For `s.re < 1 / 2`, `(2 - s).re > 3 / 2`, so **`Lambda N L s ≠ 0`**!
     - Combining with `s.re > 3 / 2`: **Every zero of `Lambda N L` lies in the closed critical strip `1 / 2 ≤ s.re ∧ s.re ≤ 3 / 2`!**
     ```lean
     Lambda N L s = 0 → (1 / 2 : ℝ) ≤ s.re ∧ s.re ≤ 3 / 2
     ```

3. **Exact Classification & Simplicity of ALL Trivial Zeros of `L` in `Re(s) < 1/2` (`trivial_zeros_iff` & `trivial_zero_simple`):**
   - For every `k : ℕ`, `-(k : ℂ)` has `Re = -k < 1/2`, so `Lambda N L (-(k : ℂ)) ≠ 0`, while `Complex.Gamma` has a simple pole at `-(k : ℂ)` (residue `(-1)^k / k! ≠ 0`, i.e., `(s + k) * Gamma s → (-1)^k / k!` as `s → -k`, or `Gamma_inv` has a simple zero at `-k`!).
   - Therefore:
     - **`L (-(k : ℂ)) = 0`** AND **`analyticOrderAt L (-(k : ℂ)) = 1`** (simple zero at every `s = 0, -1, -2, ...`, AND we even get the exact non-zero derivative `deriv L (-(k : ℂ)) ≠ 0`!),
     - **Converse in `Re(s) < 1/2`:** for every `s : ℂ` with `s.re < 1 / 2`,
       ```lean
       L s = 0 ↔ ∃ k : ℕ, s = -(k : ℂ)
       ```
       (because away from `-ℕ`, `Complex.Gamma s ≠ 0` and `(√N / (2π))^s ≠ 0` so `Lambda N L s = archFactor N s * L s ≠ 0 ⇒ L s ≠ 0`!).

4. **Global Zero-Multiplicity Reflection Symmetry (`analyticOrderAt_lambda_reflect`):**
   - For ALL `s : ℂ`, `Lambda N L (2 - s) = 0 ↔ Lambda N L s = 0` AND **`analyticOrderAt (Lambda N L) (2 - s) = analyticOrderAt (Lambda N L) s`** (finite at every `s : ℂ` since `Lambda N L 4 ≠ 0`!).

## Verification
1. Write `$HOME/Projects/expedition/scratch/portals/math0_pr291/HasseWeilZerosDraft.lean`.
2. Compile with Lean `4.34.1` (`-DautoImplicit=false -DwarningAsError=true`) against the warm `pr291_repo` cache, run `leanchecker -v HasseWeilZerosDraft` (exit 0), verify `#print axioms` on ALL exported theorems = `[propext, Classical.choice, Quot.sound]`, and confirm ZERO extra OAI modules outside the 1,405-module `math0#291` closure!
3. Write a concise `<=30` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_HW_CRITICAL_STRIP_ZEROS.md` with exact theorem signatures, `#print axioms`, `leanchecker` exit code, and honest scope notes.
