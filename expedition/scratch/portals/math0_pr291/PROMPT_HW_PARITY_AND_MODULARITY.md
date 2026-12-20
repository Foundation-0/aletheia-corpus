# Frontier Hasse–Weil Strike (`SOP-22`): Analytic Parity Theorem & Full Repaired Width-1 Modularity Theorem from the 1,378-Module Core

**STRICT RULES:** Do NOT push, do NOT run `gh`, and NEVER modify `$HOME/Projects/expedition/scratch/portals/bsd_further_1337/repo` or its `.lake/`! Build/verify strictly using the separate dependency cache in `$HOME/Projects/expedition/scratch/portals/math0_pr291/pr291_repo/studies/bsd-further-transfers/hasse-weil/` (writing new draft files ONLY into `$HOME/Projects/expedition/scratch/portals/math0_pr291/` and typechecking via isolated read-only commands, just like `HasseWeilFEDraft.lean`!).

## Context
In `$HOME/Projects/expedition/scratch/portals/math0_pr291/HasseWeilFEDraft.lean`, we already proved and `leanchecker`-verified (Lean 4.34.1, `[propext, Classical.choice, Quot.sound]`, 1,378 OAI modules, ZERO modularity premise!):
```lean
theorem Math0.HasseWeilFE.functionalEquation (E : WeierstrassCurve ℚ) [E.IsElliptic] :
  ∃ N : ℕ, 0 < N ∧ ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∃ L : ℂ → ℂ,
    (∀ z, AnalyticAt ℂ L z) ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
    (∀ s, Lambda N L (2 - s) = w * Lambda N L s)
```
plus `certified` (`N > 1`, exact bad-prime support, entire `L` and `Λ`, `1/3 ≤ ‖L 4‖`, `Λ(4) ≠ 0`, and all four width-1 coefficient laws!).

## Two New Frontier Theorems to Prove & `leanchecker`-Verify (Zero Extra Modules!)

### Target 1: Analytic Root-Number Parity Theorem & Forced Central Vanishing for Every Elliptic Curve over `ℚ`
Write `$HOME/Projects/expedition/scratch/portals/math0_pr291/HasseWeilParityDraft.lean` proving (with ONLY `(E : WeierstrassCurve ℚ) [E.IsElliptic]` — ZERO external modularity premise, ZERO sorries, `[propext, Classical.choice, Quot.sound]` only!):
1. **Forced Central Vanishing (`rootNumber_neg_one_vanishes`):**
   From `Lambda N L (2 - s) = w * Lambda N L s` at `s = 1`, if `w = -1`, then `Lambda N L 1 = 0` AND (because `Complex.Gamma 1 = 1 ≠ 0` and the archimedean factor `(√N / (2π))^1 ≠ 0` so `Lambda N L 1 = c * L 1` with `c ≠ 0`) **`L 1 = 0`**!
2. **Finite Analytic Order at `s = 1` & Equality of Orders:**
   Since `L` is entire and `‖L 4‖ ≥ 1/3 > 0`, `L` is not identically zero, so `analyticOrderAt L 1 ≠ ⊤` (`analyticOrderNatAt L 1` is well-defined and exact!). Moreover, since `Lambda N L s = archFactor N s * L s` on a neighborhood of `s = 1` with `archFactor N` analytic and nonzero at `s = 1`, **`analyticOrderAt (Lambda N L) 1 = analyticOrderAt L 1`**!
3. **Full Analytic Parity Theorem (`analyticOrder_parity`):**
   Using `Lambda N L (2 - s) = w * Lambda N L s` and the Taylor / `iteratedDeriv` expansion around `s = 1` (`(-1)^r * iteratedDeriv r Λ 1 = w * iteratedDeriv r Λ 1` where `r = analyticOrderNatAt L 1` and `iteratedDeriv r Λ 1 ≠ 0`!):
   ```lean
   (-1 : ℂ) ^ (analyticOrderNatAt L 1) = w
   ```
   (and equivalently `w = 1 → Even (analyticOrderNatAt L 1)` and `w = -1 → Odd (analyticOrderNatAt L 1)`!).
   Export a clean bundled theorem `Math0.HasseWeilParity.analyticParity` stating that for EVERY `(E : WeierstrassCurve ℚ) [E.IsElliptic]`, there exist `N > 1`, `w ∈ {1, -1}`, and entire `L : ℂ → ℂ` agreeing with `E.LSeries` on `Re(s) > 3/2`, satisfying `Lambda N L (2 - s) = w * Lambda N L s`, `analyticOrderAt L 1 ≠ ⊤`, `(-1 : ℂ) ^ (analyticOrderNatAt L 1) = w`, and `w = -1 → L 1 = 0`!

### Target 2: Standalone Repaired Width-1 Modularity Theorem (`Math0.ModularityRat.modularity_rat`)
Write `$HOME/Projects/expedition/scratch/portals/math0_pr291/ModularityRatDraft.lean` (or include cleanly alongside Target 1) proving the **repaired, mathematically sound, `ℚ`-isomorphism-invariant width-1 Modularity Theorem** for every `(E : WeierstrassCurve ℚ) [E.IsElliptic]`:
- Define cleanly (using Mathlib's `CuspForm (Gamma0 N) 2` and **width-1** `qExpansion 1`):
  - `IsNormalisedWidth1Eigenform` (normalized `a_1 = 1`, multiplicative on coprime indices, Hecke prime-power recurrence `a_{p^{k+2}} = a_p * a_{p^{k+1}} - p * a_{p^k}` for `p ∤ N`, `a_{p^{k+1}} = a_p * a_{p^k}` for `p ∣ N` — matching the exact four width-1 coefficient laws already checked in `HasseWeilFEDraft.lean:254–286`!),
  - `E.eulerAp p` defined via Mathlib's `ℚ`-invariant `E.LSeries` / `Padic` local polynomial trace (explicitly invariant under `ℚ`-isomorphism of `E`, fixing the `formal-conjectures` `E.ap` `ℚ`-rescaling defect!), AND prove that when `E` has good integral reduction mod `p`, `E.eulerAp p = (p : ℤ) + 1 - #(E_p(𝔽_p))` (projective point count)!
- Prove `Math0.ModularityRat.modularity_rat (E : WeierstrassCurve ℚ) [E.IsElliptic]`:
  `∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2), 1 < (N : ℕ) ∧ IsNormalisedWidth1Eigenform N f ∧ ∀ p : ℕ, p.Prime → (N : ZMod p) ≠ 0 → width1Coeff f p = E.eulerAp p` (plus agreement at bad primes via the local Euler polynomial!).

## Verification
1. Compile both draft Lean files against the read-only `pr291_repo` Mathlib/`bsd-further` Lean 4.34.1 cache (NEVER touching `bsd_further_1337/repo`).
2. Run `leanchecker` on both compiled modules AND `#print axioms` on every exported theorem — MUST be strictly `[propext, Classical.choice, Quot.sound]`, zero sorries, zero custom axioms, zero warnings!
3. Verify zero extra OAI modules beyond `math0#291`'s 1,405-module closure.
4. Write a concise `<=30` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_HW_PARITY_AND_MODULARITY.md` with exact theorem signatures, axiom lists, module counts, `leanchecker` exit codes, and honest scope notes.
