# Frontier Strike (`SOP-22` Unlock on `math0#291`): Modularity (`formal-conjectures`) & Hasse–Weil Functional Equation from the 1,405-Module Core

Read-only feasibility + exact Lean bridge derivation (do NOT push, do NOT run `gh`, NEVER write to or modify `$HOME/Projects/expedition/scratch/portals/bsd_further_1337/repo/.lake/` or any file inside `bsd_further_1337/repo`).

## Context
`Foundation-0/math0#291` (`T3_VERDICT=SOUND_GENUINE`, 5/5 CI GREEN in 29m46s) extracted a self-contained 1,405-module subset of `bsd-further` (`1446e4a`) containing:
- `OAI.NumberTheory.RankCircuits.LT.Coda.modularity : XL.Modularity` (closed modularity of every elliptic curve `E : WeierstrassCurve ℚ` with `[E.IsElliptic]`, 0 extra premises!),
- `OAI.NumberTheory.RankCircuits.XL.Classic.Cadence.fe` (entire completed L-function `completed f` satisfying `completed f (2 - s) = w * completed f s`, `#print axioms = [propext, Classical.choice, Quot.sound]`),
- `OAI.NumberTheory.BSD.AtlasEuler` + `HasseWeilRat.lean` (exact Euler-factor agreement with Mathlib `E.LSeries` at ALL good and bad primes).

## Two Concrete Frontier Bridge Targets
Inspect (read-only):
- `$HOME/Projects/expedition/scratch/portals/math0_pr291/scout_fc/ModularityConjecture.lean` (from `google-deepmind/formal-conjectures` `main`),
- `$HOME/Projects/expedition/scratch/portals/bsd_further_1337/repo/` (READ-ONLY!) around `XL/Modularity.lean`, `XL/Classic/Cadence.lean`, `XL/Classic/Stages.lean`, `XL/Classic/Atlas.lean`, `LT/Coda.lean`, `BSD/AtlasEuler.lean`, `BSD/RADCOM/C09/Energy/Analytic.lean`, and the `math0#291` wrapper in `$HOME/Projects/expedition/scratch/portals/math0_pr291/`.

Answer BOTH questions with surgical Lean-kernel precision (no handwaving, cite exact file:line & exact Lean definitions!):

### Target A: `google-deepmind/formal-conjectures` `Wikipedia/ModularityConjecture.lean` (`modularity_conjecture`)
1. Read `scout_fc/ModularityConjecture.lean` in full. Check EVERY definition in its statement (`IsNormalisedEigenform`, `CuspForm (Gamma0 N) 2`, `E.ap p`, `a_[p] f`, `p ∤ N`, `E : WeierstrassCurve ℚ`, `[E.IsElliptic]`, or `WeierstrassCurve ℤ`?).
   - Especially check the affine-vs-projective point count convention in `E.ap p` (`p - #affine` vs `p + 1 - #projective` — note `#projective = #affine + 1` so `p - #affine = p + 1 - #projective`! Verify whether there is ANY discrepancy or edge case at `p = 2, 3`, bad reduction, non-integral models, etc.!).
2. Check what `A.Strong` in `XL/Modularity.lean` actually supplies (`N : ℕ`, `f : CuspForm (Gamma0 N) 2`, Hecke eigenform / newform / Fourier coefficients `a_n(f)`, level `N` divisibility vs bad primes of `E`).
3. Give a hard, honest verdict: `DIRECT_BRIDGE` / `NEAR_BRIDGE` (exact missing lemmas + estimated Lean LOC) / `OBSTRUCTED` (exact definitional or mathematical obstruction, e.g., if `formal-conjectures` uses an unproved/different Mathlib `CuspForm` or `HeckeOperator` definition vs `bsd-further`'s `CuspForm`).
4. If `DIRECT_BRIDGE` or clean `NEAR_BRIDGE` (`<= 200` LOC adapter inside the same 1,405-module closure), write the exact Lean bridge file draft to `$HOME/Projects/expedition/scratch/portals/math0_pr291/ModularityBridgeDraft.lean` AND test-elaborate it cleanly using an isolated temp command against `bsd-further`'s read-only build (NEVER writing into `bsd_further_1337/repo`!) OR verify exact type compatibility!

### Target B: Hasse–Weil Functional Equation for Mathlib `E.LSeries` (`Λ(E, 2 - s) = w * Λ(E, s)`, `w ∈ {-1, 1}`)
1. Check `Cadence.fe` (`XL/Classic/Cadence.lean:67`), `Energy/Analytic.lean`, and `XL/Classic/Stages.lean` to determine:
   - Does `A.Strong` already supply `fricke N f = -w • (f : ℍ → ℂ)` with `w = 1 ∨ w = -1` (or `w^2 = 1`)?
   - Does `completed f s` equal `(√N / (2π))^s * Γ(s) * L(E, s)` (or exact explicit archimedean factor `(N : ℂ) ^ (s / 2) * (2 * π) ^ (-s) * Complex.Gamma s * L s`) on `Re(s) > 3/2`, where `L s = E.LSeries s`?
   - Notice: if `∃ N : ℕ, 0 < N ∧ ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ (∀ s, 3/2 < s.re → L s = E.LSeries s) ∧ (∀ s, Λ(N, L, 2 - s) = w * Λ(N, L, s))` holds ENTIRELY inside the 1,405-module `math0#291` closure with ZERO extra premises beyond `(E : WeierstrassCurve ℚ) [E.IsElliptic]` and ONLY `[propext, Classical.choice, Quot.sound]`, that is a **genuine, non-vacuous Hasse–Weil Functional Equation theorem** over $\mathbb{Q}$!
   - Apply T3 adversarial vacuity check: confirm `N` is the actual level of the modular form (not a trivial `N=1` hack), `L` is genuinely entire and agrees with Mathlib `E.LSeries` on `Re(s) > 3/2`, `Λ` is genuinely non-zero (since `|L(4)| ≥ 1/3`), and honestly note whether `N` is proved equal to the exact arithmetic conductor of `E` or is the modular level `N > 0` whose prime support / local factors match `E`.
2. If feasible inside the 1,405-module closure, write the exact Lean theorem + proof draft to `$HOME/Projects/expedition/scratch/portals/math0_pr291/HasseWeilFEDraft.lean` and typecheck/replay it (read-only against `bsd_further_1337/repo`, zero modifications to `bsd_further_1337/repo`!).

## Output
Write a crisp `<=30` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_PR291_MODULARITY_FE_BRIDGE.md` (plus full technical report `PR291_MODULARITY_FE_REPORT.md` if needed) containing:
- Exact verdicts for Target A (`ModularityConjecture`) and Target B (`HasseWeilFE`),
- Exact Lean theorem signatures & `#print axioms` if typechecked,
- Any exact obstructions or missing lemmas (with file:line citations),
- `3× R4` verification status if any Python audit script was run.
