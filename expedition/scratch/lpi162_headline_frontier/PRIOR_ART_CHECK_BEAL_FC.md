# Prior-Art Check: Beal / Fermat–Catalan (read-only, 2026-12-19)

## 1. Foundation-0/math0 — last 30 PRs (open + merged)
- 30 PRs listed (#164–#195, created 2026-12-18 → 2026-12-19). Mostly Erdős-problem,
  covering-system, and site PRs. No PR titled Beal, Fermat–Catalan, Brocard, Hall,
  Pillai, or Silverman/Wieferich.
- **PR #190 (OPEN, 2026-12-18) `feat/abc-erdos-closures-and-sharpened-bound` IS directly
  related.** Adds `studies/abc-erdos-closures/` (Lean 4.36.0, builds on `lsernau/abc-lean`):
  - `lean/FermatCatalanBealFromAbc.lean` (144 lines): ABC-conditional Fermat–Catalan/Beal
    **finiteness** — theorem `FermatCatalanBealFromAbc` takes ABC as an explicit hypothesis.
  - `lean/FCBridge.lean`: applies conditional proof to upstream `Theorems.abc` ( PR body
    states this is "exactly as strong as that theorem"; PR does not prove abc itself).
  - Also sharpened explicit ABC constant (`lean/Astra/*.lean`, 9 modules) and ABC-conditional
    Erdős #936/#977/#367/#935/#393/#364 closures. All conditional on abc.
- No unconditional Beal or Fermat–Catalan result found in math0's last 30 PRs.

## 2. openai/math (public, Lean, created 2026-10-06; latest push 2026-12-15)
- **Family 385 "Beal's conjecture and powerful progressions" CLAIMS TO PROVE BEAL's
  CONJECTURE, UNCONDITIONALLY** (CONTENTS.md; `lean/docs/385.md`):
  - Preprints (2026-12-14): `preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/`,
    plus Erdős–Mollin–Walsh / powerful-progressions, adelic comparison / arithmetic tensor
    geometry, and spectral height inequalities papers.
  - Lean proof (added in merged PR #9, commit 2026-12-15T07:37:17Z):
    `lean/OAI/NumberTheory/Beal/Main.lean` theorem `OAI.NumberTheory.Beal.conjecture`:
    ∀ a b c x y z, 0<a,b,c, 3≤x,y,z, a^x+b^y=c^z → ∃ prime p dividing a, b, c.
    Proof uses spectral inequality + signature-family descent/exclusions (imports
    `Edwards.Main`, `Mordell.Signature34`, `Klein.Signature347`).
  - `lean/OAI/NumberTheory/Beal/GCD.lean`: gcd formulation (adapted from google-deepmind/
    formal-conjectures). `lean/OAI/NumberTheory/Beal/FermatLastTheorem.lean`: derives FLT
    from Beal via Mathlib's coprime-base reduction.
  - Comparator stub `lean/ComparatorChallenges/Beal.lean` still has `sorry` (placeholder;
    solution module is `OAI.NumberTheory.Beal.GCD` per `Beal.json`).
  - docs/385.md also notes a solution of the **signed rational Catalan equation** (only
    9−8=1) and Nagell–Ljunggren — i.e. Catalan-adjacent, not Fermat–Catalan per se.
- **abc conjecture**: preprint `preprints/The-abc-conjecture-December-11-2026/paper.pdf`
  (explicit bounds via effective Vojta; claims abc over every fixed number field) and a
  large Lean tree `lean/OAI/NumberTheory/ABC/` (`Main.lean` states: ∀ε>0 ∃K_ε, coprime
  a+b=c → c < K_ε·rad(abc)^(1+ε)). No `lean/docs` entry for abc found.
- No files found for Brocard, Hall, Pillai, or Silverman/Wieferich in openai/math.
- openai/math PRs are collaborator-only; recent merged PRs are bulk manuscript drops (#5–#9).

## 3. Bottom line
- Unconditional Beal "proof" exists only in openai/math (family 385, Dec 2026, Lean
  formalized); math0 has only abc-conditional Fermat–Catalan/Beal finiteness (PR #190, open).
