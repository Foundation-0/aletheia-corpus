# PR Anatomy Blueprint (read-only reconnaissance)

Date: 2026-12-18. No forks or PRs created. All `gh` calls read-only.

---

## 1. `google-deepmind/formal-conjectures`

### 1a. Our PR #10780 — CLA status: PASSED

`gh pr view 10780 -R google-deepmind/formal-conjectures --json statusCheckRollup,labels,comments`:

- Check run **`cla/google` = SUCCESS** (completed 2026-12-18T19:38:40Z). Google CLA **passed**.
- `check-changes` = SUCCESS; all `zizmor-*` scans SKIPPED.
- Bot comment from `google-cla` (19:16Z) initially requested CLA; user `ahrazzle` replied
  "CLA signed and branch updated to main" (19:39Z).
- **Scope warning:** PR #10780 touches only `FormalConjectures/OEIS/54767.lean`
  ("feat(OEIS/54767): link formal proof of a_5 = 781") — it does **not** touch `ErdosProblems/`.

### 1b. PR #10594 — exact style template for ErdosProblems (936.lean)

`gh pr diff 10594` touches `FormalConjectures/ErdosProblems/936.lean` only. It appends after
line 58 (the pre-existing `theorem erdos_936.variants.factorial_sub_one :
EventuallyNotPowerful (·! - 1) := by sorry`):

- **Which variant:** `2^n + 1`, **not** `n!±1`. New theorem:
  ```lean
  /--
  Assuming the *abc* conjecture (`ABC.abc.variants.lt_constant_mul`), $2^n + 1$ is powerful for
  only finitely many $n$.
  -/
  @[category research solved, AMS 11]
  theorem erdos_936.variants.two_pow_add_one_of_abc
      (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
      EventuallyNotPowerful (2 ^ · + 1) := by
  ```
- **Style rules observed:**
  - Tag format: `@[category research solved, AMS 11]` (solved + AMS class, comma-separated, no spaces around commas beyond one space).
  - abc assumption is an explicit `(habc : ...)` hypothesis parameter, with the full unfolded
    abc statement (not a named constant import) — docstring cites `ABC.abc.variants.lt_constant_mul`.
  - Name pattern: `erdos_<N>.variants.<descriptor>_of_abc`.
  - Proof body: private `have` lemmas first (`hprod_dvd`, `hrad_pow`), then `obtain ⟨K, hK⟩ := habc (1 / 2 : ℝ) ...`,
    `Filter.eventually_atTop` rewrite, `omega`/`positivity`/`norm_num` automation.

### 1c. Collision scan on target files (open + merged PRs)

| File | PR | State | Added declarations | Collision risk |
|------|-----|-------|--------------------|----------------|
| `ErdosProblems/364.lean` | #10608 "prove finiteness of consecutive powerful triples assuming abc" | OPEN | `erdos_364.variants.finite_of_abc` @[category research solved, AMS 11] | **HIGH** — same file, same `_of_abc` naming pattern |
| `ErdosProblems/398.lean` | #10609 "prove Overholt's finiteness theorem assuming abc" | OPEN | `erdos_398.variants.finite_of_abc` @[category research solved, AMS 11] | **HIGH** |
| `ErdosProblems/398.lean` | #10791 "mark the Brocard–Ramanujan conjecture as solved" | OPEN | category tag edit on `erdos_398` (+ `Subsets/FC100OpenSet1.lean`) | **HIGH** — same file |
| `ErdosProblems/208.lean` | — | — | no ErdosProblems/208 PR found (search hits were unrelated files) | LOW |
| `ErdosProblems/616.lean` | — | — | no direct PR found | LOW |
| `ErdosProblems/644.lean` | #10604 "uniformity monotonicity and EFKT92/FKW99 variants" | OPEN | `erdos_644.variants.mono_k`, `.one_left`, `.r_eq_three`, `.r_eq_four`, `.r_eq_five`, `.two_five` (+ `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Extremal.lean`) | MEDIUM — avoid these variant names |
| `FermatCatalan` | — | — | no PRs found | LOW |
| `Wikipedia/Hall.lean` | #10607 "prove weak Hall's conjecture assuming abc" | OPEN | `weak_hall_conjecture.variants.of_abc` @[category research solved, AMS 11] | **HIGH** — same file, same `_of_abc` suffix |

### 1d. Local `_sources/formal-conjectures` statement names & sorry status

Header block in every file (Apache-2.0):
```lean
/-
Copyright 2025 The Formal Conjectures Authors.
... Licensed under the Apache License, Version 2.0 ...
-/
module

public import FormalConjecturesUtil
```
then module docstring, `@[expose] public section`, `open ...`, `namespace Erdos<N>`.

- **`ErdosProblems/364.lean`** (namespace `Erdos364`, `open Nat`):
  - `erdos_364 : ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)` — `sorry`, `@[category research open, AMS 11]`
  - `erdos_364.variants.strong` (gap growth of powerful numbers) — `sorry`, `@[category research open, AMS 11]`
  - Docstring cites claimed proof [OAI26] (OpenAI preprint, not refereed).
- **`ErdosProblems/398.lean`** (namespace `Erdos398`, `open Nat`):
  - `erdos_398 : {n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7}` (Brocard) — `sorry`, `@[category research open, question, AMS 11]`
- **`ErdosProblems/208.lean`** (namespace `Erdos208`, `open Filter Real`):
  - `noncomputable def erdos208.s : ℕ → ℕ := Nat.nth Squarefree`
  - `erdos_208.parts.i` (`=O[atTop]` gap bound) — `sorry`, `@[category research open, question, AMS 11]`
  - `erdos_208.parts.ii` (logarithmic gap bound) — `sorry`, same tags
  - `erdos_208.variants.log_bound` — `sorry`, `@[category research open, AMS 11]`

---

## 2. `facebookresearch/atlas-lean`

### 2a. Recently merged external Erdős PRs

1. **#43511** (Deicyde, "State the Erdős primitive-set sum and Erdős-strong primes"):
   adds `MathlibExt/NumberTheory/ErdosStrongPrime.lean` (+45) and
   `MathlibExtTest/NumberTheory/ErdosStrongPrime.lean` (+57); modifies `graph/links/NumberTheory.jsonl`,
   a roadmap `.md`, `scripts/wiki-sync.json`.
2. **#27575** (akiezun, "State Erdős–Rado theorem"): adds `WantedExt/SetTheory/ErdosRadoWanted.lean` (+36);
   modifies `blueprint/links/SetTheory.jsonl`, roadmap md, `scripts/taxonomy.json`, `scripts/wiki-sync.json`.
3. **VivienCabannes PR** (title truncated): modifies ~10 `MathlibExt/NumberTheory/Erdos*.lean` files
   (3–7 lines each) plus matching `provenance/formal-math-sync.d/**/*.json` files.

### 2b. Anatomy of merged PR #27575 (small, complete diff inspected)

New file `WantedExt/SetTheory/ErdosRadoWanted.lean`:
```lean
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation
public import Mathlib.Logic.Function.Iterate

@[expose] public section

open Cardinal Order

namespace MathlibExt.SetTheory.InfinitaryCombinatoricsWanted

theorem_wanted partitionRelation_erdosRado {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {n : ℕ} (hn : 0 < n) : ...

end MathlibExt.SetTheory.InfinitaryCombinatoricsWanted
```
Key anatomy rules:
- **Copyright header**: Meta BSD-style block (NOT Apache) — "license found in the LICENSE file in the root directory".
- `module` + `public import` lines + `@[expose] public section`.
- Declared-but-unproven statements use **`theorem_wanted`** (from `Batteries.Util.ProofWanted`), not `theorem`/`sorry`.
- Docstring ends with a `Source:` paragraph (plain text, wiki generator parses it).
- **Every PR also updates registration files**: `blueprint/links/<Area>.jsonl` (adds `"object": [{"location": {"declaration": ...}}]`),
  `blueprint/roadmap/<Area>/.../<theorem>.md` (renames "Depends on" → "Expansion / Statement prerequisites"),
  `scripts/taxonomy.json` (maps `WantedExt/...` path → topic), `scripts/wiki-sync.json` (declaration → hash),
  and `provenance/formal-math-sync.d/...json` when syncing existing files.
- Namespace mirrors math, not file path: `MathlibExt.SetTheory.InfinitaryCombinatoricsWanted`.

### 2c. `docs/contributing/code-style.md` (first 40 lines)

- Lean code follows the [Mathlib style guide](https://leanprover-community.github.io/contribute/style.html);
  linters set in `lakefile.toml` enforce it.
- Use weakest typeclasses that suffice; name namespaces after the mathematics, never after a chapter/task id/theorem number.
- Citations: one BibTeX entry per cited edition in `docs/references.bib`, stable ASCII key, public `url` on its own line, versioned URL when pagination depends on version.
- Docstring citation format: keep exact section/theorem/page in parentheses, start a separate `Source:` paragraph:
  ```markdown
  Source: [L. Tóth, *Proofs, generalizations and analogs of Menon's identity: a survey*
  (§1.1, (1.2), p. 3)][toth2021menon].
  ```
- Copyright headers section begins at line ~40 (cut off — fetch rest before writing the PR).

---

## 3. `lsernau/abc-lean` — in-place diff blueprint

### 3a. Astra file → upstream source mapping (from each file's self-identifying header comment)

| Astra file | Header says variant of | Upstream path (repo/src/) |
|------------|------------------------|---------------------------|
| `Astra/Count.lean` | `New.Vojta.Abc.AuxiliaryPolynomial` | `New/Vojta/Abc/AuxiliaryPolynomial.lean` |
| `Astra/Defs.lean` | `New.WittVanishing.Gluing.Defs` | `New/WittVanishing/Gluing/Defs.lean` |
| `Astra/GluedSystem.lean` | `New.WittVanishing.Gluing.GluedSystem` | `New/WittVanishing/Gluing/GluedSystem.lean` |
| `Astra/OnLine.lean` | `New.Vojta.Abc.WittVanishingOnLine` | `New/Vojta/Abc/WittVanishingOnLine.lean` |
| `Astra/Pullback.lean` | `New.WittVanishing.Gluing.Pullback` | `New/WittVanishing/Gluing/Pullback.lean` |
| `Astra/Range.lean` | `New.WittVanishing.Range` | `New/WittVanishing/Range.lean` |
| `Astra/Rational.lean` | `New.Vojta.Abc.Rational` | `New/Vojta/Abc/Rational.lean` |
| `Astra/Slope.lean` | `New.Vojta.Abc.SlopeOne` | `New/Vojta/Abc/SlopeOne.lean` |
| `Astra/Vanishing.lean` | `New.WittVanishing.Main` | `New/WittVanishing/Main.lean` |

Import chains inside Astra: `Range→(Atlas.OrderWithModulus, Interpolant.Subrings, OneDenominator.Main)`;
`Defs→(Atlas.Basic, Gluing.PartitionOfUnity, Astra.Range)`; `GluedSystem→Astra.Defs`;
`Pullback→Astra.GluedSystem`; `Vanishing→Astra.Pullback`; `OnLine→(Astra.Vanishing, JetElimination.Main, Vojta.Abc.Chart)`;
`Count→Vojta.AuxiliaryPolynomial.Main`; `Slope→(Astra.OnLine, Astra.Count)`; `Rational→Astra.Slope`.
Each file starts with `-- Isolated Wave 3A variant of <upstream> (abc-lean, Apache-2.0).`

### 3b. Locations of `12*n+89` / `2^2^89` constants in upstream

| File | Lines | Constant |
|------|-------|----------|
| `New/Vojta/Abc/Rational.lean` | 21, 29, 55 | `2 ^ 2 ^ (12 * n + 89)` |
| `Theorems/Abc.lean` | 23, 33 | `Real.exp (2 ^ 2 ^ (12 * n + 89))` (in `abc` / `abc_explicit`) |
| `Theorems/AbcNumberField.lean` | 87 | `2 ^ 2 ^ (12 * n + 89) * (1 + log (finrank ℚ K)) ^ 2 ^ (6 * n + 31)` |
| `Theorems/Bridge/FermatEquation.lean` | 18–24 | `2 ^ 2 ^ 89 + 6` (`fermatLastTheoremFor_of_lt`) |
| `Theorems/Fermat.lean` | 9, 22, 25 | `2 ^ 2 ^ 89 + 6` (`fermatLastTheoremFor_of_lt`) |
| `Lib/Elliptic/Szpiro/Rational.lean` | — | does **not** contain the constant (naive-height of elliptic curves only) |

**Divergence alert:** `Astra/Rational.lean` uses a *different* explicit constant than upstream —
`2 ^ 2 ^ (23 * n / 2 + 84)` (docstring: `⌊23n/2⌋ + 84`) vs upstream `2 ^ 2 ^ (12 * n + 89)`.
Any in-place PR must reconcile which constant is canonical before editing `Theorems/Abc.lean`.
