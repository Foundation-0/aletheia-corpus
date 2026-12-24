# PR Anatomy Cheat Sheet (≤30 lines)

## google-deepmind/formal-conjectures
- PR #10780: Google CLA **PASSED** (`cla/google` SUCCESS). But it touches `OEIS/54767.lean`, not ErdosProblems.
- Style template (PR #10594, `936.lean`): adds `erdos_936.variants.two_pow_add_one_of_abc` — the **2^n+1** variant, not n!±1.
- Tag format: `@[category research solved, AMS 11]`; abc passed as explicit `(habc : ∀ ε, ...)` hypothesis; name pattern `erdos_N.variants.<x>_of_abc`.
- File skeleton: Apache-2.0 "Copyright 2025 The Formal Conjectures Authors" header, `module`, `public import FormalConjecturesUtil`, `@[expose] public section`, `namespace Erdos<N>`.
- Local sorries: `364.lean` → `erdos_364`, `erdos_364.variants.strong`; `398.lean` → `erdos_398` (Brocard, `{4,5,7}`); `208.lean` → `erdos_208.parts.i/.ii`, `.variants.log_bound` (all `sorry`).
- **COLLISIONS (open PRs, same files):** #10608 adds `erdos_364.variants.finite_of_abc`; #10609 adds `erdos_398.variants.finite_of_abc`; #10791 edits `398.lean`; #10607 adds `weak_hall_conjecture.variants.of_abc` in `Wikipedia/Hall.lean`; #10604 adds many `erdos_644.variants.*`. Avoid those exact names/files or coordinate.
- Clean targets: `208.lean`, `616.lean`, `FermatCatalan` (no conflicting PRs found).

## facebookresearch/atlas-lean
- Merged Erdős PRs: #43511 (ErdosStrongPrime, MathlibExt/), #27575 (Erdos–Rado, WantedExt/), plus a VivienCabannes batch edit of Erdos*.lean + provenance JSONs.
- Header: Meta copyright block ("license found in the LICENSE file in the root directory"), `module`, `public import ...`, `@[expose] public section`.
- Unproven statements use **`theorem_wanted`** (Batteries.Util.ProofWanted), never `sorry`.
- PR must also update: `blueprint/links/<Area>.jsonl`, roadmap `.md`, `scripts/taxonomy.json`, `scripts/wiki-sync.json`, `provenance/formal-math-sync.d/**`.
- Style: Mathlib style guide (linters in lakefile.toml); citations via `docs/references.bib` + `Source:` paragraph in docstring; namespaces named after math, not task ids.

## lsernau/abc-lean
- Astra→upstream map: Count→`New/Vojta/Abc/AuxiliaryPolynomial`; Defs/GluedSystem/Pullback→`New/WittVanishing/Gluing/`; OnLine→`New/Vojta/Abc/WittVanishingOnLine`; Range→`New/WittVanishing/Range`; Rational→`New/Vojta/Abc/Rational`; Slope→`New/Vojta/Abc/SlopeOne`; Vanishing→`New/WittVanishing/Main`.
- `2^2^(12*n+89)` lives in: `New/Vojta/Abc/Rational.lean`, `Theorems/Abc.lean`, `Theorems/AbcNumberField.lean`.
- `2^2^89+6` lives in: `Theorems/Fermat.lean`, `Theorems/Bridge/FermatEquation.lean`. `Szpiro/Rational.lean` has neither constant.
- **Divergence:** `Astra/Rational.lean` uses `2^2^(23*n/2+84)` instead of upstream `2^2^(12*n+89)` — reconcile before in-place PR.
