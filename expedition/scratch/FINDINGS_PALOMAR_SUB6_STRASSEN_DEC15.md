# Findings Digest — Palomar Submission #6 (`strassen-converse`)

- **Target:** `Foundation-0/math0`, branch `palomar/strassen-converse` (0 new repos; `main` untouched; branched off PR `#106` merge `f4331b22e0d04e86fdf0863d43276fcff5f7b0ec`, preserving `2026-12-13` discovery commit `3f92aaac0f61d024afe4b95bfe074c9d70dfcb5c`).
- **Submission Commit SHA:** `7de84f70e81c5034dd36358c085ca7a14d7758ab` (`project_path: studies/strassen-positivstellensatz-converse`, 25 tracked files, 9 Lean 4.36.0 `module` files, 6,469 LOC, 465,259 B).
- **Exact Scope:** Finite-profile (`Z2Semiring`, `TensorProfile`), finite rational move-cone, and fixed finite-power (`r : Nat`) catalytic Strassen Positivstellensatz converses + constructive rational Farkas duality + benchmarks (`mm222`, `I_N ⊗ derange3`, Pareto `19 ≤ a, b`) + 5 sharpness obstructions (never claims infinite-dimensional real asymptotic Strassen).
- **Zero Custom-Type Trust Gap:** `Challenge.lean` (`280 L`, `19,663 B`, 0 imports, `trust_level: "high"`) exposes 20 theorems over core `Init` (`Nat`/`Int`/`Rat`/`Fin`/`Bool`); `Bridge.lean` proves ordered-field equivalence `RatQ ≃ Rat`.
- **Verified Theorems & Axioms:**
  - `20/20` exported theorems (`StrassenConverse.*`): `concrete_semirings_valid` uses `[propext, Quot.sound]`; 19 others use `[propext, Classical.choice, Quot.sound]` (`Classical.choice` solely from `Init.Data.Rat`).
  - Constructive core (4 modules: `RatQ`, `FarkasStrong`, `StrassenConverse`, `SumOrGapStrassenBraid`): `260` authored theorems / `1,016` kernel decls strictly `[propext, Quot.sound]` (`0` `Classical.choice`); `373` authored / `1,410` local decls across all 7 modules strictly within `[propext, Classical.choice, Quot.sound]`.
  - Exact `Expr` + 88 local dep parity between `Challenge` and `Solution`; `leanchecker --fresh Solution` RC=0.
- **3-Kernel Live Palomar Preflight (100% GREEN):** `https://github.com/Foundation-0/math0/actions/runs/49500920723` (`status: "pass"`, `0` warnings, `0` errors; `canonical_olean_sha256: 9e77ba03f33c78b2482d293631fccd5354fd9ac2267dec8283ab5e2d8f47702e`; `con-ron --verified` `3,355` decls `rc=0`; `nanoda_bin` `accepted` `rc=0`; `licensee` `Apache-2.0` match).
- **Self-Contained CI (100% GREEN):** `https://github.com/Foundation-0/math0/actions/runs/49500920171` (`scripts/check.sh`: 6 steps incl. 3-mode Python R4 `-I -B`/`-I -O -B`/`-I -B -W error`, `24/24` semantic mutants killed, C11 `-O3` & ASan/UBSan byte-identical SHA-256 `9639073025227ef1ad06f8e03d2ba1c3b6070ade9d16d139d858c167342c9281`).
- **Blinded EU RO Audit (`vibe` / `mistral-large-4-0`):** `PASS_WITH_MINOR_NOTES` (`0` blockers; 1 actionable clarity note on explicit C11 invocation in `scripts/check.sh` Step 6 resolved prior to commit; report: `verification/reports/BLINDED_EU_VIBE_AUDIT_STRASSEN_PALOMAR_DEC15.md`).
- **Hygiene & Form Sheets:** `aletheia audit-check --safety-scan --include-host-hygiene` + `--lean-audit` = `PASS` (`0` findings). Ready-to-paste form sheets (1-paragraph 5-sentence `apros` `Notes`):
  - `palomar-submissions/06_strassen_converse.md`
  - `scratch/PALOMAR_SUBMISSION_6_FORM_FIELDS.md`
