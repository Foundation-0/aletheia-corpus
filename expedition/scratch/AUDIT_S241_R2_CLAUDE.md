# R2 Blinded Audit: `s241_audit`

**Scope and method:** I read all 19 files in the snapshot. I did not run anything, as you instructed. So I did not rebuild the Lean code, recompute the SHA-256 hashes, run `#print axioms` output or the tests, or re-run `--check`. Every finding below comes from reading the code against the verifier's logic.

## Verdict: `PASS WITH FINDINGS`

## Counts: `0 Critical / 0 High / 0 Medium / 7 Low`

### Checklist results

1. **PSD/PD/inertia:** Passes.
   - `schur_psd2` (`s241_taylor_ad_core.py:235-245`) implements the full relation: symmetric, a≥0, c≥0, det≥0.
   - `schur_pd2` is correct, because a≥0 and det>0 together force a>0.
   - Core inertia (determinant and trace) matches the oracle's inertia (built from PSD tests on m and −m) in every det=0 case, including the zero matrix and the a=0 boundary.
   - The corpus (`verify…:422-464`) checks results against both the oracle and hard-coded expected values.
2. **Division parity:** Passes.
   - Core recurrence s₂ = (w₁² − w₀w₂)/w₀³ equals Lean's `recipNumer`/w₀³ and the oracle's Neumann sum, and the oracle re-multiplies to confirm its result.
   - A zero constant term is refused on both sides: `div_zero_c0` and `oracle_div_zero_c0`.
   - The non-constant denominator `DAG_R` is checked at integer and fractional points, and at the pole x=2.
3. **Epoch guard:** Passes.
   - Python: `epoch_fresh` (core:363-375) requires every issued epoch to be below `next_epoch`, and `epoch_issue` advances the counter exactly once.
   - `epoch_combine_mul` requires both towers to share one epoch and that epoch to be live.
   - Lean has matching theorems: `fresh_epoch_not_issued`, `issue_epoch_*` and `combine_*_none`.
   - R5 probes cover reusing an issued epoch, an epoch above the counter, and combining at a popped epoch.
4. **Lean:**
   - All 57 exported names are pinned in `comparator.json`, and all 12 `lean/` files are hashed.
   - `quad_eval_c0/c1/c2` are derived by unfolding `sadd`/`smul` on seeded series, so they are not definitional restatements.
   - I found no `sorry`, `native_decide`, `ac_rfl`, Mathlib, `Classical` or `axiom` in the sources, and `lake-manifest.json` lists no packages.
   - All 8 Challenge definitions are used by the 6 bridges.
   - The `#print axioms` check requires the exact list in the exact order and rejects any line it can't parse, so it fails closed.
5. **Verifier/R5:**
   - The AST audit bans floats, `/`, `**`, `%`, dunder access and stray imports, and allows `//` only inside `bareiss_det_int`.
   - R5 includes real `0.1` float probes: `make_ser(0.1,…)` and `bareiss_det_int(((0.1,0),…))`.
   - I found no host paths in the JSON or Markdown files.
   - All numbers in the report match the verdict file: 57 theorems, 6 bridges, 63 axiom lines, 12 hashed files, 12 corpus matrices, 49 R5 probes.

## Findings

- **R2-L1 (oracle not fully independent for rational DAGs):** When the denominator isn't constant, the oracle falls back to `_oracle_grad_hess_series` (`oracle_s241_independent.py:234-250, 256-261`). That path uses the same seeded-series and polarization method as the core (`s241_taylor_ad_core.py:167-181`). Only the reciprocal step is computed independently, so the `r` and `r_frac` Hessians are not cross-checked against a truly separate method.
- **R2-L2 (oracle PSD test copies the core):** `oracle_psd2` (`oracle:279-286`) uses the same a/c/det test as `schur_psd2` (`core:235-245`), and `oracle_inertia2` builds on it. The test is mathematically correct, but its independence comes only from hard-coded expected values in the corpus.
- **R2-L3 (Lean doesn't cover the full PSD relation or inertia):** `schur2_psd` and `schur2_obstruction` (`lean/S241/SchurInertia.lean:45-75`) require 0<a. Nothing in Lean proves the a=0 boundary, the reverse direction (PSD ⇒ a,c,det ≥ 0), or anything about inertia, despite the module's name. The full relation in core:235-270 is backed only by Python.
- **R2-L4 (Lean epoch model is loosely connected):** `strictInc` and `strictInc_head_lt` (`lean/S241/EpochRegion.lean:28-31, 111-114`) are never linked to `issueEpoch`. `issueEpoch` prepends, so the issued history is descending and `strictInc` would return false on it. There is also no single theorem saying "a stale tower at a popped epoch can't combine with a fresh-epoch tower"; it only follows by chaining `fresh_epoch_not_issued` and `combine_diff_epoch_none`. Separately, `epoch_lift_const` (core:341-345) and `liftConst` don't check that the target epoch is live.
- **R2-L5 (statement pin is self-referential, and the comparator config doesn't fit an external comparator):**
  - `comparator.json:2-3` names `solution_module: "S241"`, but `lean/S241.lean:7-11` imports none of the submodules.
  - The definitions in `S241.Challenge` don't share names with `theorem_names`, so a standard external comparator could not use this config.
  - The statement check (`verify_s241_eshkol_taylor_ad.py:233-277`) only compares the sources against a pin generated from those same sources.
  - The extraction regex only matches lines starting `^theorem`, so declarations with attributes or `protected` would be skipped. This can't let a pinned theorem slip through, because a missing pinned name fails the check, but it is fragile.
- **R2-L6 (loose version check):** `verify…:292-295` accepts any output containing `"version 4.36.0"`, so a pre-release such as `4.36.0-rc1` would also pass. It should match the version exactly.
- **R2-L7 (report is not machine-checked):** `--check` re-derives `STAGE1_VERDICT.json` but never reads `STAGE1_REPORT.md`. The claims at `STAGE1_REPORT.md:23-25` (tests in 3 modes, mutation kill rate, workspace hygiene) and the verdict hash at line 46 can't be reproduced from the verdict. The wording at line 8 also mixes up the 6 bridges with the 5 `nonvacuity_*` theorems (one per module).

**Remaining risk (not a finding):** The claim that every theorem uses only `propext` and `Quot.sound` depends on how `omega`, `simp` and `decide` elaborate under Lean 4.36.0. Only the live `#print axioms` check enforces it, and I could not run that here.
