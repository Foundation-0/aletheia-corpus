# Blinded Independent EU RO Sharpness Pre-Audit — `packages/kahler-schur-ptkrein` (`Foundation-0/continuum@palomar/kahler-schur`)

- **Date (UTC):** `2026-12-15`
- **Track / Task:** `EXP-PALOMAR-SUB7-KAHLER-SCHUR-1` (`PQ-08`)
- **Reviewer:** Independent EU external peer (`vibe` / `mistral-large-4-0`, read-only mode `--thinking low --enabled-tools read_file`, zero shell/write tools, zero model/vendor/CLI/internal identifiers in snapshot or prompt)
- **Snapshot:** Staged read-only (`chmod -R a-w`) snapshot of `packages/kahler-schur-ptkrein/` (excluding `.lake/` and `__pycache__/`), root `LICENSE`, and `.github/workflows/{palomar-preflight,ci}.yml` (pre-verified `0` internal-ID/host-path/secret matches; deleted post-verdict)
- **Verdict:** **`PASS_WITH_MINOR_NOTES`** (`0` blockers, `3` minor notes; valid cosmetic note #1 resolved prior to commit)

---

## Verbatim Blinded Reviewer Findings

1. **`VERDICT`:** `PASS_WITH_MINOR_NOTES`
2. **`BLOCKERS`:** None.
3. **`MINOR_NOTES`:**
   1. `packages/kahler-schur-ptkrein/scripts/check.sh:18` — step banner said `"all 7 internal KahlerSchurPTKrein modules"` while the `LAKE_SERIAL` loop listed 8 (`Defs`, `GaussInt`, `KahlerSchur`, `SingularAssociator`, `CholeskyDD`, `PTKrein`, `Bridge`, `KahlerSchurPTKrein`). Cosmetic only; `formalization.yaml` correctly counts 9 package modules. Suggested rewording to `"all internal KahlerSchurPTKrein modules"`.
   2. `packages/kahler-schur-ptkrein/Challenge.lean:1-300` — file sits exactly at the `300`-line / `23,996`-byte cap (`<= 32 KiB` holds with `~8.7 KiB` headroom). Within contract, zero line headroom for future edits.
   3. `packages/kahler-schur-ptkrein/scripts/check.sh:296-308` (step 6/6) depends on `verification/verify_kahler_schur_ptkrein.py` and `verification/test_kahler_schur_ptkrein_r5.py`, which were outside the 10-file prompt list; Lean-side checks (steps 1–5) were fully confirmed in-snapshot.
4. **`AUDIT_SUMMARY`:**
   - **A. Sharpness & non-vacuity:** All 28 statements in `Challenge.lean` are non-vacuous; every hypothesis that could cause vacuity is guarded (`hd : 0 < d`, `hd : d ≠ 0`, `hne`, `hv : v ≠ 0`, `hNonNull`). Spot-checked mathematics verified exact: `kahler_uncertainty_2x2_psd_iff` (`Ω₀₁² ≤ 4(g₀₀g₁₁ − g₀₁²) ⟺ PSD`), `kahler_schur_lagrange_sos`, `octahedron_bargmann_product` (`(1+i)⁸ = 16`, `(1+i)⁴ = -4`), `pt2_unbroken_metric_posdef_iff` (`0 < κ ∧ γ² < κ²`), `pt2_broken_metric_indefinite_iff` (`κ² < γ²`), and `ep2_dark_mode_and_defective_iff` (`H² = (κ² - γ²)I`). Non-vacuity and sharpness witnesses verified: `dark_mode_berry_leakage_witness_4x4` (`Bridge.lean:946-975`, explicit 4×4 witness with `U = V = (1,0) ≠ 0` and `ΔΩ₀₁ = -2`) and `cholesky_dd_nonvacuity_and_sharpness` (3 acceptance witnesses + 2 positive-diagonal refusal witnesses with negative quadratic-form vectors).
   - **B. Zero custom-type trust gap:** `Challenge.lean` has zero imports, `300` lines / `23,996` bytes, defines everything on `Int × Int`, `(Int × Int) × Int`, and `Fin n`; lines 1–161 are byte-identical to `KahlerSchurPTKrein/Defs.lean` (enforced by `scripts/check.sh` step 3), and `Solution.lean` restates all 28 signatures verbatim delegating to `Bridge.*`. Arithmetic encodings verified (`ziMul`/`ziConj`, `qiEq`, `zInner`/`zQuad`, `clearedSchur`, `hLdlt`, `pseudoHerm`, `parityEta2`/`ptHam2`/`ptMetric2`). No hidden axioms or definition drift.
   - **C. Scope fidelity:** `README.md`, `formalization.yaml`, and `ATTRIBUTION.md` state all five scope boundaries consistently (exact finite-dimensional $\mathbb{Z}[i]/\mathbb{Q}(i)$ algebra vs analytic Hilbert/Kähler manifolds; finite 8-triangle Bargmann product vs continuous Chern integral; certificate verification vs Bareiss elimination; single-step intertwining vs functor laws; split 2D bound incomparable to standard bound). Prior art cited accurately as background; counts (`28` exported theorems, `9` modules, `1,334` local declarations, axioms `[propext, Quot.sound]`) internally consistent.
   - **D. Registry contract:** `comparator.json`, `formalization.yaml` (`v0.4`), `scripts/check.sh`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), root `LICENSE` (`Apache-2.0`), and workflows align cleanly.
   - **E. Hygiene:** Zero leaked host paths, zero secrets, zero TODO/placeholder prose, zero `sorry`/`native_decide`/`axiom`/`set_option` in proof sources.

---

## Resolution Actions Taken Prior to Commit

1. **Minor Note #1 (Resolved):** Updated `packages/kahler-schur-ptkrein/scripts/check.sh:18` banner to `step "1/6  lake build (Challenge, Solution, and all KahlerSchurPTKrein modules)"`.
2. **Minor Note #2 (Acknowledged — Within Contract):** `Challenge.lean` is `300` lines (`<= 300` target) and `23,996` bytes (`<= 32 KiB`), enforced automatically by `scripts/check.sh` step 3.
3. **Minor Note #3 (Verified Independently):** `verification/verify_kahler_schur_ptkrein.py` and `verification/test_kahler_schur_ptkrein_r5.py` pass full 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=0`, `0` bare `assert`s, `12/12` test groups, `20` files / `10` `.lean` files / `294` public theorems inventoried) in `scripts/check.sh` step 6/6.
