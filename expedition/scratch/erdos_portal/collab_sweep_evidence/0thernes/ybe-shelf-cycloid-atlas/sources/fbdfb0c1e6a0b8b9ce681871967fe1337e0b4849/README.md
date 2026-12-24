# The Yang–Baxter, Shelf, and Cycloid Equational Implication Atlas

[![Build Standard v1.2.0](https://img.shields.io/badge/build%20standard-v1.2.0-1B3B6F)](docs/build-standard.md)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20zero--Mathlib-065F46)](lean/lean-toolchain)
[![Six Kernels](https://img.shields.io/badge/Lean%20kernels-6%2F6%20PASS-065F46)](dist/six_kernel_report.json)
[![Theorems](https://img.shields.io/badge/verified%20theorems-42%2C864-1B3B6F)](lean/YBEAtlas.lean)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/license-Apache--2.0%20%2F%20CC--BY--4.0-4C72B0)](LICENSE)

Constructive, zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formalization and polyglot computational atlas resolving **37,356 of 37,632 (99.27%)** equational implication pairs across Left Self-Distributive Shelves ($\mathcal{S}$), Rump Yang–Baxter Cycloids ($\mathcal{C}$), and Medial Magmas ($\mathcal{M}$) — **42,864 verified theorems** independently checked across **six distinct Lean kernels** — bridged to exact Yang–Baxter $H^2_{\mathrm{YB}}$ cohomology, 4-qubit Moonlab braid entanglement, and QGTL Fubini–Study quantum geometry.

> **Epistemic Status:** Preprint — **Not peer reviewed**. `0 / 2,000` external grand Mega-Atlas problems are claimed retired; Tao ETP Problem 8.1 is unconditionally closed *inside all Left Self-Distributive shelves $\mathcal{S}$* (zero axioms), while its general finite magma case remains open. Floating-point Moonlab/QGTL/Eshkol measurements are explicitly tagged `numerical_approximation`.

---

## Visual Overview

| Three-Universe Equational Phase Atlas (1,871 Cross-Universe Phase Flips) | Exact $H^2_{\mathrm{YB}}$ Cohomology, 4-Qubit Entanglement & QGTL Metric |
| :---: | :---: |
| ![Three-Universe Phase Atlas](docs/media/fig1_three_universe_phase_atlas.png) | ![Cohomology and Quantum Geometry](docs/media/fig2_retraction_cohomology_quantum.png) |

| Laver Table $A_5$, Gateva-Ivanova Threshold ($n=8$), & QRNG Null | Polyglot & Six-Kernel Verification Architecture |
| :---: | :---: |
| ![Laver and Thresholds](docs/media/fig3_laver_and_thresholds.png) | ![Six-Kernel Pipeline](docs/media/fig4_polyglot_six_kernel_pipeline.png) |

---

## Headline Results

1. **Three-Universe Equational Implication Atlas (`37,356 / 37,632 = 99.27%`):**
   - **Shelves ($\mathcal{S}$, `Law024`):** `2,362` proved + `10,143` refuted = `12,505 / 12,544` (`99.69%`), `39` open, `84` SCCs, `191` Hasse covers, chain height `9`.
   - **Rump Cycloids ($\mathcal{C}$, `Law026`):** `3,056` proved + `9,253` refuted = `12,309 / 12,544` (`98.13%`), `235` open, `82` SCCs, `191` Hasse covers, chain height `9`.
   - **Medial Magmas ($\mathcal{M}$, `Law028`):** `1,922` proved + `10,620` refuted = `12,542 / 12,544` (`99.98%`), `2` open, `98` SCCs, `231` Hasse covers, chain height `9`.
   - **Cross-Universe Phase Transitions:** `1,871` law pairs flip truth value across $\{\mathcal{S}, \mathcal{C}, \mathcal{M}\}$.
2. **Constructive Rump Bijection & Finite-vs-Infinite Separation:** Zero-axiom bijection (`ConstructiveNonDegCycleSet ↔ InvolutiveNonDegYBE`), constructive proof of Rump's Finite Non-Degeneracy Theorem on `Fin n` (zero `Classical.choice`), and explicit infinite degenerate counterexample `x ◇ y = y + max 0 (-x)` on `Int`.
3. **Shelf–Cycloid Collapse & Sharpness:** `Rack ∧ Cycloid → 2-Reductive ∧ Medial ∧ LeftPerm`, `Irretractable ∧ Rack ∧ Cycloid → Singleton` (0 axioms), and `Fin 3` non-trivial Quandle–Cycle-Set witness proving faithfulness is sharp.
4. **Gateva-Ivanova--Vendramin Threshold (`n = 8`):** Exhaustive `Fin 2` retractability, minimal indecomposable irretractable order-4 cycle set, zero-axiom `Fin 8` Vendramin refutation, and CaDiCaL UNSAT exhaustion across `n = 2..7` (`14.95 s`).
5. **Laver Tables & Hall–Zassenhaus Order-81:** General uniqueness `laver_table_unique_all_n` for ALL `N ≥ 2` with exact periods `(1, 2, 4, 4, 8)` for `A_1..A_5`; zero-brute-force algebraic polynomial proof of the order-81 commutative Moufang distributive quasigroup over $\mathbb{F}_3^4$.
6. **Unconditional Resolution of Tao ETP Problem 8.1 inside $\mathcal{S}$:** Zero-axiom proof of `IsShelf → Equation677 → IsIdempotent → Equation255` matching `EquationalTheories_677_255.lean` verbatim, with order-5 Alexander quandle non-vacuity and order-7 medial non-idempotent sharpness.
7. **Yang–Baxter 2-Cocycle Cohomology & Quantum Geometry:** Exact Lean 4 phase-braid invariance (`phaseTwistedYBE_holds`), C++23 dual-prime exact `H^2_YB`, Tsotchke Moonlab 4-qubit entanglement climbing monotonically to maximal `2.000` bits as `dim H^2` contracts (`16 → 6 → 3`), QGTL Fubini–Study `tr(g)` jumping `5.87×` and `det(g)` jumping `13.71×` with vanishing Berry curvature (`|Ω_12| < 10^{-11}`), Eshkol autodiff stationary point at `θ = π`, and pre-registered QRNG-vs-PRNG paired benchmark honestly confirming the null (`p_Holm = 0.634`).

---

## Quickstart & Usage Examples (Clean Clone Verification)

```bash
# 1. Build all 42,864 zero-Mathlib Lean 4.35.0 theorems (no Mathlib download required!)
cd lean && lake build

# 2. Verify all 43 headline theorems use ZERO Classical.choice and ZERO forbidden axioms
lake env lean VerifyAxioms.lean

# 3. Run the 6-kernel independent verification harness + live negative tamper test
cd .. && python scripts/verify_lean_six_kernels.py

# 4. Run the full 15-test differential, regression, and fuzzing pytest suite
pytest -v tests/test_ybe_atlas_suite.py

# 5. Run the interactive quickstart demonstration
python examples/quickstart_demo.py
```

One-word task runner equivalents: `pwsh scripts/dev.ps1 build`, `test`, `verify`, `audit`, `paper`.

---

## 5-Second Axiom Verification (`dist/AXIOMS.txt`)

Verbatim output of `lake env lean VerifyAxioms.lean` (`21` zero-axiom theorems, `22` strictly within `[propext, Quot.sound]`, **zero `Classical.choice`**, verified programmatically by `scripts/check_readme_axioms.py`):

```text
<!-- AXIOMS_START -->
'YBEAtlas.rumpMap_nondeg_involutive_ybe' does not depend on any axioms
'YBEAtlas.rumpMap_cycleSetOfYBE' does not depend on any axioms
'YBEAtlas.rump_finite_nondegeneracy' depends on axioms: [propext, Quot.sound]
'YBEAtlas.rump_infinite_separation' depends on axioms: [propext, Quot.sound]
'YBEAtlas.rump_infinite_ybe_right_degenerate' depends on axioms: [propext, Quot.sound]
'YBEAtlas.shelfYBE_iff_isShelf' does not depend on any axioms
'YBEAtlas.rack_and_cycleSet_collapses_to_twoReductive_and_medial' does not depend on any axioms
'YBEAtlas.irretractable_rack_and_cycloid_collapses' does not depend on any axioms
'YBEAtlas.quandle_and_cycleSet_nontrivial_witness' does not depend on any axioms
'YBEAtlas.retract_isCycloid' depends on axioms: [Quot.sound]
'YBEAtlas.cycleSet_fin2_retractable' depends on axioms: [propext]
'YBEAtlas.minimal_irretractable_n4' depends on axioms: [propext, Quot.sound]
'YBEAtlas.vendramin_gateva_ivanova_refutation_n8' does not depend on any axioms
'YBEAtlas.laver_table_unique_all_n' depends on axioms: [propext, Quot.sound]
'YBEAtlas.laverA5_period_eq_8' depends on axioms: [propext]
'YBEAtlas.laverA2_separates_from_rack_cycloid_medial' does not depend on any axioms
'YBEAtlas.zassenhaus81_separates_ld_comm_from_medial' depends on axioms: [propext, Quot.sound]
'YBEAtlas.ld_equation677_implies_idempotent' does not depend on any axioms
'YBEAtlas.ld_equation677_implies_equation255' does not depend on any axioms
'YBEAtlas.etp677_order5_shelf_witness' does not depend on any axioms
'YBEAtlas.etp677_order7_nonidemp_medial_witness' does not depend on any axioms
'YBEAtlas.phaseTwistedYBE_holds' depends on axioms: [propext, Quot.sound]
'YBEAtlas.coboundary_is_ybe2Cocycle' depends on axioms: [propext, Quot.sound]
'YBEAtlas.cs4Irretr_nontrivial_cocycle' depends on axioms: [propext, Quot.sound]
'YBEAtlas.atlas_phase_transition_landmarks' depends on axioms: [propext, Quot.sound]
'YBEAtlas.Challenge.rump_finite_nondegeneracy_contract' depends on axioms: [propext, Quot.sound]
'YBEAtlas.Challenge.rump_infinite_separation_contract' depends on axioms: [propext, Quot.sound]
'YBEAtlas.Challenge.irretractable_rack_and_cycloid_collapses_contract' does not depend on any axioms
'YBEAtlas.Challenge.quandle_and_cycleSet_sharpness_contract' does not depend on any axioms
'YBEAtlas.Challenge.cycleSet_fin2_retractable_contract' depends on axioms: [propext]
'YBEAtlas.Challenge.gateva_ivanova_refutation_n8_contract' does not depend on any axioms
'YBEAtlas.Challenge.laver_table_unique_all_n_contract' depends on axioms: [propext, Quot.sound]
'YBEAtlas.Challenge.zassenhaus81_separation_contract' depends on axioms: [propext, Quot.sound]
'YBEAtlas.Challenge.ld_equation677_resolution_contract' does not depend on any axioms
'YBEAtlas.Challenge.medial_equation677_nonidempotent_contract' does not depend on any axioms
'YBEAtlas.Challenge.ybe_2cocycle_braid_and_nontrivial_h2_contract' depends on axioms: [propext, Quot.sound]
'YBEAtlas.Challenge.atlas_phase_transition_landmarks_contract' depends on axioms: [propext, Quot.sound]
'YBEAtlas.adv_infinite_cycleSet_not_always_nondeg' depends on axioms: [propext, Quot.sound]
'YBEAtlas.adv_quandle_and_cycleSet_not_always_trivial' does not depend on any axioms
'YBEAtlas.adv_gateva_ivanova_strong_retractability_false' does not depend on any axioms
'YBEAtlas.adv_shelf_not_rack_not_cycloid_not_medial' does not depend on any axioms
'YBEAtlas.adv_steiner_distributive_quasigroup_not_medial' depends on axioms: [propext, Quot.sound]
'YBEAtlas.adv_medial_equation677_not_idempotent' does not depend on any axioms
<!-- AXIOMS_END -->
```

---

## Six-Kernel Independent Verification Summary

| # | Independent Kernel | Scope / Mode | Result | Wall Time |
|---|---|---|---|---|
| 1 | `lean.exe` (v4.35.0) | Full `lake build` (`42,864` theorems) | PASS | `29.4 s` |
| 2 | `leanchecker.exe` | `--fresh Solution` & `YBEAtlas` | PASS | `64.0 s` / `66.1 s` |
| 3 | `leanchecker-paranoid.exe` | `--fresh Solution` | PASS | `80.5 s` |
| 4 | `con-leche.exe` (verified Rust) | `--verified` (`101,649` declarations) | PASS | `15.3 s` |
| 5 | `con-ron.exe` (arena Rust) | `--verified` (`101,649` declarations) | PASS | `9.1 s` |
| 6 | `nanoda_bin.exe` (independent Rust) | `103,088` declarations, `0` TC errors | PASS | `60.8 s` |

---

## Repository Map & Governance

- `lean/` — Zero-Mathlib Lean 4.35.0 formalization (`YBEAtlas/`, `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean`, `STATEMENT_FIDELITY.md`)
- `engines/` — Polyglot discovery & verification engines: `zig_miner/`, `c_oracle/`, `asm_x64/`, `cpp_graph/`, `rust_prover/`, `eshkol/`, `quantum_tsotchke/`
- `paper/` — 13-page AMS-LaTeX white paper (`main.tex`, `refs.bib`, `figures/fig1..4.pdf`) compiling with zero warnings
- `dist/` — Frozen PDF (`Donahue_2026_ybe_shelf_cycloid_atlas.pdf`), clean-room `arxiv_submission.tar.gz`, verbatim `AXIOMS.txt`, `six_kernel_report.json`
- `docs/` — Architecture, benchmarks, configuration, FAQ/glossary, threat model, ADRs (`0001`–`0004`), and three full hardening cycle reviews (`docs/reviews/`)
- Governance & Scientific Integrity: [CLAIMS.md](CLAIMS.md) · [LIMITATIONS.md](LIMITATIONS.md) · [FALSIFIABILITY.md](FALSIFIABILITY.md) · [REPLICATION.md](REPLICATION.md) · [PREREGISTRATION.md](PREREGISTRATION.md) · [DEVIATIONS.md](DEVIATIONS.md) · [SECURITY.md](SECURITY.md) · [CITATION.cff](CITATION.cff)

## Maintenance & License

- **Maintenance Status:** Active research release (`v1.0.0`, 2026-12-03).
- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID `0009-0006-8168-9648`; `0_0@0thernes.art`).
- **Licensing:** Apache-2.0 for code and Lean proofs ([LICENSE](LICENSE)); CC-BY-4.0 for manuscripts, figures, and documentation ([LICENSE-DOCS](LICENSE-DOCS)).
