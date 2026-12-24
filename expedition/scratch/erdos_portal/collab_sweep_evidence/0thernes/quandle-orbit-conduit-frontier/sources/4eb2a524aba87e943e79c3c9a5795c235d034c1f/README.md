<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Quandle Orbit-Series Frontier & QOSC-4 Conduit

Machine-checked Lean 4.35.0 resolutions of open finite quandle orbit-series problems linked directly to the physically fabricable **QOSC-4** non-circular, hollow-core, quadirectional quantum-topological conduit architecture.

[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(6%2F6%20kernels)-009E73.svg)](results/six_kernels_report.json)
[![Zero Mathlib](https://img.shields.io/badge/Mathlib-Zero%20deps-0072B2.svg)](lean/lake-manifest.json)
[![OEIS A181769](https://img.shields.io/badge/OEIS-A181769%20n%3D1..7-E69F00.svg)](data/quandle_tos_census_n1_7.json)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-56B4E9.svg)](LICENSE)

> **Preprint — Not peer reviewed.** Author: **Alexander Stephen Donahue** ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)), Independent Researcher, Spokane, WA, USA. Frozen 12-page AMS-LaTeX monograph: [`dist/Donahue_2026_Quandle_Orbit_Conduit_Frontier.pdf`](dist/Donahue_2026_Quandle_Orbit_Conduit_Frontier.pdf).

---

## Key Results at a Glance

1. **Complete Negative Resolution of Bonatto–Crans–Nasybullov–Whitney (2021) Question 5.25 Part 2 (`THEOREM_LEAN`):**
   For every $d \ge 2$, the superdiagonal rank-1 transvection conjugation quandle $Q_d \subset \mathrm{Conj}(\mathrm{UT}_d(\mathbb{F}_2))$ has exact cardinality $|Q_d| = (d-1)2^{d-2}$, is involutory, $2$-locally reductive ($k=2$), and quasi-trivial ($Q_d \in t\mathcal{OS}_2$, constant orbit-series depth $j=2$ for $d \ge 3$), yet has sharp reductivity degree $i(Q_d) = d - 1 \to \infty$ (`Palomar.track1_bcnw_question525_unbounded`). Plus an explicit 16-element $\mathrm{UT}_5(\mathbb{F}_2)$ witness with $(k, j, i) = (2, 3, 4)$ (`reference/oracle.py`; Question 5.25 Part 1 remains open in general).

> **Prior-Work Attribution (Track 1 / BCNW Question 5.25 Part 2):** An earlier public write-up by Danil Pokulevskii (`555tery`, 24 November 2026, [`555tery/quandle-orbit-series#14`](https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7133275995)) gave a negative answer to BCNW Question 5.25 Part 2 via the equivalent family of conjugacy classes of $I + E_{i,i+1}$ in $\mathrm{UT}_d(\mathbb{F}_2)$ (constant orbit-series depth $j = 2$, reductivity degree $d - 1$ for $d \ge 3$). The present repository provides an independent zero-Mathlib Lean 4.35.0 six-kernel formalization (`UTTransvection.lean`, `Palomar.track1_bcnw_question525_unbounded`).

2. **Complete Height $\le 2$ Resolution + Height-3 Twins for Li–Nasybullov–Yan (2026) Conjecture 1 (`THEOREM_LEAN` + `EXACT_ENUM`):**
   Proved unconditionally that $T_n$ and $T_{m,n}$ ($\forall m, n \ge 1$) are uniquely recognizable by their orbit series tree $\Gamma(Q)$ in $t\mathcal{OS}$, whereas **every** height-2 tree with $k \ge 3$ leaves is non-recognizable (`starMinOp` $\not\cong$ `starFullOp`, `Classical.choice`-free). Exhibited minimal order-6 height-3 non-recognizable twins $(Q_6^{(A)}, Q_6^{(B)})$, reproduced OEIS A181769 exhaustively for $n = 1..7$ (`1, 1, 3, 7, 22, 73, 298`; $t\mathcal{OS}$: `1, 1, 2, 5, 15, 57, 250`), and formalized a conditional reduction (`REDUCTION_ONLY`) for the still-open general height $\ge 3$ case.
3. **The QOSC-4 Non-Circular Quadirectional Conduit (`THEOREM_LEAN` + `NUMERICAL_APPROXIMATION`):**
   Replaces circular-in-circular solid wire bundles ($\eta_7 = 7/9 < 78\%$, asymptotic $\pi/(2\sqrt{3}) < 91\%$) with a monolithic 12-lobe negative-curvature hypocycloid hollow-core conduit ($v_g / v_{\mathrm{silica}} > 1.46\times$) executing $Q_4 \times \mathbb{Z}_2^2 = 48$-channel depth-2 Yang–Baxter braiding (`zero intra-orbit crosstalk`, `zero inter-sector backscattering`), backed by safe Rust 2D Helmholtz skin-effect PDE ($3.98\times$ 3-tier PDE / $13.40\times$ micro-lamellar gain at $10\,\text{MHz}$) and two watertight 3D-printable STL CAD meshes (`cad/qosc4_hypocycloid_conduit.stl` & `cad/qosc4_q4_braided_core.stl`, `0` open edges).
4. **Pre-Registered Classical Quantum Geometry & Robustness Benchmark (`PREREGISTRATION.md`, $N=64$):**
   - **H1 (Tolerance Robustness — Supported):** Median AC resistance gain `13.445×` at $\sigma=1.0\%$ jitter ($95\%$ CI `[13.430, 13.454]`, $p_{\mathrm{Holm}} = 0.0003$).
   - **H2 (Height-3 Twins Quantum Geometry — Supported):** QGTL Fubini–Study metric separates $Q_6^{(A)}$ ($g \equiv 0.0000$) from $Q_6^{(B)}$ ($g \equiv 0.5000$) across $\theta \in [0,\pi]$, corroborated by Moonlab 6-qubit purity gap (`1.0000` vs `0.6875`, $p_{\mathrm{Holm}} = 0.0003$).
   - **H3 (Honest Null Control — Confirmed):** Tsotchke `quantum_rng` deterministic mixer vs standard SplitMix64 shows no significant difference ($\Delta = -0.0110$, Cohen's $d = -0.165$, $p_{\mathrm{Holm}} = 0.1904$).

![BCNW Question 5.25 Resolution and OEIS A181769 Census](docs/media/fig1_bcnw_and_census.png)

![QOSC-4 2D Helmholtz PDE and Quadirectional Architecture](docs/media/fig2_qosc4_cad_and_pde.png)

---

## Quickstart

Clone and verify the entire formal + polyglot pipeline cleanly:

```bash
# 1. Zero-dependency Python oracle, quickstart demo, unit/property/metamorphic tests & 100% mutation check
python3 reference/oracle.py
python3 examples/quickstart_demo.py
python3 tests/test_all.py
python3 scripts/mutation_check.py

# 2. Lean 4.35.0 build + ALL 6 independent type-checking kernels + axiom drift check
python3 scripts/verify_six_kernels.py
python3 scripts/check_readme_axioms.py

# 3. Safe Rust PDE/CAD + ISO C11 census/fuzz + C++20 constexpr + Zig + x86-64 ASM + Eshkol + Moonlab/QGTL/QRNG
just polyglot   # or on Windows PowerShell: pwsh scripts/dev.ps1 engines
```

## Usage Examples

```bash
# Run the interactive quickstart demonstration (includes happy-path + explicit negative error rejection)
python3 examples/quickstart_demo.py

# Regenerate watertight 3D-printable STL CAD meshes & 2D Helmholtz PDE frequency sweep in safe Rust
cd rust && cargo test --release && cargo run --release

# Re-run the sealed PREREGISTRATION.md N=64 statistical benchmark
python3 scripts/run_prereg_benchmark.py

# Recompile the 12-page AMS-LaTeX monograph with Tectonic (0 warnings, 0.00 pt overfull)
cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
```

![Frequency Sweep and Pre-Registered H1/H3 Benchmark](docs/media/fig3_frequency_sweep_and_prereg.png)

![Height-3 Twins Quantum Geometry and 6-Kernel Verification Timings](docs/media/fig4_quantum_geometry_and_kernels.png)

---

## Verbatim Lean 4.35.0 `#print axioms` Audit (`results/lean_axioms.txt`)

Checked automatically against `lean/VerifyAxioms.lean` by `scripts/check_readme_axioms.py` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms; Tracks 2B, 3, and 4 strictly `Classical.choice`-free):

<!-- BEGIN_VERBATIM_AXIOMS -->
```text
'Palomar.track1_bcnw_question525_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.track2a_tmn_recognizable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.track2b_height2_and_height3_nonrecognizable' depends on axioms: [propext, Quot.sound]
'Palomar.track3_quadirectional_ybe_conduit' depends on axioms: [propext, Quot.sound]
'Palomar.track4_noncircular_conduit_bounds' depends on axioms: [propext]
'Palomar.track5_open_height3_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitConduit.UTTransvection.utOp_isQuandle' depends on axioms: [propext, Quot.sound]
'OrbitConduit.UTTransvection.utOp_isTwoLocallyReductive' depends on axioms: [propext, Quot.sound]
'OrbitConduit.UTTransvection.utOp_isQuasiTrivial' depends on axioms: [propext, Quot.sound]
'OrbitConduit.UTTransvection.utOp_not_reductive_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitConduit.UTTransvection.utOp_is_reductive_exact' depends on axioms: [propext, Quot.sound]
'OrbitConduit.UTTransvection.utAll_length' depends on axioms: [propext, Quot.sound]
'OrbitConduit.UTTransvection.utAll_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitConduit.UTTransvection.bcnw_question_5_25_part2_unbounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OrbitConduit.OrbitSeriesTree.trivial_recognizable' does not depend on any axioms
'OrbitConduit.OrbitSeriesTree.bicyclic_Tmn_recognizable' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitConduit.OrbitSeriesTree.height2_ge3_orbits_not_recognizable' depends on axioms: [propext, Quot.sound]
'OrbitConduit.OrbitSeriesTree.q6_height3_twins_not_iso' depends on axioms: [propext, Quot.sound]
'OrbitConduit.OrbitSeriesTree.q6_twins_identical_orbits_and_subquandles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OrbitConduit.central_orbit_twist_isQuandle' does not depend on any axioms
'OrbitConduit.QuadirectionalYBE.constructiveQuandle_iff_yangBaxter' depends on axioms: [propext]
'OrbitConduit.QuadirectionalYBE.phaseTwisted_ybe_holds' depends on axioms: [propext]
'OrbitConduit.QuadirectionalYBE.quadirectional_channel_bijection' depends on axioms: [propext, Quot.sound]
'OrbitConduit.QuadirectionalYBE.quadirectional_zero_backscatter_and_ybe' depends on axioms: [propext]
'OrbitConduit.QuadirectionalYBE.orbit_cyclic_homogenization' depends on axioms: [propext, Quot.sound]
'OrbitConduit.QuadirectionalYBE.utConduit_zero_intra_orbit_crosstalk' depends on axioms: [propext, Quot.sound]
'OrbitConduit.GeometryBounds.circle_packing_n3_strict_ceiling' does not depend on any axioms
'OrbitConduit.GeometryBounds.circle_packing_n4_strict_ceiling' does not depend on any axioms
'OrbitConduit.GeometryBounds.circle_packing_asymptotic_hex_ceiling' does not depend on any axioms
'OrbitConduit.GeometryBounds.conformal_voronoi_dominates_circles' depends on axioms: [propext, Quot.sound]
'OrbitConduit.GeometryBounds.skin_effect_lamellar_amplification' depends on axioms: [propext, Quot.sound]
'OrbitConduit.GeometryBounds.hollow_core_velocity_leap' depends on axioms: [propext]
'OrbitConduit.GeometryBounds.combined_conduit_paradigm_leap' does not depend on any axioms
'OrbitConduit.NonVacuity.nonvacuity_track1_Q4' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitConduit.NonVacuity.nonvacuity_track2_T23' depends on axioms: [propext, Quot.sound]
'OrbitConduit.NonVacuity.nonvacuity_track2_height2_order4' depends on axioms: [propext, Quot.sound]
'OrbitConduit.NonVacuity.nonvacuity_track3_cocycle_and_quad48' depends on axioms: [propext, Quot.sound]
'OrbitConduit.NonVacuity.nonvacuity_track4_conduit_params' does not depend on any axioms
'OrbitConduit.AdversarialTests.refute_quasitrivial_implies_2reductive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OrbitConduit.AdversarialTests.refute_quasitrivial_reductivity_bounded_by_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OrbitConduit.AdversarialTests.refute_all_height2_recognizable' depends on axioms: [propext, Quot.sound]
'OrbitConduit.AdversarialTests.refute_all_height3_recognizable' depends on axioms: [propext, Quot.sound]
'OrbitConduit.AdversarialTests.refute_circle_packing_beats_91pct' depends on axioms: [propext, Quot.sound]
'OrbitConduit.Reduction.reduction_height3_nonrecognizability' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrbitConduit.Reduction.reduction_H2_nonvacuous_involutory' does not depend on any axioms
```
<!-- END_VERBATIM_AXIOMS -->

---

## Limitations & Scope

See [`LIMITATIONS.md`](LIMITATIONS.md), [`CLAIMS.md`](CLAIMS.md), and [`docs/STATEMENT_FIDELITY.md`](docs/STATEMENT_FIDELITY.md) for complete epistemic boundaries:
- **Open Problems:** BCNW Question 5.25 Part 1 and the general height $\ge 3$ case of Li–Nasybullov–Yan Conjecture 1 remain open (`Reduction.lean` is strictly `REDUCTION_ONLY`). Grand-atlas count: `0 / 1,900` retired.
- **Classical Simulation Boundary:** Moonlab WASM, QGTL, `quantum_rng`, Rust PDE, and CAD meshes run strictly on classical CPU hardware (`numerical_approximation`, outside the Lean 4.35.0 trust base); no physical prototype has yet been fabricated or VNA-measured.
- **Licensing:** Code, Lean proofs, and scripts are licensed under [Apache-2.0](LICENSE); monograph, PDF, figures, and documentation are licensed under [CC-BY-4.0](LICENSE-DOCS); vendored third-party libraries retain their [MIT](THIRD_PARTY_NOTICES.md) licenses.
