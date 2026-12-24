# The Self-Distributive & Higher-Simplex Frontier

Machine-checked formalization (**28,700 Lean 4.35.0 theorems verified across 6 independent kernels**) and 6-language bare-metal verification suite unifying **Left-Distributive equational logic**, **Laver table rigidity**, the **Order-3 Pentagon 4-class erratum**, and the **Universal Sub-Haar Rack Entanglement Barrier**.

[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(Zero%20Mathlib)-2c6bb0.svg)](lean/lean-toolchain)
[![Theorems](https://img.shields.io/badge/Theorems-28%2C700%20Verified-009e73.svg)](results/lean_six_kernels_receipt.json)
[![Kernels](https://img.shields.io/badge/Independent%20Kernels-6%2F6%20PASS-0072b2.svg)](results/lean_six_kernels_receipt.json)
[![License: Apache-2.0](https://img.shields.io/badge/Code-Apache%202.0-56b4e9.svg)](LICENSE)
[![Docs: CC-BY-4.0](https://img.shields.io/badge/Paper%20%26%20Docs-CC%20BY%204.0-e69f00.svg)](LICENSE-DOCS)
[![Status: Active](https://img.shields.io/badge/status-active-009e73.svg)](ROADMAP.md)

> **Epistemic & Peer-Review Notice:** **Not peer reviewed.** This is an independent research preprint and formally verified artifact authored by **Alexander Stephen Donahue** (ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, WA, USA; `0_0@0thernes.art`). AI coding and proof-engineering assistants were used during authoring and are disclosed transparently in [`docs/ai.md`](docs/ai.md) and the paper. Every mathematical theorem is checked independently by Lean 4.35.0 and five external kernel verifiers with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms. Laver's parent `I_3` unbounded-period conjecture remains **OPEN** in ZFC (Chain 2 proves an exact biconditional structural reduction, not an unconditional resolution of `I_3`).

![Simplex-Laver Frontier Social Preview](docs/media/social-preview.png)

---

## Executive Summary: Four Interlocking Chains

| Chain | Core Result | Epistemic Status | Primary Lean / Artifact |
| :--- | :--- | :--- | :--- |
| **1. LD-ETP Implication Atlas** | Complete Tao-style Equational Theories Project strictly inside Left-Distributive algebras (`x*(y*z) = (x*y)*(x*z)`): **`M = 158` laws, `24,806` ordered pairs, `0` unresolved** (`5,753` implications from `1,699` C++20 rewrite proofs, `19,040` finite countermodels from `42` LD-algebras, `13` countermodels from Marshall Hall's symbolic 81-element Steiner quasigroup on `(Fin 3)^4`; `113` SCC classes, `240` Hasse covers). | `kernel-checked` (6/6 kernels) | [`lean/SimplexLaver/LDAtlas.lean`](lean/SimplexLaver/LDAtlas.lean), [`data/ld_etp_atlas.json`](data/ld_etp_atlas.json) |
| **2. Laver Tower & Power-of-Two Rigidity** | Zero-Mathlib universal existence, uniqueness, quotient tower `π_n : A_{n+1} ↠ A_n`, universal non-associativity (`n ≥ 2`), **Power-of-Two Rigidity** (`∃ cyclic-shift LD on m ↔ ∃ n, m = 2^n`), certified OEIS A098820 periods `A_0..A_9 = [1,1,2,4,4,8,8,8,8,16]`, and exact biconditional reduction `LaverPeriodConjecture ↔ H_InfinitelyManyMidpointTraps`. | `kernel-checked` (`I_3` parent: `open-conjecture`) | [`lean/SimplexLaver/LaverTower.lean`](lean/SimplexLaver/LaverTower.lean), [`lean/SimplexLaver/LaverCert9.lean`](lean/SimplexLaver/LaverCert9.lean) |
| **3. Simplex Trinity & Order-3 Pentagon Erratum** | Exact biconditionals (`ConstYBE ↔ LD`, `BraidedYBE ↔ LD`, `Pentagon ↔ Assoc`, CMM 3-axiom equivalence), 2-color Tetrahedron census (`406` total / `26` bijective / `22` involutive), and exhaustive refutation-tree classification of all `3^18 = 387,420,489` order-3 maps proving **exactly `198` non-isomorphic (`1,115` labeled)** Pentagon solutions — certifying a **4-class erratum** to Mazzotta (2020/2025)'s cited count `202` — plus exact subclass spectrum (bijective `3/7`, involutive `1/1`, idempotent `71/380`, Braided YBE `83/449`, Constant YBE `63/335`). | `kernel-checked` (6/6 kernels) | [`lean/SimplexLaver/PentagonOrder3.lean`](lean/SimplexLaver/PentagonOrder3.lean), [`lean/SimplexLaver/PentagonOrder3Cert.lean`](lean/SimplexLaver/PentagonOrder3Cert.lean) |
| **4. Quantum Sub-Haar Rack Barrier & 2-Unitary YBE** | Exact integer rack collision-energy formula, **Universal Sub-Haar Rack Entanglement Barrier** (`∀ d ≥ 2`, no rack/quandle YBE gate reaches the Haar average `(d-1)^2/(d^2+1)`), Universal 2-Unitary Pentagon No-Go, `d = 3` impossibility (`0/72`), `d = 4` census (`24/6,912` Braided YBE, `24` Constant YBE, `0` Pentagon), constructive infinite involutive Frobenius `AME(4, 4^m)` YBE family (`e_p = (d-1)/(d+1)`), and live 858-circuit Moonlab WASM 4-qubit & 6-qubit statevector replay (`err ≤ 1.11×10⁻¹⁶`). | `kernel-checked` (Moonlab replay: `numerical_approximation`) | [`lean/SimplexLaver/QuantumSimplex.lean`](lean/SimplexLaver/QuantumSimplex.lean), [`results/moonlab_replay_receipt.json`](results/moonlab_replay_receipt.json) |

---

## Visual Highlights

| Chain 1: 158×158 LD-ETP Implication Matrix | Chain 2: Laver Rigidity & `A_9` Period Spectrum |
| :---: | :---: |
| ![LD-ETP Atlas](paper/figures/fig1_ld_etp_atlas.png) | ![Laver Tower](paper/figures/fig2_laver_tower_rigidity.png) |

| Chain 3: Order-3 Pentagon 4-Class Erratum | Chain 4: Sub-Haar Rack Barrier vs. Frobenius AME |
| :---: | :---: |
| ![Pentagon Order-3 Erratum](paper/figures/fig3_pentagon_order3_erratum.png) | ![Quantum Entanglement Barrier](paper/figures/fig4_quantum_entanglement_barrier.png) |

---

## Quickstart

Clone and verify the Python exact oracle, frozen receipts, Moonlab WebAssembly replay, and README axiom guard in under 30 seconds:

```bash
git clone https://github.com/0thernes/simplex-laver-frontier.git
cd simplex-laver-frontier

# 1. Install lightweight Python test dependencies
python3 -m venv .venv
source .venv/bin/activate   # Windows PowerShell: .\.venv\Scripts\Activate.ps1
pip install pytest hypothesis pyyaml jsonschema matplotlib numpy

# 2. Run the standalone 4-chain quickstart verifier
python examples/quickstart_verify.py

# 3. Run the full test suite (oracle, Hypothesis property tests, mutation controls, hygiene)
pytest -v

# 4. Run live 858-circuit Tsotchke Moonlab WebAssembly 4-qubit & 6-qubit replay
node scripts/replay_moonlab_wasm.mjs

# 5. Verify README verbatim Lean axioms have zero drift from results/lean_axioms.txt
python scripts/check_readme_axioms.py
```

---

## Usage

### Verify All 28,700 Lean 4.35.0 Theorems & Multi-Kernel Suite

```bash
# Build all 56 Palomar Lean modules (zero Mathlib) and inspect #print axioms
cd lean
lake build
lake env lean VerifyAxioms.lean

# Run the full 6-kernel + negative-tamper pipeline (requires leanchecker, nanoda_bin, con-leche, con-ron on PATH)
cd ..
python scripts/verify_lean_six_kernels.py
```

### Build & Cross-Check All 6 Polyglot Engines (x86-64 ASM, C11, C++20, Rust, Zig, Python)

```bash
just build-native
python scripts/collect_polyglot_receipts.py
```

### Reproduce the White Paper PDF & Vector Figures

```bash
python src/generate_paper_figures.py
cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates
```

Or run the entire clean-clone pipeline via [`justfile`](justfile):

```bash
just reproduce
```

---

## Verbatim Lean 4.35.0 `#print axioms` Audit

The fenced block below is checked byte-for-byte against [`results/lean_axioms.txt`](results/lean_axioms.txt) by [`scripts/check_readme_axioms.py`](scripts/check_readme_axioms.py). Zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), and zero custom axioms appear anywhere in `defaultTargets`.

<!-- BEGIN_VERBATIM_AXIOMS -->
```text
'Palomar.main_laver_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_laver_periods_and_i3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_simplex_trinity_and_pentagon3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_quantum_simplex_entanglement' depends on axioms: [propext, Quot.sound]
'Palomar.main_ld_atlas_flagship' depends on axioms: [propext]
'SimplexLaver.LaverTower.laverOp_isCyclicShiftLD' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimplexLaver.LaverTower.laverOp_projection_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimplexLaver.LaverTower.laverOp_not_assoc_all_ge2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimplexLaver.LaverTower.cyclic_shift_ld_iff_pow2' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimplexLaver.LaverTower.laver_exact_periods_A0_to_A9' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimplexLaver.LaverTower.laver_midpoint_trap_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimplexLaver.LaverTower.laverRow1Period_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimplexLaver.LaverTower.laver_unbounded_period_iff_midpoint_traps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SimplexLaver.SimplexTrinity.ybe_const_iff_ld' does not depend on any axioms
'SimplexLaver.SimplexTrinity.ybe_braided_iff_ld' does not depend on any axioms
'SimplexLaver.SimplexTrinity.pentagon_iff_assoc' does not depend on any axioms
'SimplexLaver.SimplexTrinity.cmm_pentagon_three_axiom_equiv' does not depend on any axioms
'SimplexLaver.SimplexTrinity.pentagon_order2_exact_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimplexLaver.SimplexTrinity.toffoliVec_isTetrahedron' depends on axioms: [Quot.sound]
'SimplexLaver.SimplexTrinity.heisenbergIntTetra_isTetrahedron' depends on axioms: [propext, Quot.sound]
'SimplexLaver.SimplexTrinity.tetra2_all_26_bijective_certified' depends on axioms: [propext]
'SimplexLaver.PentagonOrder3.pentagon_order3_exhaustive_completeness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SimplexLaver.PentagonOrder3.pentagon_order3_all_198_valid_canonical_sorted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SimplexLaver.PentagonOrder3.pentagon_order3_burnside_counts' depends on axioms: [propext]
'SimplexLaver.PentagonOrder3.pentagon_order3_subclass_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'SimplexLaver.QuantumSimplex.universal_sub_haar_rack_barrier' depends on axioms: [propext, Quot.sound]
'SimplexLaver.QuantumSimplex.two_unitary_pentagon_ols_impossible' does not depend on any axioms
'SimplexLaver.QuantumSimplex.scalar_linear_ybe_obstruction_int' depends on axioms: [propext, Quot.sound]
'SimplexLaver.QuantumSimplex.involutive_block_char2_obstruction_int' depends on axioms: [propext, Quot.sound]
'SimplexLaver.QuantumSimplex.two_unitary_ybe_d3_exhaustive_impossibility' depends on axioms: [propext]
'SimplexLaver.QuantumSimplex.frobenius_f4m_involutive' depends on axioms: [propext, Quot.sound]
'SimplexLaver.QuantumSimplex.frobenius_f4m_ols_2unitary' depends on axioms: [propext, Quot.sound]
'SimplexLaver.QuantumSimplex.frobenius_f4m_braided_ybe' depends on axioms: [propext, Quot.sound]
'SimplexLaver.QuantumSimplex.tetrahedralQ4_is_latin_quandle_and_ceiling' depends on axioms: [propext, Quot.sound]
'SimplexLaver.LDAtlas.hall81_isLD' does not depend on any axioms
'SimplexLaver.LDAtlas.hall81_comm' does not depend on any axioms
'SimplexLaver.LDAtlas.hall81_idem' depends on axioms: [propext]
'SimplexLaver.LDAtlas.hall81_invol' depends on axioms: [propext]
'SimplexLaver.LDAtlas.ld_atlas_flagship_highlights' depends on axioms: [propext]
'SimplexLaver.LDAtlas.ld_imp_0_152' does not depend on any axioms
'SimplexLaver.LDAtlas.ld_nonimp_6_7' depends on axioms: [propext]
'SimplexLaver.LDAtlas.ld_nonimp_157_1' does not depend on any axioms
'SimplexLaver.WitnessesAndAdversarial.adversarial_non_pow2_cyclic_shift_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SimplexLaver.WitnessesAndAdversarial.adversarial_laver_obstructs_pentagon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SimplexLaver.WitnessesAndAdversarial.adversarial_infinite_ld_refutes_all_finite_periods' depends on axioms: [propext,
 Quot.sound]
'SimplexLaver.WitnessesAndAdversarial.adversarial_two_unitary_obstructions' depends on axioms: [propext]
'SimplexLaver.WitnessesAndAdversarial.adversarial_no_rack_reaches_haar' depends on axioms: [propext, Quot.sound]
```
<!-- END_VERBATIM_AXIOMS -->

---

## Documentation, Claims & Governance

- **White Paper & Interactive Explorer:** [`paper/main.tex`](paper/main.tex) · [`dist/Donahue_2026_simplex_laver_frontier.pdf`](dist/Donahue_2026_simplex_laver_frontier.pdf) · [`docs/site/index.html`](docs/site/index.html)
- **11-Engine Polyglot & Tsotchke Stack:** Lean 4.35.0 (6 kernels), x86-64 GAS Assembly, ISO C11 (`c/simplex_engine.c`, `fuzz_simplex.c`, `cbmc_harness.c`), C++20 (`cpp/ld_equational_prover.cpp`), Safe Rust (`rust/src/main.rs`), Zig 0.17.1 (`zig/src/main.zig`), **Eshkol** (`eshkol/simplex_laver_verify.esk` -> [`results/eshkol_report.txt`](results/eshkol_report.txt)), Python exact oracle (`reference/naive_oracle.py`), **Moonlab WASM** (`858` circuits -> [`results/moonlab_replay_receipt.json`](results/moonlab_replay_receipt.json)), **QGTL** (`stack/simplex_qgtl.c` -> [`results/qgtl_metric_report.json`](results/qgtl_metric_report.json)), **QRNG** (`stack/simplex_qrng.c` + statistical experiment -> [`results/qrng_statistical_report.json`](results/qrng_statistical_report.json)).
- **Scientific Accountability:** [`CLAIMS.md`](CLAIMS.md) · [`FALSIFIABILITY.md`](FALSIFIABILITY.md) · [`LIMITATIONS.md`](LIMITATIONS.md) · [`DEVIATIONS.md`](DEVIATIONS.md) · [`REPLICATION.md`](REPLICATION.md) · [`ERRATA.md`](ERRATA.md) · [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md) · [`docs/preregistration.md`](docs/preregistration.md) · [`docs/LITERATURE_SEARCH_LOG.md`](docs/LITERATURE_SEARCH_LOG.md)
- **Engineering, Reviews, & Security:** [`docs/architecture.md`](docs/architecture.md) · [`docs/verification.md`](docs/verification.md) · [`docs/threat-model.md`](docs/threat-model.md) · [`docs/operations.md`](docs/operations.md) · [`docs/run-log.md`](docs/run-log.md) · [`docs/reviews/TEN_PASS_REVIEW.md`](docs/reviews/TEN_PASS_REVIEW.md) · [`docs/reviews/red-team-audit.md`](docs/reviews/red-team-audit.md) · [`HARDENING_LOG.md`](HARDENING_LOG.md)
- **Citation & Metadata:** [`CITATION.cff`](CITATION.cff) · [`.zenodo.json`](.zenodo.json) · [`formalization.yaml`](formalization.yaml) · [`repo.yaml`](repo.yaml) · [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) · [`CHECKSUMS.sha256`](CHECKSUMS.sha256)

**Maintenance:** `status: active` · **License:** Apache-2.0 (code) / CC-BY-4.0 (paper and documentation).
