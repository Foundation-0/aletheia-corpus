<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# The Chiral Non-Abelian Tiling & Peter–Weyl Fuglede Frontier

Machine-checked zero-Mathlib Lean 4.35.0 formalization (**10,909 theorems** verified across all **6/6 independent Lean kernels**) of chiral one-sided tilings in non-abelian finite groups, four universal infinite-family chirality laws, the search-free $A_4$ rank-1 parity diode, Terence Tao's 2004 $\mathbb{Z}_3^5$ Fuglede counterexample over exact Eisenstein integers, cospectral non-isomorphic chiral Cayley twins, and the $\mathrm{Pauli}_{16}$ Fubini–Study quantum orthogonality barrier.

[![Status: Active](https://img.shields.io/badge/repostatus-Active-brightgreen.svg)](https://www.repostatus.org/#active)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(Zero%20Mathlib)-0072B2.svg)](lean/lean-toolchain)
[![Theorems](https://img.shields.io/badge/Theorems-10%2C909%20(6%2F6%20Kernels)-009E73.svg)](results/six_kernels_report.json)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-56B4E9.svg)](LICENSE)
[![Preprint: Not Peer Reviewed](https://img.shields.io/badge/Preprint-Not%20Peer%20Reviewed-E69F00.svg)](dist/Donahue_2026_Chiral_Group_Tiling_Frontier.pdf)

**Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)) · Independent Researcher, Spokane, WA, USA · `0_0@0thernes.art`

> **Preprint Status Notice (Not Peer Reviewed).** The companion AMS-LaTeX paper [`dist/Donahue_2026_Chiral_Group_Tiling_Frontier.pdf`](dist/Donahue_2026_Chiral_Group_Tiling_Frontier.pdf) is an open-access preprint that has not undergone formal journal peer review. All verification boundaries, classical CPU simulation caveats, and open problems are documented in [`LIMITATIONS.md`](LIMITATIONS.md) and [`CLAIMS.md`](CLAIMS.md).

![Complete Chirality Landscape Across All 24 Non-Abelian Finite Groups of Order at Most 21](docs/media/chirality_landscape.svg)

## Headline Results

1. **Complete Order-$\le 21$ Classification (`9` Ambidextrous vs. `15` Chirally Broken):** Exhaustive verification across all `24` non-abelian finite groups of order $\le 21$ (`169,638` subsets in zero-dependency safe Rust `#![forbid(unsafe_code)]`; `10,696` proof-carrying Lean atlas theorems) establishes $A_4$ (`|G|=12`, `|A|=4`) as the unique minimal chiral group and tile size, and $\mathrm{Frob}_{21} = \mathbb{Z}_7 \rtimes_2 \mathbb{Z}_3$ (`|A|=7`) as the unique minimal odd-order chiral group.
2. **Four Universal Infinite-Family Chirality Laws (Lean 4.35.0):**
   - **Complete Dihedral Dichotomy (`dihedral_chiral_for_all_n_ge_6`):** $D_n$ is chirally broken iff $n \ge 6$ (closed-form $A_n$ lifted from seed $\{0,1,3\}$).
   - **Quotient-Lifting & Complete Dicyclic Dichotomy (`quotient_chiral_lifts`, `dicyclic_chiral_for_all_n_ge_6`):** Chirality lifts along any surjective homomorphism; $\mathrm{Dic}_n$ is chirally broken iff $n \ge 6$. Plus `SL(2,3)` (`96` chiral $4$-tiles) refutes naive unique-involution ambidexterity (`refute_unique_involution_implies_ambidextrous`).
   - **Zero-Axiom Odd-Power Conjugation Self-Commuting Law (`odd_power_conj_halfTile_self_commutes`, `0` axioms `[]`):** Certifies half-size ambidexterity of all `6,435` half-subsets of $Q_8 \times \mathbb{Z}_2$ and all `1,352,078` half-subsets of $Q_8 \times \mathbb{Z}_3$ without enumeration.
   - **Infinite Frobenius Odd-Order Chirality (`frobenius_chiral_infinite`):** Every $\mathbb{Z}_p \rtimes_r \mathbb{Z}_q$ ($p \ge 5, q \ge 3, r^q \equiv 1, r \not\equiv \pm 1 \pmod p$) admits an explicit chiral $p$-tile.
3. **Search-Free $A_4$ Rank-1 Parity Diode & Discrete Fuglede Counterexamples:** In the 3D integer tetrahedral irrep $\rho_3 \colon A_4 \to SO(3,\mathbb{Z})$, minimal chiral tile $A = \{0,1,3,5\}$ has rank-1 Fourier matrix $\widehat{1_A}(\rho_3) = [[2,0,2],[0,0,0],[0,0,0]]$, annihilating $\widehat{1_B}(\rho_3)$ on the right while blocking every size-3 right complement purely by odd column-0 parity (`a4_rank1_parity_diode_chiral`; `|A^-1 A| = 7 != 10 = |A A^-1|`). Paired with exact cyclotomic formalizations of Tao's (2004) 6-point $\mathbb{Z}_3^5$ ghost spectrum (`Z[omega]`), $Q_8$ Peter–Weyl ghost spectrum (`Z[i]`), and $S_3$ fixed-basis non-spectrality (`Z[omega]`).
4. **Cospectral Non-Isomorphic Chiral Cayley Twins & Open $k=3$ Frontier:** Universal $|A|=2$ ambidexterity (`twoElem_leftTile_iff_rightTile`) and $|A|=3$ difference collision symmetry $|A^{-1}A| = |AA^{-1}|$ (`threeElem_diff_collision_symm`), yet `126/190` 3-subsets in $\mathrm{Frob}_{21}$ and `54/325` in $\mathbb{Z}_9 \rtimes_4 \mathbb{Z}_3$ produce cospectral, same-degree, same-5-walk-profile, strictly non-isomorphic Cayley twins separated by pointed 1-WL color refinement. Whether any 3-element chiral tile exists in a finite group remains **explicitly open** (Conjecture 5.3).
5. **$\mathrm{Pauli}_{16}$ Quantum Chiral Orthogonality Barrier:** `pauli16_right_overlap_barrier` proves $A = \{0,1,3,6,9,10,11,12\}$ achieves exact projective orthogonality $d_{\mathrm{FS}}(|\psi_A\rangle, R'_4|\psi_A\rangle) = \pi/2$ while every non-identity left translate $L_c$ obeys $|A \cap cA| \ge 2$ ($d_{\mathrm{FS}} \le \arccos(1/4) \approx 1.3181\,\mathrm{rad}$, strict gap $0.2527\,\mathrm{rad}$, Helstrom cap $0.984123$). Demonstrated numerically on classical CPU via vendored MIT Moonlab WASM, QGTL differential geometry, and deterministic `quantum_rng` (strictly outside the Lean trust base).

![Pauli_16 Chiral Quantum Orthogonality Barrier](docs/media/pauli16_fs_barrier.svg)

## Quickstart

Clone and verify from scratch (see [`REPLICATION.md`](REPLICATION.md) for toolchain prerequisites):

```bash
git clone https://github.com/0thernes/chiral-group-tiling-frontier.git
cd chiral-group-tiling-frontier

# Build all 10,909 zero-Mathlib Lean 4.35.0 theorems (0 warnings, 0 sorry)
cd lean && lake build --wfail && cd ..

# Run all 6 independent Lean kernels + axiom audit + live negative tamper gate
python3 scripts/verify_six_kernels.py

# Run exhaustive Rust atlas, Python oracle/tests/mutations, and quickstart walkthrough
cd rust && cargo test --release && cargo run --release --bin compute_atlas && cd ..
python3 examples/quickstart_demo.py
python3 tests/test_all.py
python3 scripts/mutation_check.py
```

## Usage Examples

```bash
# Run the interactive walkthrough of all 5 headline witnesses
python3 examples/quickstart_demo.py

# Run polyglot native verifiers (Zig, ISO C11, C11 100k fuzzer, C11 6/6 mutation, C++20, x86-64 ASM)
just polyglot
python3 c/c_mutate.py

# Run classical CPU quantum-information demos (strictly outside Lean trust base)
just stack

# Verify SHA-256 manifest, DigiCert RFC 3161, and OpenTimestamps cryptographic provenance
python3 scripts/stamp_timestamps.py --verify --negative-test
```

## Multi-Kernel Lean 4.35.0 Verification & Verbatim Axiom Audit

All **10,909** Lean theorems across **35** files (zero Mathlib, `autoImplicit = false`) pass all **6 independent kernels** (`results/six_kernels_report.json`):
- `lean` (`lake build --wfail`): **PASS** (`40/40` jobs, `0` warnings)
- `leanchecker --fresh`: **PASS** (`PalomarSolution` + full `ChiralTiling`)
- `leanchecker-paranoid --fresh`: **PASS** (`PalomarSolution`)
- `con-leche --verified` (Rust): **PASS** (`59,131` declarations accepted)
- `con-ron --verified` (Rust): **PASS** (`59,131` declarations accepted)
- `nanoda_bin` (Rust): **PASS** (`60,575` declarations checked, `0` typechecker errors)
- **Live Negative Tamper Gate:** **PASS** (Lean kernel rejects false claim `IsRightTile a4Group a4ChiralTile` with `rc = 1`)

Verbatim output of `lake env lean VerifyAxioms.lean` (`results/lean_axioms.txt`, checked by `scripts/check_readme_axioms.py`):

```text
'ChiralTiling.quotient_chiral_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.dedekind_halfTile_self_commutes' depends on axioms: [propext]
'ChiralTiling.factorization_card_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.halfTile_rightTile_implies_rightHalfTile' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.twoElem_leftTile_iff_rightTile' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.threeElem_diff_collision_symm' depends on axioms: [propext]
'ChiralTiling.Cert.isFactorization_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.Cert.not_isLeftTile_of_half_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.Cert.not_isLeftTile_of_survivors' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.DihedralDichotomy.dihedral_chiral_for_all_n_ge_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ChiralTiling.DihedralDichotomy.dicyclic_chiral_for_all_n_ge_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ChiralTiling.FrobeniusInfinite.frobenius_chiral_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.FrobeniusInfinite.frob21_chiral_from_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.Groups.odd_power_conj_halfTile_self_commutes' does not depend on any axioms
'ChiralTiling.Groups.q8xZ2_half_ambidextrous' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.Groups.q8xZ3_half_left_implies_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.FourierDiode.nonabelian_fourier_annihilation' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.FourierDiode.a4_rank1_parity_diode_chiral' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.FourierDiode.q8_ghost_spectrum_non_tiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.FourierDiode.s3_tile_013_nonspectral_in_diag_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ChiralTiling.FourierDiode.tao_2004_fuglede_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChiralTiling.Atlas.SpecialWitnesses.pauli16_barrier_is_chiral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ChiralTiling.Atlas.SpecialWitnesses.pauli16_right_overlap_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ChiralTiling.Atlas.SpecialWitnesses.a4_chiral_diff_asymmetry' depends on axioms: [propext, Quot.sound]
'ChiralTiling.AdversarialTests.refute_unique_involution_implies_ambidextrous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ChiralTiling.Atlas.CompleteCensus.atlas_exceeds_ten_thousand' does not depend on any axioms
'PalomarSpec.palomar_1_dihedral_chiral_for_all_n_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarSpec.palomar_2_dicyclic_chiral_for_all_n_ge_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarSpec.palomar_3_frobenius_chiral_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarSpec.palomar_4_a4_rank1_parity_diode' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarSpec.palomar_5_tao_2004_fuglede_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'PalomarSpec.palomar_6_pauli16_quantum_chiral_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Documentation & Artifacts

- **White Paper Preprint:** [`dist/Donahue_2026_Chiral_Group_Tiling_Frontier.pdf`](dist/Donahue_2026_Chiral_Group_Tiling_Frontier.pdf) · **arXiv Tarball:** [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- **Interactive WCAG 2.2 AA Blueprint:** [`docs/site/index.html`](docs/site/index.html)
- **Claims & Limitations:** [`CLAIMS.md`](CLAIMS.md) · [`LIMITATIONS.md`](LIMITATIONS.md) · [`docs/STATEMENT_FIDELITY.md`](docs/STATEMENT_FIDELITY.md)
- **Architecture & Reviews:** [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/reviews/TEN_PASS_REVIEW.md`](docs/reviews/TEN_PASS_REVIEW.md) · [`HARDENING_INDEX.md`](HARDENING_INDEX.md) · [`HARDENING_LOG.md`](HARDENING_LOG.md)
- **Licensing:** Code is dual-structured under [Apache-2.0](LICENSE); documentation and paper under [CC-BY-4.0](LICENSE-DOCS); vendored classical simulators under [MIT](THIRD_PARTY_NOTICES.md).
