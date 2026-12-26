<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->

# BRAID-LATTICE (`yang-baxter-equational-frontier`)

Machine-checked Lean 4.35.0 formalization (26,059 swept theorems — including 4,403 zero-axiom theorems — verified across 6 independent kernels), polyglot differential verification stack, and AMS-LaTeX preprint on Set-Theoretic Yang–Baxter Algebras (SYBA), Characteristic-2 Rigidity in $\mathrm{GL}_4(R)$, all-square unimodular $\mathrm{SL}_4(\mathbb{Z})$ perfect-tensor 2-unitary gates, rank-2 birack 2-cocycle quantum geometry, and a $144 \times 144$ equational implication atlas (98.38% closed).

![License: Apache-2.0](https://img.shields.io/badge/code%20license-Apache--2.0-blue.svg)
![Docs License: CC-BY-4.0](https://img.shields.io/badge/docs%20license-CC--BY--4.0-green.svg)
![Lean 4.35.0](https://img.shields.io/badge/Lean-v4.35.0%20(zero%20Mathlib)-0b3954.svg)
![Version 1.0.0](https://img.shields.io/badge/version-1.0.0-1b9e77.svg)
![Status: Active Preprint](https://img.shields.io/badge/status-active%20preprint%20(not%20peer%20reviewed)-d95f02.svg)

> **Epistemic Status:** Independent preprint — **not peer reviewed**, **AI-assisted under human direction** (Alexander Stephen Donahue, ORCID `0009-0006-8168-9648`, Spokane, WA, USA). Every mathematical theorem is independently checked by six Lean 4.35.0 kernels with zero `sorry`, zero `native_decide`, and zero custom axioms. Zero external grand-atlas problems (`0 / 1,900`) are claimed retired. Maintenance status: `status: active`.

![BRAID-LATTICE Overview](docs/media/social-preview.png)

## 5-Second Verification (Verbatim `#print axioms`)

Run in under 4 seconds from a clean clone:

```bash
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean
```

Exact verbatim output (`results/axioms_report.txt`, checked automatically by `python scripts/check_readme_axioms.py`):

<!-- BEGIN_AXIOMS_VERBATIM -->
```text
'YBLatticeChallenge.challenge_T01_dualUnitary_iff_nonDegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YBLatticeChallenge.challenge_T02_twoUnitary_iff_biLatin_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YBLatticeChallenge.challenge_T03a_entanglingRectCount_eq_sq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YBLatticeChallenge.challenge_T03b_lyubashenko_entanglingRectCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YBLatticeChallenge.challenge_T04_leftLatin_idempotent_quandle_collapse' does not depend on any axioms
'YBLatticeChallenge.challenge_T05_squareFree_twoUnitary_trivial_collapse' does not depend on any axioms
'YBLatticeChallenge.challenge_T06_twoUnitary_implies_irretractable' does not depend on any axioms
'YBLatticeChallenge.challenge_T07_selfDualOps_implies_bothAssoc_crossAssoc' does not depend on any axioms
'YBLatticeChallenge.challenge_T08_steinerL_implies_quandle_and_cubicBraid' does not depend on any axioms
'YBLatticeChallenge.challenge_T09_ld_cancel_iff_crossActInvL' does not depend on any axioms
'YBLatticeChallenge.challenge_T10_mirrorSYBA_preserves_twoUnitary' does not depend on any axioms
'YBLatticeChallenge.challenge_T11_scalar_commRing_no_twoUnitary' does not depend on any axioms
'YBLatticeChallenge.challenge_T12_char2_rigidity_involutive_gl4' depends on axioms: [propext]
'YBLatticeChallenge.challenge_T13_mOrd6_universal_ring_twoUnitary' depends on axioms: [propext, Quot.sound]
'YBLatticeChallenge.challenge_T14_mOrd6_nilpotent_square_power' depends on axioms: [propext, Quot.sound]
'YBLatticeChallenge.challenge_T15a_mOrd6_all_squares_twoUnitary' depends on axioms: [propext, Quot.sound]
'YBLatticeChallenge.challenge_T15b_mOrd6_all_squares_exact_order' depends on axioms: [propext, Quot.sound]
'YBLatticeChallenge.challenge_T15c_mOrd6_all_squares_involutive_iff' depends on axioms: [propext, Quot.sound]
'YBLatticeChallenge.challenge_T16_mOrd6_int_infinite_order_twoUnitary' depends on axioms: [propext, Quot.sound]
'YBLatticeChallenge.challenge_T17_mFib_universal_ring_twoUnitary' depends on axioms: [propext, Quot.sound]
'YBLatticeChallenge.challenge_T18_twoUnitary_product_closure' does not depend on any axioms
'YBLatticeChallenge.challenge_T19a_mOrd6Mod2_cocycle_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
'YBLatticeChallenge.challenge_T19b_mOrd6Mod2_cocycle_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YBLatticeChallenge.challenge_T20_mOrd6Mod2_flat_qgt_metric' does not depend on any axioms
'YBLatticeChallenge.challenge_T21_vendramin8_invol_sqfree_irretractable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YBLatticeChallenge.challenge_T22_laver_tables_periods_A0_to_A4' depends on axioms: [propext, Quot.sound]
'YBLatticeChallenge.challenge_T23_order9_noninvolutive_twoUnitary_spectra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YBLatticeChallenge.challenge_A01_involSqFreeND_implies_swapAbsorbLR' does not depend on any axioms
'YBLatticeChallenge.challenge_A02_weakRectRigid_implies_irretractable' does not depend on any axioms
'YBLatticeChallenge.challenge_A03_twoUnitary_not_implies_involutive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YBLatticeChallenge.challenge_A04_involSqFreeND_not_implies_twoUnitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'YBLatticeChallenge.challenge_A05_selfDualOps_not_implies_diagCommuteR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
AXIOM_SWEEP_PASS: checkedTotal=26059 atlasImp=1845 atlasSep=18413 challenge=32 zeroAxiomTheorems=4403 axioms=[Quot.sound, Classical.choice, propext]
```
<!-- END_AXIOMS_VERBATIM -->

## Core Mathematical & Computational Highlights

| Area | Main Result | Tier | Anchor |
|---|---|---|---|
| Quantum-Algebraic Dictionary | Dual-unitary $\iff$ non-degenerate; 2-unitary ($\mathrm{AME}(4,d)$) $\iff$ bi-Latin unitary; $I_{\mathrm{EP}} = d^2 \iff \mathrm{MaxEntangleRect}$ | `kernel-checked` | `lean/YBLattice/UnitarityEntangling.lean` (T01–T03) |
| Universal Square-Free Collapse | Left-idempotent left-Latin $\Rightarrow$ Latin quandle; square-free 2-unitary $\Rightarrow \|X\| \le 1$ (finite or infinite) | `kernel-checked` | `lean/YBLattice/UnitarityEntangling.lean` (T04–T05) |
| **Characteristic-2 Rigidity** | Over any commutative ring $R$, involutive block-linear 2-unitary SYBA in $\mathrm{GL}_4(R) \implies 1+1=0$ | `kernel-checked` | `lean/YBLattice/UnimodularSL4.lean` (T12) |
| **All-Square $\mathrm{SL}_4(\mathbb{Z})$ Family** | $M_{\mathrm{ord6}}, M_{\mathrm{fib}} \in \mathrm{SL}_4(\mathbb{Z})$ give 2-unitary $\mathrm{AME}(4, m^2)$ gates $\forall m \ge 2$, exact order $\mathrm{lcm}(2,m)$, involutive $\iff m=2$, infinite order over $\mathbb{Z}$ | `kernel-checked` | `lean/YBLattice/UnimodularSL4.lean` (T13–T18) |
| **Birack 2-Cocycle QGT** | Rank-2 non-trivial cocycle torus on $M_{\mathrm{ord6}} \bmod 2$ with flat Fubini–Study QGT $g_{11}=g_{22}=\frac{3}{16}, g_{12}=-\frac{1}{16}, \det g = \frac{1}{32}$ | `kernel-checked` | `lean/YBLattice/CocycleQGT.lean` (T19–T20) |
| **20,258-Theorem SYBA Atlas** | $144 \times 144$ equational implication atlas: 1,845 universal implications (0 axioms) + 18,413 finite witness separations (77 minimal witnesses, 0 overlap, 334 open pairs = 98.38% closed) | `kernel-checked` | `lean/YBLattice/Shards/Shard00..35.lean` |
| **6-Kernel Independent Audit** | `lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin` + Challenge/Solution match + live tamper test | `kernel-checked` | `results/six_kernels_receipt.json` |
| **Polyglot Differential Oracles** | x86-64 NASM ASM + ISO C11 (2,000/2,000 fuzz), Modern C++20 ($N(q)=q(q-1)^4(q+1)$ for $q\le 7$), Safe Rust `yb-forge` (`#![forbid(unsafe_code)]`), Zig `ReleaseSafe` | `certificate-checked` | `native/`, `rust/yb-forge/`, `zig_oracle/` |
| **AD & 6-Qubit Circuit Checks** | Eshkol v1.3.6 live dual-number AD ($2.78\times 10^{-17}$ residual); Moonlab v1.2.1 WASM 14-CNOT 6-qubit QYBE ($0.00$ error, $S_L=3/4$) | `numerical_approximation` | `eshkol/`, `results/moonlab_yb_receipt.json` |

## Quickstart

```bash
# 1. Build & sweep all 26,059 Lean 4.35.0 theorems (zero Mathlib, ~3s)
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && cd ..

# 2. Run all 10 Build Standard test suites (determinism, claims, negative, regressions,
#    golden snapshots, contracts, 1,200 property tests, polyglot differential, AST mutation, metamorphic)
python tests/test_all.py

# 3. Verify README verbatim axioms & live citations
python scripts/check_readme_axioms.py
python scripts/check_citations.py

# 4. Run full 6-kernel Lean verification + live tamper rejection (~3 min)
python scripts/verify_lean_six_kernels.py
```

Or use one-word commands via `just`:

```bash
just verify        # Lean build + axiom sweep + README check + full test suite
just six-kernels   # All 6 independent Lean 4.35.0 kernels + tamper test
just paper         # Compile zero-warning AMS-LaTeX PDF + clean-room arXiv tarball
just reproduce     # Full end-to-end clean reproduction pipeline
```

## Usage Examples

Run the runnable examples directly from the repository root:

```bash
# Construct and verify M_ord6 mod m (m = 2..6) all-square 2-unitary gates
python examples/verify_mord6_example.py

# Query the 144x144 SYBA equational implication atlas manifest
python examples/query_atlas_example.py

# Invoke the Safe Rust unbounded depth-k equational theory generator (312 depth-2 laws -> 180 theories)
./rust/yb-forge/target/release/yb-forge endless 2 180
```

Interactive web explorers (static WCAG 2.2 AA HTML, open directly in any browser or GitHub Pages):
- [`site/index.html`](site/index.html) — Interactive 144×144 SYBA Implication Matrix & Lean Theorem Lookup
- [`site/blueprint.html`](site/blueprint.html) — Theorem T01–T23 & 36-Shard Dependency Blueprint
- [`dist/Donahue_2026_yang_baxter_equational_frontier.pdf`](dist/Donahue_2026_yang_baxter_equational_frontier.pdf) — Frozen 14-page AMS-LaTeX Preprint (0 overfulls, 0 warnings)

## Key Documents

- [`CLAIMS.md`](CLAIMS.md) & [`FALSIFIABILITY.md`](FALSIFIABILITY.md) — Numbered claims ledger (C1–C13) and explicit falsification protocol
- [`docs/reviews/TEN_PASS_REVIEW.md`](docs/reviews/TEN_PASS_REVIEW.md) — Playbook v1.3 Ten-Pass Adversarial Self-Review
- [`LIMITATIONS.md`](LIMITATIONS.md) — Honest verification boundaries, open frontier (334 pairs), and toolchain caveats
- [`REPLICATION.md`](REPLICATION.md) — Step-by-step clean-room replication protocol
- [`PREREGISTRATION.md`](PREREGISTRATION.md) & [`DEVIATIONS.md`](DEVIATIONS.md) — Pre-registered 30-seed search benchmark protocol & deviations log
- [`HARDENING_LOG.md`](HARDENING_LOG.md) — 3 full forensic hardening cycles across the 10 finding classes
- [`INDEX.md`](INDEX.md) — Complete repository directory and file index
- [`docs/architecture.md`](docs/architecture.md) — Architecture, polyglot data flow, and ADRs (`docs/adr/`)
- [`MANIFEST.sha256`](MANIFEST.sha256) — Cryptographic SHA-256 hashes with RFC 3161 TSA (`.tsr`) and Bitcoin OpenTimestamps (`.ots`) receipts

## Limitations

See [`LIMITATIONS.md`](LIMITATIONS.md) for the full epistemic boundary analysis, including the 334 open atlas pairs, census certificate vs. formal prime-power proof, Windows `lean4lean.exe` header caveat, and pending independent outside replication (`B44: partial`).

## Licensing & Citation

- **Source code:** Apache-2.0 (`LICENSE`)
- **Manuscripts, figures, and documentation:** CC-BY-4.0 (`LICENSE-DOCS`)
- **Third-party vendored code:** MIT (`third_party/moonlab/`, see `THIRD_PARTY_NOTICES.md` and `REUSE.toml`)
- **Citation:** See [`CITATION.cff`](CITATION.cff).
