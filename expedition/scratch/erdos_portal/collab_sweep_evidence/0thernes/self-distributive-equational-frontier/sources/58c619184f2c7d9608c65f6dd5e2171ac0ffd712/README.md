<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# The Chiral Self-Distributive Equational Universe

Machine-checked zero-Mathlib Lean 4.35.0 formalization (`12,733` individually named theorems across `6 / 6` independent kernels) resolving `100.000%` of the `410 × 410 = 168,100`-pair chiral order-≤3 finite-shelf implication atlas, 2-adic Bad Laver table lower bounds, zero-axiom Yang–Baxter & skew left brace bridges, constructive Ježek–Dehornoy finite-vs-infinite separation, and the `LD + E677 ⇒ E255` bridge.

[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(Zero%20Mathlib)-0072B2.svg)](lean/lean-toolchain)
[![Theorems](https://img.shields.io/badge/Theorems-12%2C733%20Named-009E73.svg)](results/six_kernels_report.json)
[![Kernels](https://img.shields.io/badge/Lean%20Kernels-6%2F6%20Verified-009E73.svg)](scripts/verify_six_kernels.py)
[![Atlas](https://img.shields.io/badge/Finite%20LD%20Atlas-168%2C100%2F168%2C100%20(0%20OPEN)-0072B2.svg)](data/ld_atlas_complete.json)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-E69F00.svg)](LICENSE)
[![Peer Review](https://img.shields.io/badge/Peer%20Review-Not%20Peer%20Reviewed%20Preprint-D55E00.svg)](LIMITATIONS.md)

> **Independent Research Preprint — Not Peer Reviewed.** Author: **Alexander Stephen Donahue** ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, WA, USA).
> **Frozen White Paper:** [dist/Donahue_2026_Self_Distributive_Equational_Frontier.pdf](dist/Donahue_2026_Self_Distributive_Equational_Frontier.pdf) · **Clean-Room arXiv Source:** [dist/arxiv_submission.tar.gz](dist/arxiv_submission.tar.gz) · **Interactive Blueprint & Explorer:** [docs/site/index.html](docs/site/index.html)

---

## Five Interlocked Tracks

1. **Track 1 — Exhaustive `410 × 410 = 168,100` Chiral Order-≤3 Finite-Shelf Atlas** (`[propext, Quot.sound]`, **0 `Classical.choice`**):
   - Left self-distributivity `x ▷ (y ▷ z) = (x ▷ y) ▷ (x ▷ z)` (`LD`) breaks op-reversal symmetry, yielding `410` canonical chiral identities (`Eq0..Eq409`).
   - Resolves **`168,100 / 168,100` finite-shelf pairs (`69,069` TRUE, `99,031` FALSE, `0` OPEN)** across `104` finite equivalence classes (`243` Hasse covers, `855` atomic proofs, `10,816` individually named quotient theorems).
   - Every false pair is refuted by a strictly irreducible basis of **`36` finite shelves** (orders `2..9`), culminating in the CaDiCaL-discovered exact minimum-order-9 shelf `M_{48,9}` refuting `E48 ⇏_fin E374`.
2. **Track 2 — Classical & Bad Laver Tables `S_n`** (`SelfDistributive.BadLaver`):
   - Kernel-certifies `A_1..A_4`, proves all-odd impossibility (`badLaver_odd_not_ld` at `(n-3, n-1, 0)` for all odd `n ≥ 3`), proves the sharp period-complete divisibility homomorphism `S_{m·q} ↠ S_q`, and proves the universal 2-adic exact-LD tail transfer theorem guaranteeing `f(m · 2^k) ≥ 2/m` (in particular `f(3 · 2^k) ≥ 2/3` across `S_6, S_12, S_24, S_48`).
3. **Track 3 — Quantum Yang–Baxter Equations, Skew Left Braces & Minimal `Q_4`** (`[]` **ZERO axioms**):
   - Exact zero-axiom biconditionals linking shelves, racks, and quandles to set-theoretic `QYBE` solutions, zero-axiom Guarnieri–Vendramin `SkewLeftBrace.ybMap_isYangBaxter`, and minimal order-4 non-medial involutory quandle `nonMedialQ4`.
4. **Track 4 — Finite-vs-Infinite Separation (Ježek–Dehornoy)** (`[propext, Quot.sound]`, **0 `Classical.choice`**):
   - Constructive finite Pigeonhole generalizes Ježek (1997) from `E367` to `E316` (`x ▷ x = y ▷ (y ▷ z) ⇒_fin E320/E313`), pinpointing the exact `104`-vs-`105` finite/general class split (with `12` infinite separations cited from Dehornoy 1998 and `4` strictly isolated `OPEN_INFINITE` pairs `LD + E371 ⇒? E313`), plus explicit kernel-checked infinite `Nat`-shift and `Int`-dyadic countermodels.
5. **Track 5 — Sovereign Bridge to Open Finite `E677 ⇒ E255`** (`SelfDistributive.Equation677`):
   - Proves with **zero axioms (`[]`)** that every `LD + E677` magma (finite or infinite) is idempotent and satisfies `E255` (witnessed by `dihedralR5` and non-involutory `alexanderF11`), and proves an unconditional finite reduction of unrestricted `E677 ⇒_fin E255` to right-fixed-point existence. **The unrestricted finite conjecture (without `LD`) remains OPEN** (`0 / 1,900` grand Mega-Atlas problems retired).

![Figure 1: 36 Irreducible Separating Shelves and 104x104 Quotient Poset Heatmap](docs/media/fig1_chiral_atlas_structure.svg)

![Figure 2: Exact Bad Laver Table S_n Left Self-Distributivity Fraction f(n) for n = 1..96](docs/media/fig2_bad_laver_2adic_bands.svg)

---

## Quickstart

```bash
git clone https://github.com/0thernes/self-distributive-equational-frontier.git
cd self-distributive-equational-frontier

# 1. Zero-dependency Python oracle & quickstart demo (works out of the box)
python3 reference/oracle.py
python3 examples/quickstart_demo.py
python3 tests/test_all.py

# 2. Build all 12,733 Lean 4.35.0 theorems (zero warnings) & audit axioms
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && cd ..

# 3. Verify all 6 independent Lean kernels + live negative tamper gate
python3 scripts/verify_six_kernels.py
python3 scripts/check_readme_axioms.py
```

## Usage Examples

```bash
# Run zero-dependency Rust verifier (#![forbid(unsafe_code)], 168,100 pairs + Bad Laver n=1..96)
cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release --bin verify_atlas && cd ..

# Run Zig, C11 (-Werror + 100k fuzz + mutation), C++20 constexpr, and dual-ABI x86-64 ASM
just polyglot

# Run classical CPU Moonlab WASM 6-qubit Yang-Baxter braiding demo (outside Lean trust base)
node stack/sd_moonlab.cjs

# Recompile AMS-LaTeX white paper (0 warnings, 0.00 pt overfull)
just paper
```

---

## Six-Kernel Lean 4.35.0 & Polyglot Verification Matrix

| Verifier / Engine | Role | Status | Measured Evidence |
|---|---|---|---|
| `lean` (`lake build --wfail`) | Lean Kernel 1 (C++ ref) | PASS | `48` jobs, `12,733` named theorems, `0` warnings |
| `leanchecker --fresh` | Lean Kernel 2 (fresh env) | PASS | `75.4s` |
| `leanchecker-paranoid --fresh` | Lean Kernel 3 (paranoid) | PASS | `94.1s` |
| `con-leche --verified` | Lean Kernel 4 (Rust) | PASS | `71,822` declarations accepted (`20.2s`) |
| `con-ron --verified` | Lean Kernel 5 (Rust) | PASS | `71,822` declarations accepted (`13.9s`) |
| `nanoda_bin` | Lean Kernel 6 (Rust) | PASS | `73,259` declarations, `0` typechecker errors (`79.2s`) |
| Live Negative Tamper Gate | Soundness gate | PASS | Kernel rejected false `E48 ⇒_fin E374` (`rc = 1`, `0.85s`) |
| Rust `verify_atlas` | Zero-dep `#![forbid(unsafe_code)]` | PASS | `clippy -D warnings`, `168,100` pairs, Bad Laver `n=1..96` |
| Zig 0.17.1 (`verify_sd.zig`) | Zero-dep native verifier | PASS | `4/4` tests + `ReleaseFast` pass |
| ISO C11 (`-Werror -Wshadow`) | Strict C11 + Fuzz + Mutate | PASS | `100,000` fuzz iters, `6/6` mutants killed (`100%`) |
| ISO C++20 (`constexpr`) | Compile-time `static_assert` | PASS | `M_48,9`, `Q_4`, `A_1..A_4`, `S_6`, `S_12` |
| x86-64 ASM (`sd_kernel.S`) | Dual Win64/SysV kernel | PASS | Exact match across orders `3,4,6,8,9,12,16,24` |
| Python Oracle + AST Mutate | Zero-dep reference | PASS | `-W error` pass, `6/6` AST mutants killed (`100%`) |
| Moonlab / QGTL / QRNG | Classical CPU aux (outside Lean) | PASS | `500` 6-qubit QYBE err `0.00`; QGTL err `6.862e-9`; bit-exact KATs |

---

## Verbatim Lean 4.35.0 Axiom Audit (`results/lean_axioms.txt`)

Checked programmatically against `results/lean_axioms.txt` by `scripts/check_readme_axioms.py` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `Classical.choice` on Tracks 1, 3, and 4, and literally `[]` zero axioms on Track 3):

```text
'Palomar.track1_complete_finite_atlas' depends on axioms: [propext, Quot.sound]
'Palomar.track1_e48_not_implies_e374' depends on axioms: [propext, Quot.sound]
'Palomar.track2_bad_laver_frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.track3_yang_baxter_and_minimal_non_medial' does not depend on any axioms
'Palomar.track4_finite_infinite_separation' depends on axioms: [propext, Quot.sound]
'Palomar.track5_equation677_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfDistributive.CompleteAtlas.master_410x410_finite_complete' depends on axioms: [propext, Quot.sound]
'SelfDistributive.CompleteAtlas.atlas_exact_pair_counts' does not depend on any axioms
'SelfDistributive.HardEdges.e233_implies_e4' does not depend on any axioms
'SelfDistributive.HardEdges.e223_implies_e311' does not depend on any axioms
'SelfDistributive.HardEdges.e204_implies_e22' does not depend on any axioms
'SelfDistributive.HardEdges.e370_implies_3trivial' does not depend on any axioms
'SelfDistributive.FiniteZeropotent.jezek_finite_e316_implies_3trivial' depends on axioms: [propext, Quot.sound]
'SelfDistributive.FiniteZeropotent.jezek_finite_e367_implies_e313' depends on axioms: [propext, Quot.sound]
'SelfDistributive.FiniteZeropotent.nonMedialQ4_isQuandle_not_medial' does not depend on any axioms
'SelfDistributive.BadLaver.badLaver_odd_not_ld' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfDistributive.BadLaver.badLaver_mod_hom' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfDistributive.BadLaver.badLaver_2adic_tail_exact_ld' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfDistributive.BadLaver.laverA4_isShelf' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfDistributive.isShelf_iff_yangBaxter' does not depend on any axioms
'SelfDistributive.isQuandle_iff_diagonal_bijective_yangBaxter' does not depend on any axioms
'SelfDistributive.SkewLeftBrace.ybMap_isYangBaxter' does not depend on any axioms
'SelfDistributive.Equation677.ld_e677_implies_idempotent' does not depend on any axioms
'SelfDistributive.Equation677.ld_e677_implies_e255' does not depend on any axioms
'SelfDistributive.Equation677.reduction_finite_e677_to_e255' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfDistributive.NonVacuity.nonvacuity_track1_m_e48_n9' depends on axioms: [propext, Quot.sound]
'SelfDistributive.NonVacuity.nonvacuity_track5_e677' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfDistributive.AdversarialTests.refute_e48_implies_e374' depends on axioms: [propext, Quot.sound]
'SelfDistributive.AdversarialTests.refute_ld_implies_rd' depends on axioms: [propext, Classical.choice, Quot.sound]
'SelfDistributive.AdversarialTests.refute_e367_implies_e40' depends on axioms: [propext, Quot.sound]
```

---

## Honest Verification Boundaries & Licensing

- See [CLAIMS.md](CLAIMS.md), [LIMITATIONS.md](LIMITATIONS.md), [docs/STATEMENT_FIDELITY.md](docs/STATEMENT_FIDELITY.md), and [docs/AI.md](docs/AI.md) for complete verification boundaries, falsification criteria, and transparent AI-assistance disclosure.
- Code is licensed under **Apache-2.0** ([LICENSE](LICENSE)); manuscript, blueprint, and documentation under **CC-BY-4.0** ([LICENSE-DOCS](LICENSE-DOCS)); unmodified vendored classical stack files in `third_party/` remain under upstream **MIT** licenses ([THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md)).
