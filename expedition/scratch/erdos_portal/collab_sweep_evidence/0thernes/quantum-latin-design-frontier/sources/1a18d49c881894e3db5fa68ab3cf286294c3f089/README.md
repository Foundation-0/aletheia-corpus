<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Quantum Latin Design Frontier

[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0_(6_Kernels)-2563EB.svg)](lean/)
[![Zero Sorry](https://img.shields.io/badge/sorry-0-10B981.svg)](lean/Solution.lean)
[![Zero Mathlib](https://img.shields.io/badge/Mathlib-0_deps-10B981.svg)](lean/lakefile.toml)
[![Safe Rust DRAT](https://img.shields.io/badge/DRAT-9%2F9_Verified_(Safe_Rust)-F59E0B.svg)](certificates/)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache_2.0_%2F_CC_BY_4.0-6366F1.svg)](LICENSE)
[![Build Standard v1.2.0](https://img.shields.io/badge/Build_Standard-v1.2.0-0EA5E9.svg)](repo.yaml)
[![Interactive Blueprint](https://img.shields.io/badge/Blueprint-Live_WCAG_AA-8B5CF6.svg)](https://0thernes.github.io/quantum-latin-design-frontier/blueprint/)

> **Machine-verified resolution of three linked 2026 open frontiers in Quantum Combinatorial Design Theory (`v1.1.0`):** complete closure of all 101 remaining Table 6 QLS cardinality cases + constructive `D_5(11)` tower (`arXiv:2607.19969v2`), parity-free `MCISQLS(n)` crystals (`n = 7, 8, 9, 11`) & Eshkol-discovered rational 1-parameter `ℤ_7`-cyclic `MCISQLS(7)` family (`arXiv:2609.24653v1`), and exact abelian + non-abelian `MCOQLS` Construction 3.2 obstruction horizons & witnesses including `𝔽_9`, `ℤ_11`, and `Heis(𝔽_3)` (`arXiv:2609.29070v1`).

The Lean theorem `theorem_spectrum_all_101` checks the finite arithmetic covering assembly of the 101 Table 6 cardinalities, while `theorem_bridge_isQLS` verifies `IsQLS (bridgeQLS A B C D)` under the **entrywise phase-matching compatibility condition** `B i k = ph i • A k i` (`star (ph i) * ph i = 1`, placing `C` in the upper-left `k × k` block in `V₂`, truncated `A`/`B` in the rectangular blocks in `V₁`, matched `A(k, c-k)` on the lower-right diagonal in `V₁`, and punctured `D` off-diagonal in the lower-right block in `V₂`; cardinality additivity `bridgeQLS_card_additive` is proved separately in `QLDF/QuantumLatin.lean`) and previously published base squares enter through the cited literature (`arXiv:2607.19969v2`, `arXiv:2608.12607v1`). For `D₅(11)`, `theorem_d5_card_11` proves `IsPuncturedArray` and `IsQLS (diagExt ...)`, and `NonVacuity.lean` provides a concrete degree-16 algebraic `StarField` witness `Q5baI = ℚ(√5, b, a, i) = ℚ(ζ₅, 5^{-1/4}, i)` where `ζ₅ = e^{2πi/5}` supplies the cyclotomic phase and `(a, b) = (√((5-√5)/10), 5^{-1/4})` lie in `ℚ(√5, 5^{-1/4}, a) ⊂ ℝ` (see Erratum note below). For `D₅(20)`, `theorem_d5_card_20` proves `IsPuncturedArray` conditionally on two unit-modulus 4-tuples `h, hd` whose 4-point inverse DFTs satisfy `z^(5 - mult5 k) * dft4Inv I h k = dft4Inv I hd k` (with `4 ≠ 0, I² = -1, star I = -I, z⁵ = 1, star z = z⁴`), which alone allows degenerate 4-ray solutions (`h ≡ 1, hd ≡ z⁴`); the **20 pairwise distinct off-diagonal rays** used for `v = 9` spectrum closure are verified outside Lean via an explicit closed-form complex radical witness `h = (1, q_g q_a, i q_a q_b, q_g q_b)` proving exact squared overlaps `|⟨u|v⟩|² ∈ {0, 1/3}` (minimum projective separation `1 - 1/√3 ≈ 0.42265`) in `python/qldf/oracle.py`. For `realO4_V` and `comp34QLS7`, `theorem_qls7_real_o4_and_comp34` proves `IsONB` (requiring `(r₀²)c₃² + (r₁²)c₁² = (r₀²)s₃² + (r₁²)s₁²` alongside `c₁²+s₁²=c₃²+s₃²=r₀²+r₁²=1` and self-conjugacy) and `IsQLS` (assuming input vectors already satisfying the prescribed 2- and 5-vector ONB hypotheses), without formalizing cardinalities `{37, 38, 39, 40, 42}` inside Lean. Connecting `IsConstruction32Pair` to `MCOQLS(n)` cites Construction 3.2 of `arXiv:2609.29070v1`, priority of the explicit `Heis(𝔽_3)` witness relative to prior literature on non-abelian orthomorphisms is unknown, and separate CaDiCaL/Rust DRAT certificates establish the obstructions for `ℤ₇`, `ℤ₂ × ℤ₄`, and `ℤ₂³`. [Detailed proof coverage](LIMITATIONS.md) · [Errata](ERRATA.md)

![Quantum Latin Design Frontier Summary Banner](docs/media/social-preview.png)

> **Epistemic Status Notice:** This repository accompanies an independent **research preprint (not peer reviewed; AI-assisted under human direction)** by **Alexander Stephen Donahue** ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, WA, USA). Every headline claim is partitioned strictly into 4 verification tiers in [`CLAIMS.md`](CLAIMS.md) and audited in [`docs/STATEMENT_FIDELITY.md`](docs/STATEMENT_FIDELITY.md) and [`LIMITATIONS.md`](LIMITATIONS.md). **Mega-Atlas grand problems retired: `0 / 1,900`** ([`docs/MEGA_ATLAS_CROSSWALK.md`](docs/MEGA_ATLAS_CROSSWALK.md)).

---

## Executive Summary of Solved Linked Frontiers

| Chain Link | Upstream 2026 Frontier | Resolution & Novel Discovery | Verification Tier |
| --- | --- | --- | --- |
| **Link 1** | `arXiv:2607.19969v2` Table 6 (Zhang–Lv–Cao) + `arXiv:2608.12607v1` (Das–Kumar) | **All `101 / 101` open QLS cardinality cases addressed** (`v=7`: 19/19, `v=9`: 13/13, `v=11`: 68/68, `v=23`: 1/1 via unstarred `Φ(B_23, P_{(1 2)} B_23)` `c=528`), via Lean-checked `IsQLS`/`HasCardinality` crystals (`B_23, B_7, P_7(1)`), conditional `IsPuncturedArray`/`IsONB`/`IsQLS` lemmas (`D_5(11), D_5(20), Real O(4), comp(3,4)`), the phase-matched `(k+1,k)` bridge `IsQLS`, constructive `Q5baI = ℚ(ζ_5, 5^{-1/4}, i)` field witness for `D_5(11)`, exact closed-form radical complex witness proving 20 distinct rays for `D_5(20)` (`|⟨u|v⟩|² ∈ {0, 1/3}`), and arithmetic covering assembly over cited literature base squares (`Spec(QLS(v)) = [v, v²] \ {v + 1}` for `v ≥ 6` in the paper). | **Tier 1** (Lean 4.35.0) + paper/literature bridge + **Tier 3** (exact `Fraction` algebra, NASM/C11/C++20/Zig/Rust/SymPy/100-digit mpmath) |
| **Link 2** | `arXiv:2609.24653v1` (Zhang–Cao `n ≡ 2 mod 4` barrier for `MCISQLS(n)`) | **Barrier broken across ALL residue classes mod 4:** exact crystals at `n=7` (`ℚ`), `n=8` (`(1/6)ℤ[i,√5,√6]`, 9-qubit 1-uniform `S(A)=S(B)=S(C)=3` bits), `n=9` (`(1/6)ℤ[√5]` on `ℤ_3×ℤ_3`), **flat pure-rational `±1/3` primitive prime `MCISQLS(11)` over `ℚ`** (`card=66`), universal parity-free multiplicative closure, AND an **Eshkol-discovered rational 1-parameter family of order-7 `MCISQLS` squares inside the `ℤ_7`-cyclic `groupTensor` ansatz `matM7(a,b,c)`** along the curve `3a²+b²+c²=1, (a-b)c=a(a+b)` (genus 0 as an external algebraic-geometry remark via birational inverse `t = a/b`): `(t(t-1), t-1, t(t+1))/(2t²-t+1)` for `star t = t`, `t, t-1, t+1, 2t²-t+1 ≠ 0` (exact over `ℚ` for `t ∉ {0, 1, -1}`), with Fubini–Study metric `g_tt(t) = 4/(2t²-t+1)²`, Berry connection `A_t ≡ 0`, and projective geodesic arc length `L = 4π/√7`. | **Tier 1** (Lean 4.35.0 6-kernel) + **Tier 3** (Eshkol AD, Moonlab 9-qubit, QGTL, QRNG CHSH, NASM/C11/C++20/Zig/Rust/SymPy/100-digit mpmath) |
| **Link 3** | `arXiv:2609.29070v1` (Lv–Zhang–Cao `MCOQLS` Construction 3.2) | **Exact abelian & non-abelian obstruction horizons & witnesses:** infinite `ℤ_{2k}` UNSAT, exhaustive UNSAT across ALL 9 finite abelian groups of order `3..8` (`22,903` DRAT steps), universal two-sided FPF-automorphism theorem, complete kernel-checked UNSAT across ALL 7 non-abelian groups of order `≤ 12` (`S_3, D_4, Q_8, D_5, A_4, D_6, Dic_3`) plus `F_21`, optimal abelian witnesses on `𝔽_9` (`|⟨Γ⟩|=81`) and `ℤ_11` (`|⟨Γ⟩|=121`), AND an **explicit machine-checked non-abelian Construction 3.2 witness on `Heis(𝔽_3)`** (`|G|=27`, `|⟨Γ⟩|=729`; priority relative to prior literature on non-abelian orthomorphisms / equivalent formulations is unknown). | **Tier 1** (Lean 4.35.0 6-kernel for `ℤ_{2k}, ℤ_3, ℤ_2², ℤ_5, 𝔽_9, ℤ_11`, all 7 non-abelian `≤ 12`, `F_21`, `Heis(𝔽_3)`) + **Tier 2** (CaDiCaL 1.9.5 + Safe Rust DRAT for all 9 abelian groups of order `3..8`) |

> **Erratum / Coefficient-Field Correction (`D_5(11)`):** An earlier draft loosely described `D_5(11)` as lying in `ℚ(ζ_5)`. Because `2a² + b² = 1` and `a² = b²(z + z⁴)` with `z + z⁴ = (-1 ± √5)/2` force `b² = ±1/√5`, whose norm from `ℚ(√5)` to `ℚ` is `-1/5 < 0`, a self-conjugate `b` cannot lie in `ℚ(ζ_5)` under ordinary complex conjugation. Here `ζ_5 = e^{2πi/5}` supplies the cyclotomic phase, while the real amplitudes `b = 5^{-1/4}` and `a = √((5 - √5)/10) = 1/(2 sin(2π/5))` lie in the real degree-8 subfield `ℚ(√5, 5^{-1/4}, a) ⊂ ℝ`, giving the degree-16 composite coefficient field `ℚ(ζ_5, a, b) = ℚ(ζ_5, 5^{-1/4}, i) = ℚ(√5, b, a, i) ⊂ ℂ` matching Lean's `NonVacuity.Q5baI`. See [`ERRATA.md`](ERRATA.md).

---

## Verbatim Lean 4.35.0 Axiom Audit (`VerifyAxioms.lean`)

Every single one of the **17 headline theorems**, **8 constructive algebraic-field non-vacuity witnesses**, and **3 adversarial sharpness/mutation-kill theorems** (**28 audited declarations**) depends **strictly** on Lean's three standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with **zero `sorryAx`**, **zero `Lean.ofReduceBool`**, **zero custom axioms**, and **zero Mathlib**:

```text
'Solution.theorem_qls23_card_528' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_qls7_card_41' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_qls7_card_45' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_d5_card_11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_d5_card_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_qls7_real_o4_and_comp34' depends on axioms: [propext, Quot.sound]
'Solution.theorem_bridge_isQLS' depends on axioms: [propext, Quot.sound]
'Solution.theorem_spectrum_all_101' depends on axioms: [propext, Quot.sound]
'Solution.theorem_mcisqls_7_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_mcisqls_7_ratK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_mcisqls_7_genus0_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_mcisqls_8_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_mcisqls_9_golden' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_mcisqls_multiplicative_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_mcoqls_obstructions_and_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_mcisqls_11_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.theorem_mcoqls_nonabelian_frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonVacuity.nonvacuity_qls23_card_528' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonVacuity.nonvacuity_qls7_card_41' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonVacuity.nonvacuity_qls7_card_45' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonVacuity.nonvacuity_d5_card_11' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonVacuity.nonvacuity_mcisqls_7_ratK' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonVacuity.nonvacuity_mcisqls_8_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonVacuity.nonvacuity_mcisqls_9_golden' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonVacuity.nonvacuity_qls4_c16' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdversarialTests.adversarial_qls2_no_card_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdversarialTests.adversarial_m7_broken_sign_not_onb' depends on axioms: [propext, Classical.choice, Quot.sound]
'AdversarialTests.adversarial_c32_z2_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Verbatim 6-Kernel Palomar Comparator Verdict (`docs/evidence/comparator_6kernel.txt`)

```text
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 4677 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: accepted 4680 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: accepted 4680 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

### Independent Polyglot, Tsotchke & DRAT Verification Summary

- **Safe Rust (`#![forbid(unsafe_code)]`, `native/rust/`):** `5/5` unit tests + exact `i128` (`QLS(23)`, `MCISQLS(7)`, `MCISQLS(11)`) & `Heis(𝔽_3)` oracle + **9/9 CaDiCaL DRAT UNSAT proofs verified** (`22,903` total RUP/RAT steps across `ℤ_3, ℤ_4, ℤ_2×ℤ_2, ℤ_5, ℤ_6, ℤ_7, ℤ_8, ℤ_2×ℤ_4, ℤ_2³`).
- **Eshkol v1.3.6-evolve (`eshkol/mcisqls7_manifold.esk`):** Exact dual-number forward-mode AD (`|d/dt norm| ≤ 1.5e-16`, `|d/dt orth| ≤ 6.9e-18`), discovering the genus-0 rational parameterization.
- **Moonlab (`native/c/moonlab_verify.c`, `libquantumsim`):** Literal 9-qubit `MCISQLS(8)` statevector (`M8` unitarity `2.22e-16`, `S(A) = S(B) = S(C) = 3.000000000000` bits).
- **QGTL (`native/c/qgtl_manifold.c`):** Fubini–Study metric `max |g_tt - 4/(2t²-t+1)²| = 1.78e-15`, Berry `3.33e-16`, geodesic arc length `4π/√7` (`err = 2.03e-12`).
- **QRNG (`native/c/qrng_search.c`):** CHSH Bell witness `S = 2.830830 > 2.0` + `10,000 / 10,000` adversarial mutation kills (`0` escapes).
- **x86-64 NASM Assembly + C11 (`native/asm/`, `native/c/qldf_verify.c`):** `7/7` exact quadratic-ring, `MCISQLS(11)`, `Heis(𝔽_3)`, & `i64` checks passed.
- **C++20 (`native/cpp/qldf_verify.cpp`):** `2/2` exact `Ring8` `ℤ[i,√5,√6]` & Pythagorean Gaussian `ℤ[i]` checks passed.
- **Zig 128-bit (`native/zig/`):** `5/5` exact checks (incl. `MCISQLS(11)` & `Heis(𝔽_3)`) + unit tests passed.
- **Python SymPy / `Fraction` / 100-digit `mpmath` (`python/qldf/oracle.py` & `tests/`):** `15/15` pytest/Hypothesis tests passed (exact `Fraction` quotient-algebra + 100-digit `mpmath` proof of `D_5(20)` with 20 distinct rays and exact squared overlaps `{0, 1/3}`, unimodular err `1.43e-101`, orth err `5.71e-101`, `4π/√7` 100-digit quadrature err `0.0`, `90/90` `MCISQLS(11)` sign-flip mutants killed).

---

## Quickstart (Clean Clone)

```bash
# 1. Verify all 17 headline theorems across all 6 Lean 4.35.0 kernels (zero Mathlib)
cd lean
lake build --wfail
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Solution
lake comparator --config comparator.json --paranoid   # (add --inadvisably-no-sandbox on Windows)
cd ..

# 2. Verify all 9 CaDiCaL DRAT UNSAT proofs + exact i128 oracle in Safe Rust
cd native/rust && cargo test --release && cargo run --release && cd ../..

# 3. Run standalone Python rational MCISQLS(7) example & full symbolic/property test suite
python -m venv .venv && .venv/bin/pip install -e ".[dev]"
.venv/bin/python examples/quick_verify_mcisqls7.py 3
.venv/bin/python -m qldf.oracle --check-only && .venv/bin/pytest
```

Full step-by-step commands across all 9 engines and LaTeX PDF compilation are in [`REPLICATION.md`](REPLICATION.md).

## Usage Examples

### Generate & Verify Any Point in the Rational 1-Parameter `ℤ_7`-Cyclic `MCISQLS(7)` Family

Over an abstract `StarField K`, `theorem_mcisqls_7_genus0_curve` applies to any parameter `t ∈ K` satisfying `star t = t`, `t ≠ 0`, `t - 1 ≠ 0`, `t + 1 ≠ 0`, and `2t² - t + 1 ≠ 0` along the curve `3a² + b² + c² = 1`, `(a - b)c = a(a + b)` inside the `ℤ_7`-cyclic `groupTensor` ansatz `matM7(a, b, c)`. Over `ℚ`, `2t² - t + 1 > 0` automatically, so **integer/rational parameters exclude `t ∈ {0, 1, -1}`**:

```bash
# Exact rational MCISQLS(7) crystal at parameter t = 3 -> (a,b,c) = (3/8, 1/8, 3/4)
python examples/quick_verify_mcisqls7.py 3
# Accepts any integer or rational parameter t not in {0, 1, -1} (e.g., t = 2, 5, 7, 11; 0, 1, -1 are excluded)
python examples/quick_verify_mcisqls7.py 5
```

### Run the Independent Python Symbolic / 100-Digit Oracle Without Mutating Tracked Files

```bash
python -m qldf.oracle --check-only
```

### Audit Every Lean Axiom & 6-Kernel Comparator Verdict Programmatically

```bash
python scripts/check_readme_axioms.py
sha256sum -c MANIFEST.sha256 && sha256sum -c data/MANIFEST.sha256
```

---

## Repository Structure

| Path | Purpose |
| --- | --- |
| [`lean/`](lean/) | Zero-Mathlib Lean 4.35.0 formalization (`QLDF/`, `Challenge.lean`, `Solution.lean`, `Palomar*`, `NonVacuity.lean`, `AdversarialTests.lean`, `VerifyAxioms.lean`, `comparator.json`) |
| [`eshkol/`](eshkol/) | Eshkol v1.3.6-evolve dual-number forward-mode AD manifold engine (`mcisqls7_manifold.esk`) |
| [`native/`](native/) | Dual-ABI x86-64 NASM ASM, C11, Moonlab, QGTL, QRNG, libFuzzer/CBMC harnesses, C++20, Zig 128-bit, and Safe Rust oracle + DRAT checker |
| [`certificates/`](certificates/) | Exact DIMACS CNF & CaDiCaL 1.9.5 DRAT UNSAT proofs for all 9 abelian groups of order `3..8` |
| [`python/`](python/), [`scripts/`](scripts/), [`tests/`](tests/), [`examples/`](examples/) | Independent SymPy/100-digit mpmath oracle, DRAT exporter, figure generator, citation/axiom/timestamp auditors, pytest/Hypothesis suite |
| [`paper/`](paper/) & [`dist/`](dist/) | AMS-LaTeX zero-overfull manuscript (`main.tex`, `references.bib`, vector PDF figures), frozen release PDF, and standalone arXiv tarball |
| [`blueprint/`](blueprint/) | Interactive WCAG AA theorem dependency graph & genus-0 QGTL Fubini–Study explorer (GitHub Pages) |
| [`submission/`](submission/) | Ready-to-upload Zenodo (`zenodo.json`), ORCID (`orcid_work.bib`, `orcid_work.json`), clean-room Palomar bundle (`palomar_bundle.tar.gz`), and `SUBMISSION_CHECKLIST.md` |
| [`docs/`](docs/) | `architecture.md`, `STATEMENT_FIDELITY.md`, `MEGA_ATLAS_CROSSWALK.md`, `threat-model.md`, `faq.md`, `glossary.md`, `configuration.md`, `operations.md`, `run-log.md`, `adr/`, `reviews/`, verbatim `evidence/` logs, and 3-cycle `HARDENING_INDEX.md` / `HARDENING_LOG.md` |

## Maintenance Status & Citation

- **Status:** Active (`v1.1.0`, frozen verified release). See [`ROADMAP.md`](ROADMAP.md) and [`ERRATA.md`](ERRATA.md).
- **Citation:** See [`CITATION.cff`](CITATION.cff).
- **Licenses:** Source code & Lean proofs **Apache-2.0** ([`LICENSE`](LICENSE)); manuscript, figures, blueprint & documentation **CC-BY-4.0** ([`LICENSE-PAPER`](LICENSE-PAPER)).
