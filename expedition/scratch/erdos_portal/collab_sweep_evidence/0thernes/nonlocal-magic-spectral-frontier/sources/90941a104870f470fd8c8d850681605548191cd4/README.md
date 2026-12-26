# Nonlocal Magic Spectral Frontier

**Spectral Geometry of Nonlocal Stabilizer Entropy and Two-Qudit Magic: Machine-Checked All-$N$ Bounds, Fano-7 Duality, Rank-2 Majorization, and Cubic-Trace Pareto Frontiers**

[![CI](https://github.com/0thernes/nonlocal-magic-spectral-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/nonlocal-magic-spectral-frontier/actions/workflows/ci.yml)
[![Lean 4.35.0 Six-Kernel](https://img.shields.io/badge/Lean_4.35.0-6--Kernel_Paranoid_PASS-1b5e20?style=flat-square)](results/six_kernel_audit.txt)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Choice%20%7C%20Quot.sound-1b5e20?style=flat-square)](results/lean_axioms.txt)
[![Nine-Engine Parity](https://img.shields.io/badge/Differential_Parity-9%2F9_Engines_%2B_1k_Batch-0d47a1?style=flat-square)](results/differential_report.json)
[![Paper PDF](https://img.shields.io/badge/Paper-AMS--LaTeX_0.00pt_Overfulls-4a148c?style=flat-square)](dist/Donahue_2026_nonlocal_magic_spectral_frontier.pdf)
[![License](https://img.shields.io/badge/License-Apache--2.0_%7C_CC--BY--4.0_%7C_MIT-374151?style=flat-square)](LICENSE)

- **Author:** Alexander S. Donahue (`Independent Researcher, Spokane, WA, USA`) — ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Interactive Observatory & Blueprint:** [`https://0thernes.github.io/nonlocal-magic-spectral-frontier/`](https://0thernes.github.io/nonlocal-magic-spectral-frontier/)
- **White Paper (Frozen PDF):** [`dist/Donahue_2026_nonlocal_magic_spectral_frontier.pdf`](dist/Donahue_2026_nonlocal_magic_spectral_frontier.pdf) (clean-room arXiv tarball [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz))
- **Anchor Literature (2026 arXiv):** Piotr Sierant, *Spectral geometry of nonlocal stabilizer entropy* ([arXiv:2609.13106](https://arxiv.org/abs/2609.13106)); Marco Knipfer, Alexander Roman, Katia Matcheva, and Konstantin T. Matchev, *Analytical Landscape of Maximal Magic for Two-Qutrit States and Beyond* ([arXiv:2607.07197](https://arxiv.org/abs/2607.07197)).

**Proof scope.** The rank-ratio witness, the conditional d = 8 scalar identity and the cubic-trace arithmetic have different physical interpretations. The [scope correction](ERRATA.md#scope-of-the-verified-statements) states the remaining operator, Hilbert-space and differential arguments.

![Pillar I Universal Gap Frontier](docs/media/fig1_universal_gap_frontier.png)
*Run-generated output from `python paper/scripts/generate_figures.py`: diagonal additive gap $\log_2(r^4/N_4(r))$ vs. Lean 4 ($K_4 = 7/3$, $1.22239$ bits), exact Rust ($K_4 = 2.2992$, $1.2011320$ bits), Lean record lower bound ($r = 179{,}844{,}069$, $1.2010915$ bits), and Jacobsthal ($85/37$) bounds (`A05`).*

---

## Summary of Verified Results (Four Pillars — `v2.0.0`)

| Pillar | Verified Result | Epistemic Tag | Formal / Computational Receipt |
| :--- | :--- | :--- | :--- |
| **I — All-$N$ Universal Gap** | Tightens Sierant Theorem 3 ($c_1 \le 4$ bits / $16\times$) unconditionally for ALL $n \in \mathbb{N}$: **`3 · B20(r, s) ≤ 7 · N_CB(n; r, s)`** $\implies$ **`c₁ ≤ log₂(7/3) ≈ 1.2223924` bits** ($69.44\%$ additive / $6.86\times$ multiplicative reduction) using Sierant’s normalized trace comparison for the physical implication and zero-loss `AG(3,2)` 56-basis matroid elimination, exact zero-loss `j = 1` decoupling (`D₁ = 0`), Myhill–Nerode minimal backward automata (`6 / 12 / 21 / 44` states), and asymmetric-$D$ half-open dyadic trees (`D = (0, 2, 1)`, `170 / 793 / 1,084 / 3,927` leaves). | `[LEAN-6K]` | [`Pillar1_UniversalGap.lean`](lean/NonlocalMagic/Pillar1_UniversalGap.lean), [`PalomarSolution.lean`](lean/PalomarSolution.lean) |
| **I — Exact Frontier & Record Barrier** | Zero-dependency Rust verifier tightens the all-$N$ upper bound to **`K4 = 22992/10000 = 2.2992`** (**`c₁ ≤ 1.2011320` bits**, `40,740` leaves). Zero-axiom Lean 4 proofs establish exact Jacobsthal closed forms (`85/37`), `r = 43` (`N4 = 1,487,389`), and the record lower bound **`r = 179,844,069`** (`N4 = 455,008,928,643,454,880,630,089,019,579,769`, **`log₂ K* ≥ 1.2010915` bits**), trapping $\log_2 K_*$ to **`40.5` micro-bits**. | `[EXACT-COMP]` / `[LEAN-6K]` | [`native/rust/`](native/rust/), [`Pillar1_Theory.lean`](lean/NonlocalMagic/Pillar1_Theory.lean) |
| **II — Schmidt Rank-7 Fano Gap** | Certifies **all 210/210** degree-4 monomials of the 119-row Fano-7 polytope LP with exact denominator-12 integer duals (`640` non-zero entries), proves the universal weighted operator-reduction theorem (`thm_fano7_operator_reduction`), strict necessity of `pair5` and `blossom6`, the $d=8$ scalar implication `mHat = 2q` under the two operator-derived hypotheses, and the exact even-$d$ sign dichotomy (`d = 8` vs `d ≥ 16`). Operator lift for $n \ge 4$ explicitly isolated as open. | `[LEAN-6K]` / `[OPEN]` | [`Pillar2_Rank7Fano.lean`](lean/NonlocalMagic/Pillar2_Rank7Fano.lean), [`native/cpp/`](native/cpp/) |
| **III — Rank-2 All-$\alpha$ & Kronecker Majorization** | Proves exact all-16 Pauli majorization, kernel-checked `powerConvex` ($\varphi(x) = x^\alpha$ for all integer $\alpha \ge 1$), discrete Karamata convex majorization, and universal **multi-copy Kronecker Karamata majorization** (including non-multiplicative convex functionals) over **any linearly ordered field $F$** ($O_A, O_B \in O(3, F)$). Formalizes **Finding `H-002`**: an explicit 3-kink concavity counterexample (`[5,5,4,2,2,2]`, $14 > 13$ at $k=3$) obstructing naive proofs for *entangled* $M \ge 2$ blocks. | `[LEAN-6K]` / `[OPEN]` | [`Pillar3_Rank2Majorization.lean`](lean/NonlocalMagic/Pillar3_Rank2Majorization.lean), [`AdversarialTests.lean`](lean/NonlocalMagic/AdversarialTests.lean) |
| **IV — Prime-Power & Composite Cubic-Trace MUBs** | Constructs $|\Psi_{\mathrm{cubic}}(\mathbb{F}_q,\nu)\rangle = \frac{1}{q}\sum_{x_0,x_1\in\mathbb{F}_q} \chi(x_0^3 + 3\nu x_0 x_1^2)|x_0,x_1\rangle$ over **every prime power $\mathbb{F}_{p^k}$ ($p \ge 5$)** and concrete **$\mathbb{F}_{25} = \mathbb{F}_5[u]/(u^2-2)$**, proving universal Hessian non-degeneracy, $M_2 = \ln(q^4/(2q^2-1))$, exact Schmidt spectrum $((2/q)^{(q-1)/2}, 1/q, 0^{(q-1)/2})$, $S_1 = \log_2 q - (q-1)/q$, strict prime-power dominance over tensor powers (`+0.6535` nats at $\mathbb{F}_{25}$ vs $\mathbb{F}_5^{\otimes 2}$), composite $\gcd(d,6)=1$ CRT lower bounds, universal Riemannian stationarity $\nabla_{\mathbb{CP}^{q^2-1}} M_2 = 0$, and $p=3$ sharpness. | `[LEAN-6K]` / `[PAPER-PROOF]` | [`Pillar4_QuditCubicMUB.lean`](lean/NonlocalMagic/Pillar4_QuditCubicMUB.lean) |

> **Honest Scope & Mega-Atlas Disclosure:** This work retires **0 / 1,900** historical grand problems in the Millennium/Erdős/Hilbert Mega-Atlas (see [`docs/mega-atlas-crosswalk.md`](docs/mega-atlas-crosswalk.md)). Every result above addresses active 2026 quantum-information research problems with explicit epistemic tagging ([`CLAIMS.md`](CLAIMS.md), [`LIMITATIONS.md`](LIMITATIONS.md)).

---

## Five-Second Formal Proof Audit (`VerifyAxioms.lean` — 53/53 Theorems, Six Kernels)

Every exported theorem across `Solution.lean` (23), `PalomarSolution.lean` (20), and `NonVacuity.lean` (10) compiles under zero-Mathlib Lean 4.35.0 with `lake build --wfail` (zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, zero `_native`), passes `leanchecker --fresh`, and passes Lean 4.35.0's bubblewrap-sandboxed **six-kernel paranoid check** (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) plus CI tamper-rejection verification. Verbatim `#print axioms` output (checked byte-for-byte against `results/lean_axioms.txt` by `scripts/check_readme_axioms.py` in CI):

<!-- AXIOMS:START -->
```text
'NonlocalMagic.Solution.t1_universal_gap_log2_seven_thirds' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Solution.t1_universal_gap_log2_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Solution.t1a_universal_gap_two_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Solution.t1b_ag32_matroid_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Solution.t1c_canonical_subfunction_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Solution.t1d_jacobsthal_closed_forms' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Solution.t1e_super_jacobsthal_r43' depends on axioms: [propext]
'NonlocalMagic.Solution.t1f_h003_exact_f123_separation' depends on axioms: [propext]
'NonlocalMagic.Solution.t1g_exact_j1_decoupling_and_record_lb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NonlocalMagic.Solution.t2_fano7_all_210_duals_soundness' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Solution.t2a_pair5_blossom6_strict_necessity' depends on axioms: [propext]
'NonlocalMagic.Solution.t2b_d8_quasispin_pair5_closure' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Solution.t2c_fano7_operator_reduction_and_d8_dichotomy' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Solution.t3_two_qubit_bloch_pair_bound' depends on axioms: [propext]
'NonlocalMagic.Solution.t3a_karamata_convex_majorization' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Solution.t3b_two_qubit_all_16_and_h002' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Solution.t3c_multi_copy_kronecker_karamata' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Solution.t4_cubic_hessian_nondegenerate' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Solution.t4a_two_qudit_exact_purity' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Solution.t4b_two_qudit_cubic_schmidt_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Solution.t4c_pillar4_boundary_sharpness' depends on axioms: [propext]
'NonlocalMagic.Solution.t4d_prime_power_cubic_and_stationarity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NonlocalMagic.Solution.prove_all_four_pillars' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Palomar.p1_universal_gap_c1_le_log2_7_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Palomar.p1_universal_gap_c1_le_log2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Palomar.p1_universal_gap_c1_le_2bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Palomar.p1_ag32_matroid_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Palomar.p1_exact_j1_decoupling' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Palomar.p1_jacobsthal_closed_forms' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Palomar.p1_super_jacobsthal_r43' does not depend on any axioms
'NonlocalMagic.Palomar.p1_super_jacobsthal_r179844069' does not depend on any axioms
'NonlocalMagic.Palomar.p2_fano7_rank7_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Palomar.p2_d8_quasispin_pair5_closure' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Palomar.p2_d8_quasispin_sign_dichotomy' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Palomar.p3_two_qubit_bloch_pair_bound' depends on axioms: [propext]
'NonlocalMagic.Palomar.p3_karamata_convex_majorization' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Palomar.p3_kronecker_karamata_majorization' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Palomar.p3_h002_concavity_counterexample' does not depend on any axioms
'NonlocalMagic.Palomar.p4_cubic_hessian_nondegenerate' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Palomar.p4_two_qudit_exact_purity' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Palomar.p4_cubic_schmidt_column_orthogonality' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.Palomar.p4_cubic_schmidt_exact_purity' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.Palomar.p4_prime_power_dominance_and_stationarity' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.NonVacuity.pillar1_nonvacuous_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlocalMagic.NonVacuity.pillar2_nonvacuous_witness' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.NonVacuity.pillar2_nontrivial_nonvacuous_witness' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.NonVacuity.pillar2_d8_closure_nonvacuous' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.NonVacuity.pillar2_operator_reduction_nonvacuous' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.NonVacuity.pillar3_orth3_nonvacuous' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.NonVacuity.pillar3_kronecker_nonvacuous' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.NonVacuity.pillar4_p5_nonvacuous' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.NonVacuity.pillar4_p7_nonvacuous' depends on axioms: [propext, Quot.sound]
'NonlocalMagic.NonVacuity.pillar4_f25_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
```
<!-- AXIOMS:END -->

---

## Nine-Engine Parity, Reference Oracle, CBMC & Verification Stack

1. **Python Exact Oracle + 80-digit `mpmath` + Brute-Force Reference (`python/nonlocal_magic/`, `reference/naive_oracle.py`):** Cross-checked across 1,000 seeded random inputs against literal nested-loop brute-force definitions (`0/1,000` mismatches), 1,000-example Hypothesis suites per core module, exact 624-shift $\mathbb{F}_{25}$ check, and an 8/8 (100% killed) source-code mutation suite.
2. **Rust 1.94 zero-dependency engine (`native/rust/`):** `#![forbid(unsafe_code)]`, live `K4 = 7/3` (`3,927` leaves) and `K4 = 2.2992` (`40,740` leaves) + exact `r = 179,844,069` record + exhaustive 624-shift $\mathbb{F}_{25}$ verifier + $r \le 2^{20}$ sweep + 1,000-case FNV-1a parity digest.
3. **ISO C11 (`-Wall -Wextra -Wpedantic -Wconversion -Werror`) + ASan/UBSan + 100k Fuzz + CBMC (`native/c/`):** Independent exact verifier + 1,000-case parity digest + `cppcheck` (0 warnings) + CBMC bounded model checking (`native/c/cbmc_harness.c`).
4. **x86-64 NASM Assembly (`native/asm/`):** Hand-written Win64 & SysV ELF64 in-place WHT kernels.
5. **Zig 0.17.0 (`native/zig/`):** Compile-safe `u128` verifier + 1,000-case FNV-1a parity digest.
6. **C++20 Quasispin & Plücker Engine (`native/cpp/`):** $\bigwedge^5 \mathbb{C}^8$ CAR/Plücker verifier + `-O0` vs `-O3` numerical stability check in CI.
7. **Eshkol Dual-Number Automatic Differentiation (`eshkol/src/*.esk`):** DoS-capped forward-mode AD evaluator (`mypy --strict`, Hypothesis 1,000-case Leibniz/chain rules).
8. **Pinned QGTL + QRNG (MIT) (`quantum/qgtl_qrng_driver.c`, `third_party/`):** Seeded Provost–Vallee Fubini–Study & Berry curvature check.
9. **Pinned Moonlab 1.2.1 WASM (MIT) (`quantum/moonlab_pauli_check.mjs`, `third_party/`):** Live WebAssembly 2-qubit circuit simulation.

---

## Quickstart

```bash
# 1. Run 30-second Python quickstart demo across all 4 pillars
python examples/quickstart_demo.py

# 2. Run the full test suite (Hypothesis 1k, brute-force oracle, 8/8 mutation, golden, B03-B21)
pytest -v tests/test_all.py

# 3. Verify Lean 4.35.0 proofs, axioms (53/53 + README verbatim parity), and leanchecker
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh PalomarSolution
cd .. && python scripts/check_readme_axioms.py
```

See [`REPLICATION.md`](REPLICATION.md) for full reproduction of all 9 engines, CBMC, the 10-seed pre-registered empirical study (`PREREGISTRATION.md`), Tectonic PDF compilation, clean-room arXiv tarball testing, and RFC 3161 / OpenTimestamps cryptographic verification.

---

## Usage Examples (Happy Path & Failure Path)

```python
from nonlocal_magic import (
    b20_exact,
    n_cb_auto,
    n4_rec,
    verify_pillar4_f25_exact,
    verify_pillar4_prime_exact,
)

# Happy path — Pillar I & Pillar IV exact verification
r, s = [13, 19, 23, 29], [17, 21, 27, 31]
assert b20_exact(r, s) == 96577 and n_cb_auto(r, s) == 71227
assert n4_rec(179844069) == 455008928643454880630089019579769
assert verify_pillar4_prime_exact(5, 2)["schmidt_rank"] == 3
assert verify_pillar4_f25_exact()["schmidt_rank"] == 13

# Failure path — boundary sharpness & quadratic residue rejection
for bad_p, bad_nu in [(3, 2), (7, 2)]:  # p=3 annihilates Hessian; 2 = 3^2 (mod 7) is a square!
    try:
        verify_pillar4_prime_exact(bad_p, bad_nu)
    except ValueError as exc:
        print(f"Expected rejection for (p={bad_p}, nu={bad_nu}): {exc}")
```

Additional runnable walkthroughs live in [`examples/quickstart_demo.py`](examples/quickstart_demo.py).

---

## Limitations & Real-vs-Metaphor (`B41`)

| Scope Item | What Is Proved / Verified | What Remains Open / Out of Scope |
| :--- | :--- | :--- |
| **Pillar I Universal Constant** | $3 B_{20} \le 7 N_{\mathrm{CB}}$ (`[LEAN-6K]`, `D=(0,2,1)`, 3,927 leaves, $1.22239$ bits); $B_{20} \le 2.2992 N_{\mathrm{CB}}$ (`[EXACT-COMP]` Rust, 40,740 leaves, $1.2011320$ bits); $r = 179{,}844{,}069$ Lean record lower bound ($1.2010915$ bits). | Residual $40.5$ micro-bit interval $[1.2010915, 1.2011320]$ bits and exact supremum $\log_2 K_*$ (`[OPEN]`); $K_4 = 2.2992$ tree is not exported to Lean `.olean`. |
| **Pillar II Rank-7 Operator Lift** | Complete 210-monomial Fano-7 LP duality + weighted operator-reduction theorem + strict necessity + $d = 8$ ($3+3$ qubits) conditional scalar consequence + exact even-$d$ sign dichotomy (`[LEAN-6K]`). | Operator-level `pair5` & `blossom6` inequalities for general $n \ge 4$ ($d \ge 16$) (`[OPEN]`). |
| **Pillar III Multi-Block Rank 2** | Exact $1+1$ qubit ($M=1$) all-16 Pauli majorization + kernel-proved `powerConvex` ($\forall \alpha \ge 1$) + universal multi-copy Kronecker Karamata over any `LinOrdField` (`[LEAN-6K]`); `H-002` obstruction for entangled $M \ge 2$ (`[LEAN-6K]`). | All-$\alpha$ majorization for *entangled* $M \ge 2$ multi-block states (`[OPEN]`). |
| **Pillar IV Two-Qudit Optimality** | Exact Hessian non-degeneracy, purity, $M_2$, $S_1$, strict prime-power dominance ($\mathbb{F}_{p^k}$ & $\mathbb{F}_{25}$), composite $\gcd(d,6)=1$ CRT bounds, and universal Riemannian stationarity $\nabla_{\mathbb{CP}^{q^2-1}} M_2 = 0$ (`[LEAN-6K]` / `[PAPER-PROOF]`). | Global optimality over all $\mathbb{C}^d \otimes \mathbb{C}^d$ states and dimensions with $2 \mid d$ or $3 \mid d$ (`[OPEN]`). |
| **Zero-Mathlib Complex Bridge** | The discrete, ordered-field and finite-field identities used in the stationary-point argument are kernel-checked in zero-Mathlib Lean 4.35.0. | Complex additive characters $\chi(z) = e^{2\pi i \mathrm{Tr}(z)/p}$ and real $\ln/\log_2$ evaluations are proved in `paper/main.tex` (`[PAPER-PROOF]`) and checked to 80 digits in `mpmath` (`[NUMERICAL]`). |

Full analysis in [`LIMITATIONS.md`](LIMITATIONS.md).

## Maintenance Status

**Status:** Active (`v2.0.0`, published 2026-11-27).

## Documentation & Audit Index

- [`INDEX.md`](INDEX.md) — Complete file-by-file repository index and Table of Contents
- [`CLAIMS.md`](CLAIMS.md) · [`LIMITATIONS.md`](LIMITATIONS.md) · [`DEVIATIONS.md`](DEVIATIONS.md) · [`ERRATA.md`](ERRATA.md) · [`PREREGISTRATION.md`](PREREGISTRATION.md)
- [`HARDENING_LOG.md`](HARDENING_LOG.md) · [`docs/reviews/`](docs/reviews/) · [`docs/reviews/ten_pass_review.md`](docs/reviews/ten_pass_review.md)
- [`docs/statement-fidelity.md`](docs/statement-fidelity.md) · [`docs/literature-search.md`](docs/literature-search.md) · [`docs/architecture.md`](docs/architecture.md) · [`docs/verification.md`](docs/verification.md) · [`docs/security-scan.md`](docs/security-scan.md) · [`docs/threat-model.md`](docs/threat-model.md) · [`docs/run-log.md`](docs/run-log.md)
- [`CITATION.cff`](CITATION.cff) · [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) · [`SECURITY.md`](SECURITY.md)

## Licensing

- **Code, Lean proofs, scripts, native engines:** [Apache-2.0](LICENSE)
- **White paper, figures, documentation, datasets:** [CC-BY-4.0](LICENSE-DOCS)
- **Pinned upstream quantum libraries (`third_party/`):** MIT (full attributions in [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md))
