<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Limitations, Scope Boundaries, and Threats to Validity (v2.0.0)

We explicitly separate what is machine-checked, what is exact computation, what is numerical evidence, and what remains open.

The [scope correction](ERRATA.md#scope-of-the-verified-statements) gives the normalization of the entropy bound and the hypotheses of the CAR and cubic-trace statements.

## 1. Pillar I: Residual 40.5 Micro-Bit Window Between $\log_2 K_* \ge 1.2010915$ and Rust $K_4 = 2.2992$
- Our zero-Mathlib Lean 4.35.0 theorem `thm_universal_gap_c1_le_log2_7_3` (powered by our exact zero-loss $j=1$ decoupling laws `F3_exact_decouple_j1` and `F4_exact_decouple_j1`) proves unconditionally for all $n \in \mathbb{N}$ that $3\,B_{20} \le 7\,N_{\mathrm{CB}}$ ($c_1 \le \log_2(7/3) \approx 1.2223924$ bits) via $3{,}927$ leaves across $6$ roots at $D = (0, 2, 1)$ — closing the v1.1.0 $K_4 = 5/2$ Lean gap completely.
- Our zero-dependency Rust `u128` verifier (`[EXACT-COMP]`) certifies the tighter all-$N$ bound $K_4 = 22{,}992 / 10{,}000 = 2.2992$ ($c_1 \le 1.2011320$ bits, $40{,}740$ leaves at $D = (0, 2, 1)$), not exported into Lean `.olean` to preserve fast six-kernel replay.
- Combined with our Lean-verified record lower bound $r = 179{,}844{,}069$ ($\log_2 K_* \ge 1.2010915$ bits), determining the exact sharp supremum $\log_2 K_* \in [1.2010915, 1.2011320]$ bits (residual width $0.0000405$ bits = $40.5$ micro-bits) and whether $\log_2 K_*$ is attained along the diagonal $a_0 = a_1 = a_2 = a_3$ remains **`[OPEN]`**.

## 2. Pillar II: Rank-7 Fano Operator Bound for $n \ge 4$ ($d \ge 16$)
- Theorem `p2_fano7_rank7_duality` closes the entire 210-monomial combinatorial LP polytope, `thm_fano7_operator_reduction` proves the 4-predicate operator-to-monomial reduction over arbitrary non-negative $\delta$-monomial weights, `p2_d8_quasispin_pair5_closure` derives the scalar consequence of the assumed operator inputs at $d = 8$ ($3+3$ qubits), and `p2_d8_quasispin_sign_dichotomy` proves that $(d-2)/2 - 5 = -2 \iff d = 8$ (strictly positive for every even $d \ge 16$).
- Proving operator-level `pair5` and `blossom6` inequalities on arbitrary $n \ge 4$ ($d \ge 16$) rank-7 quantum states remains **`[OPEN]`**.

## 3. Pillar III: General Entangling Multi-Qubit Unitaries ($n_A + n_B \ge 3$)
- Theorem `t3c_multi_copy_kronecker_karamata` establishes exact universal Kronecker-product and arbitrary $M$-copy Karamata majorization (for all integer Rényi powers `powerConvex α` and all non-multiplicative convex/Lorenz functionals) over any linearly ordered field $F$, closing arbitrary $M$-copy parallel rank-2 products under per-pair local unitaries $\bigotimes_{r=1}^M (U_{A,r} \otimes U_{B,r})$.
- Finding `H-002` (`p3_h002_concavity_counterexample`) proves that a naive 3-kink concavity envelope cannot generalize to $M \ge 2$ blocks, and establishing all-$\alpha$ majorization under general *entangling* local unitaries $U_A \otimes U_B \in \mathrm{SU}(2^{n_A}) \times \mathrm{SU}(2^{n_B})$ for $n_A + n_B \ge 3$ remains **`[OPEN]`**.

## 4. Pillar IV: Global Optimality on $\mathbb{C}P^{q^2-1}$ Beyond Prime Powers and Composite $\gcd(d, 6) = 1$
- Our finite-field cubic-trace family $|\Psi_{\mathrm{cubic}}(q, \nu)\rangle$ is formally generalized in Lean 4 (`FinFieldCharGe5` + concrete non-prime $\mathbb{F}_{25}$) to ALL prime powers $q = p^k$ ($p \ge 5, k \ge 1$) and via CRT tensor products to ALL composite integers $d$ with $\gcd(d, 6) = 1$, with universal projective Riemannian stationarity ($\nabla_{\mathbb{C}P^{q^2-1}} M_2 = 0$, `[LEAN-6K]`) and positive-definite numerical Riemannian Hessians ($48/48$ eigenvalues $\ge +112/625$ at $p=5$; $96/96$ eigenvalues $\ge +0.121361$ at $p=7$, `[NUMERICAL]`).
- Proving *global* optimality over the entire complex projective manifold $\mathbb{C}P^{q^2-1}$ (beyond isolated local maximality) and resolving the characteristic-$2, 3$ / even-$d$ / multiple-of-$3$ local dimensions remains **`[OPEN]`**.

## 5. Zero-Mathlib Bridge to Complex Analysis
- By deliberate design (maximizing six-kernel compatibility and minimizing trusted code base), our Lean 4.35.0 development imports **zero Mathlib**. All combinatorial inequalities, ordered-field Karamata/Kronecker theorems, and finite-field characteristic-$\ge 5$ algebraic identities are proved directly in Lean 4 core.
- The final physical translation from discrete integer/finite-field identities to complex roots of unity $\omega_p = e^{2\pi i/p}$ and real logarithms is explicitly tagged `[PAPER-PROOF]` and cross-checked numerically to $\le 10^{-15}$ by Python/80-digit `mpmath`, brute-force `reference/naive_oracle.py`, Eshkol AD, QGTL, and Moonlab WASM.

## 6. Local Windows vs. Linux Sandboxing for `lake comparator` & CBMC
- On Windows, `bwrap` (bubblewrap) and native `cbmc` packages are unavailable, so local verification uses `lake comparator --config palomar_comparator.json --paranoid --inadvisably-no-sandbox` (running all six independent kernels on all 20 Palomar declarations) and compiles `cbmc_harness.c` as a strict ISO C11 executable smoke test.
- Full bubblewrap-sandboxed six-kernel execution (`lake check --paranoid` and `lake comparator --config palomar_comparator.json --paranoid` WITHOUT `--inadvisably-no-sandbox`) and full symbolic `cbmc` verification execute live in GitHub Actions on `ubuntu-latest` CI.
