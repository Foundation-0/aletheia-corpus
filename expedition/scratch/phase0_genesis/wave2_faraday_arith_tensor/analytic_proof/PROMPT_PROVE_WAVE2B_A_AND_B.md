# Phase-0 -> Phase-1 Analytic Breakthrough: Prove Carry-Word Law (Anomaly A) & Generalize Z/4 Tensor Matching Obstruction (Anomaly B)

You are a **GPT-6.3-Astra ULTRA** mathematician proving and generalizing the two crown-jewel anomalies just discovered portal-free in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_arith_tensor/FARADAY_WAVE2_ARITH_TENSOR_ANOMALIES.md`

Read `FARADAY_WAVE2_ARITH_TENSOR_ANOMALIES.md` AND its standalone reproducers (`miracle_w2b_*.c`, `a_exact.py`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_arith_tensor/`.

## Mission (Prove BOTH Cleanly & Check Exact Generalization!)
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_arith_tensor/analytic_proof/` (mkdir -p). Keep compute <= 3 min, pure CPU (`gcc -O3` / `python3 -I -B`, zero GPU).

### Target 1 (Primary): Complete Universal Proof of Anomaly A for ALL $n \ge 3$
Map on $\mathbb{Z}/2^n\mathbb{Z}$ ($n \ge 3$): let $r$ be the 1-bit right cyclic rotation of $x$, let $C$ be the outgoing carry word of $x + r + 1$ (initial carry $1$, including overflow in bit $n-1$ — verify exact bit convention from `miracle_w2b_a.c` / `a_exact.py`!), and define
$$F(x) = x + (r \oplus C) \pmod{2^n}.$$
1. **Prove (or sharply refute at some large $n$!) Theorem A1 (Global Collapse):** For EVERY $n \ge 3$, $0$ and $2^n - 1$ are fixed points, and EVERY other $x \in \{1, \dots, 2^n - 2\}$ enters the **UNIQUE odd $p$-cycle** containing $2^p - 2$ (where $p = 2\lfloor(n-1)/2\rfloor + 1$ is the largest odd integer $\le n$)!
2. **Prove (or sharply refine!) Theorem A2 (Exact Logarithmic-Excess Transient Ceiling):** For EVERY $n \ge 4$,
   $$H(n) = \max\bigl(2\lfloor n/2 \rfloor,\; n + \lfloor \log_2(n-3) \rfloor - 3\bigr)$$
   is the EXACT maximum first-entry time into the $p$-cycle!
   - Prove the **lower bound** cleanly via the seed $x = 2$ checkpoint $F^{2^j + j - 1}(2) = 2^{2^j + 1} - 2$ (for all $j \ge 1, n \ge 2^j + 1$)!
   - Prove the **upper bound** for ALL $x \in \{1, \dots, 2^n - 2\}$ (find the exact invariant / run-length / carry-automaton Lyapunov / suffix-monotone potential that bounds every seed in $O(1)$ lines, NOT just finite verification!).
   - Also check whether $F$ is conjugate to a known automaton or bit-carry map (`N0`/`N1`/`N2` honest novelty check!).

### Target 2 (Secondary — High-Value Generalization): $\mathbb{Z}/4\mathbb{Z}$ Alternating-Product Matching Obstruction (Anomaly B)
For $E = \omega_1 \otimes \omega_2$ on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^2$ (CP rank 4 over $\mathbb{F}_2$), we proved $\operatorname{rank}_{\mathbb{Z}/4}(T) = 5 \iff$ the marked set $\{(u,v) \in \mathbb{P}^1(\mathbb{F}_2)^2 : X(u,u,v,v)=0\}$ is a partial matching of $K_{3,3}$.
1. **Give a short, conceptual algebraic proof** of the $k=2$ Theorem B1 (no brute-force 45-decomposition enumeration needed — explain *structurally* why the 18 row/col pairs of marks are the exact vanishing locus of the $\mathbb{Z}/4$ Witt-1 lift obstruction!).
2. **Test and characterize the generalization** to:
   - **(i) 3-fold alternating product** $E_3 = \omega_1 \otimes \omega_2 \otimes \omega_3$ on $(\mathbb{F}_2^2)^{\otimes 6}$ (binary CP rank $2^3 = 8$ — does the $\mathbb{Z}/4$ obstruction generalize to a clean hypergraph/matching condition on $\mathbb{P}^1(\mathbb{F}_2)^3$?), AND/OR
   - **(ii) General alternating form $\omega$ on $\mathbb{F}_2^3$ or $\mathbb{F}_2^4$** (e.g., $\omega \otimes \omega'$ on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^4$ or $\mathbb{F}_2^3 \otimes \mathbb{F}_2^3$, where binary rank of $\omega$ on $\mathbb{F}_2^4$ is 4 -> tensor product rank 8 or 16) OR **over $\mathbb{Z}/p^2\mathbb{Z}$ for odd primes $p = 3$**!
   Run a fast exact oracle (`verify_wave2b_proofs.py` / `.c`, zero floats) to verify every theorem and test the generalization!

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_arith_tensor/analytic_proof/verify_wave2b_proofs.py` (exact `int`/`Fraction`, `0` bare `assert`s, exits `0`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_arith_tensor/analytic_proof/WAVE2B_ANALYTIC_PROOFS.md` (`<= 140` lines): exact verdicts (`PROVED_UNIVERSAL` / `SHARP_BOUNDARY` / `PARTIAL`), clean proofs of Theorem A1, A2, B1 (+ B2 generalization), oracle SHA-256, novelty `N0`/`N1`/`N2`, and Phase-2 Lean 4 formalization readiness!
