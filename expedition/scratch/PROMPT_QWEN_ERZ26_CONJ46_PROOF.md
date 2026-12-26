**FRONTIER OPEN CONJECTURE ATTACK: Unconditional All-$n$ Proof Search for `[ERZ26]` Conjecture 4.6 (Log-Concavity of $B_n(t; 123, 132)$)**

## Mathematical Setup (100% Verified to $n = 200$ in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal687_erz26_conj46/ERZ26_CONJ46_CERT.json`)
Let $B_n(t) = B_n(t; 123, 132) = \sum_{\pi \in \mathrm{Av}_n(123, 132)} t^{\mathrm{bdes}(\pi)}$, where $\mathrm{bdes}(\pi) = |\{k : \pi_k > \pi_{k+1} + 1\}|$.
We ALREADY have the exact combinatorial decomposition (verified against brute force $n \le 9$ and exact DP $n \le 200$):
- Initial values: $B_0 = 1, B_1 = 1, E_0 = 0, E_1 = 1, D_n = B_n - E_n$ ($D_1 = 0$, $B_2 = 2, E_2 = 1, D_2 = 1$, $B_3 = 2+2t, E_3 = 1+t, D_3 = 1+t$).
- **STRICTLY NONNEGATIVE 3-STATE SYSTEM** (for all $n \ge 2$):
  $$B_n = E_n + D_n, \qquad E_{n+1} = E_n + t D_n, \qquad D_{n+1} = D_n + t B_{n-1}.$$
  Equivalently, eliminating $E_n$ and $D_n$ gives $B_n = 2 B_{n-1} + (t-1) B_{n-2} + t(t-1) B_{n-3}$ ($n \ge 4$), with GF $F(x,t) = \frac{1 - x + (1-t)x^2 - (1-t)^2 x^3}{1 - 2x - (t-1)x^2 - t(t-1)x^3}$.
- Crucially: $B_n(t)$ is **NOT real-rooted** for $n \ge 7$ (so Sturm/interlacing/Pólya-frequency methods fail), and **NOT ultra-log-concave** from $n = 11$, **YET** log-concavity $c_k^2 \ge c_{k-1} c_{k+1}$ holds through $n = 200$ (min margin $23$ at $n=4, k=1$)!

## Your Mission (Exact Algebra + Python Exact-`int` Exploration -> Unconditional Proof!)
Work strictly inside CWD (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_proof/`). Use ONLY Python stdlib `int`/`fractions.Fraction` (0 floats, 0 bare `assert`s).

1. **Test the Cyclic LR-Dominance / Sandwich Invariant First!**
   For polynomials $P(t) = \sum p_k t^k$, $Q(t) = \sum q_k t^k$ with nonnegative coefficients and no internal zeros, write $P \preceq_{\mathrm{LR}} Q$ iff $p_k q_{k+1} \ge p_{k+1} q_k$ for all $k$ (equivalently $p_i q_j \ge p_j q_i$ for all $i \le j$).
   Note the **Sandwich Log-Concavity Lemma**: if $P, Q$ are log-concave (no internal zeros) and $P \preceq_{\mathrm{LR}} Q \preceq_{\mathrm{LR}} t P$, then $P + Q$ is log-concave AND $P \preceq_{\mathrm{LR}} P + Q \preceq_{\mathrm{LR}} Q$.
   TEST IN EXACT `int` FOR $n = 2..100$:
   - Does $B_{n-1} \preceq_{\mathrm{LR}} D_n \preceq_{\mathrm{LR}} E_n \preceq_{\mathrm{LR}} t B_{n-1}$ hold for all $n$? (Or what is the EXACT LR-ordering among $B_{n-1}, D_n, E_n, B_n, t B_{n-1}, t D_n, t E_n$? Be 100% honest — report the FIRST counterexample if ANY pair fails!)
   - Check ALSO the **2-step / shifted / weighted LR-dominance** relations and **coefficient-wise $q$-log-concavity / strong $q$-log-concavity** (Sagan 1992, Wang–Yeh 2007, Chen–Wang–Yang 2010):
     - Does $B_n(t)^2 - B_{n-1}(t) B_{n+1}(t)$ have all nonnegative coefficients (or $E_n^2 - E_{n-1} E_{n+1}$, $D_n^2 - D_{n-1} D_{n+1}$)?
     - Does $B_{n+1}(t) B_{n-1}(t) - B_n(t)^2$ have fixed sign?
     - Look at the **explicit algebraic cross-differences**! E.g. define $\Delta(P, Q)_k = P_k Q_{k+1} - P_{k+1} Q_k$ (and $\Delta_0(P, Q)_k = P_k Q_k - P_{k+1} Q_{k-1}$). Since $(E, D, B)$ satisfies linear transitions with coefficients in $\{0, 1, t\}$, ANY quadratic form in $(E_n, D_n, B_{n-1})$ satisfies a LINEAR recurrence in quadratic forms of $(E_{n-1}, D_{n-1}, B_{n-2})$!!
2. **CONIC / POSITIVITY-CONE SEARCH OVER QUADRATIC FORMS IN $(E_n, D_n, B_{n-1})$!**
   THIS IS THE KILLER IDEA:
   Notice the vector of polynomials $v_n = (E_n, D_n, B_{n-1})$ transitions via $v_{n+1} = M(t) v_n$ where $M(t) = \begin{pmatrix} 1 & t & 0 \\ 0 & 1 & t \\ 1 & 1 & 0 \end{pmatrix}$.
   For any pair $(P, Q)$ of sequences and shift $s \in \mathbb{Z}$, the bilinear Toeplitz/Hankel-like functional
   $$J_s(P, Q)_k := P_k Q_{k+s} - P_{k+1} Q_{k+s-1}$$
   (note: $J_0(P, P)_k = P_k^2 - P_{k+1} P_{k-1}$ is **log-concavity**! $J_1(P, Q)_k = P_k Q_{k+1} - P_{k+1} Q_k$ is **$P \preceq_{\mathrm{LR}} Q$**! $J_0(P, Q)_k = P_k Q_k - P_{k+1} Q_{k-1}$ is **$Q \preceq_{\mathrm{LR}} t P$**!)
   satisfies **EXACT LINEAR IDENTITIES** under $v_{n+1} = M(t) v_n$!
   CHECK WHETHER THERE EXISTS A FINITE SET OF NONNEGATIVE BILINEAR INVARIANTS $\{J_{s_i}(u_i, w_i) \ge 0\}$ (on $(E_n, D_n, B_{n-1})$ or on a slightly refined state vector like $(E_n, D_n, E_{n-1}, D_{n-1})$ or the combinatorial prefix/suffix pieces!) THAT MAPS INTO ITS OWN **NONNEGATIVE LINEAR CONE** UNDER $n \mapsto n+1$!!
   - Check ALSO a **combinatorial / injective proof** (Krattenthaler / Sagan / involution on pairs of permutations or lattice paths in $\mathrm{Av}_n(123,132)$ — note $|\mathrm{Av}_n(123,132)| = 2^{n-1}$ corresponds to binary strings of length $n-1$!! Wait: WHAT IS $\mathrm{bdes}(\pi)$ ON BINARY STRINGS OF LENGTH $n-1$?! Derive the EXACT bijection between $\mathrm{Av}_n(123, 132)$ and $\{0,1\}^{n-1}$ and express $\mathrm{bdes}$ as a LOCAL pattern count on binary words! That might make the proof 5 lines via a **finite-state Markov/transfer matrix**, **Krattenthaler/Gessel–Viennot**, or **explicit binary-word involution**!!).
   - Check ALSO **real-part / root-locus / explicit closed-form recurrence / asymptotic + finite threshold** if an exact inductive cone closes only above some $n_0$ (e.g., for all $n \ge n_0$, plus exact verification $n < n_0$).
3. **Deliverables (strictly honest Law 4!):**
   - Write `./probe_conj46_proof.py` (stdlib exact `int`/`Fraction`, 0 bare `assert`s, `3x -I` bit-exact parity) testing EVERY candidate invariant and checking EVERY algebraic identity symbolically/exactly!
   - Write `./CONJ46_PROOF_REPORT.md` (<= 80 lines) detailing:
     - Exact binary-string bijection for $\mathrm{Av}_n(123, 132) \leftrightarrow \{0,1\}^{n-1}$ and exact local formula for $\mathrm{bdes}$!
     - Exact truth table of ALL LR-dominance / quadratic-cone invariants for $n = 1..100$.
     - Whether an **UNCONDITIONAL ALL-$n$ PROOF** is CLOSED (give the COMPLETE step-by-step elementary proof + exact algebraic identities ready for Pure-`Init` Lean 4!) OR the exact minimal obstruction blocking closure if still open.
   - Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_proof_receipt.txt` (<= 25 lines: `STATUS=PROVED_ALL_N` or `STATUS=PARTIAL_OBSTRUCTION`, `BINARY_BIJECTION=...`, `CLOSED_CONE_SIZE=...`, `BASE_CASE_N0=...`, `CHECKS_PASSED=...`, `CERT_SHA256=...`, `VERDICT=PASS`).
