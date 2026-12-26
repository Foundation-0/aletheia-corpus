Task: Attack OPEN Conjecture 4.6 of `[ERZ26]` (all-$n$ log-concavity of $B_n(t; 123, 132)$) via our newly spotted **exact rational generating function -> Fibonacci-binomial single-sum closed form -> discrete Prékopa / paired-index / $TP_2$ proof**!

### Background (Already Verified in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_proof/probe_conj46_proof.py`)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_proof_receipt.txt` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_proof/probe_conj46_proof.py` first.
We already verified:
- $B_1 = 1, B_2 = 2, B_3 = 2 + 2t$, and for $n \ge 4$:
  $B_n(t) = 2 B_{n-1}(t) + (t - 1) B_{n-2}(t) + t(t - 1) B_{n-3}(t)$.
- The denominator of the generating function $G(x, t) = \sum_{n \ge 1} B_n(t) x^n$ is:
  $$D(x, t) = 1 - 2x - (t-1)x^2 - t(t-1)x^3 = (1 - x)^2 - t x^2 (1 - x) - t^2 x^3.$$
- Dividing by $(1-x)^2$ and expanding in powers of $t$ yields the Fibonacci-binomial identity:
  $$[t^k] \frac{1}{D(x, t)} = \frac{1}{(1-x)^{k+2}} \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k-j}{j} x^{2k-j},$$
  so $[x^n t^k] \frac{1}{D(x, t)} = \sum_{j=0}^{\lfloor k/2 \rfloor} \binom{k-j}{j} \binom{n - k + j + 1}{k + 1}$!

### Exact Investigation & Proof Goals (Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof/probe_binomial_proof.py`)
1. **Derive & Verify the Exact Single-Sum Closed Form for $b_{n, k} = [t^k] B_n(t)$:**
   - Compute the exact numerator $N(x, t)$ of $G(x, t) = \sum_{n \ge 1} B_n(t) x^n = N(x, t) / D(x, t)$ (and also for $A_n, C_n, F_n, E_n, D_n$!).
   - Simplify $b_{n, k} = [x^n t^k] G(x, t)$ into the cleanest possible **single-sum** closed form $\sum_j F(n, k, j)$ (check whether combining the numerator terms collapses into ONE clean positive product of binomials or a tiny 2-term combination; check $b_{n,k}$ exact equality against the recurrence for all $1 \le n \le 120$!).
   - Also check the **reparameterized index** $m = k - j$ (so $j = k - m$) and $s = 2k - j$ and $r = n - 2k + j$: inspect which index makes the summand $F(n, k, \cdot)$ cleanest!
2. **Test ALL Elementary All-$n$ Log-Concavity Proof Routes on $b_{n,k} = \sum_i F(n, k, i)$:**
   - **Route A (Discrete Prékopa / Joint Log-Concavity of $F(n, k, i)$):**
     By the discrete Prékopa theorem (Hoggar / Liggett / Brändén / Murota $L^\natural$- or $M^\natural$-concavity, or direct pairing $(i_1, i_2) \leftrightarrow (\lfloor (i_1+i_2)/2 \rfloor, \lceil (i_1+i_2)/2 \rceil)$ or shift by $0/\pm 1$), check whether for EVERY $n \le 60$, EVERY $k$, and EVERY pair $(i_1, i_2)$:
     - **A1 (Symmetric index-sum pairing):** Given $S = i_1 + i_2$, let $q = \lfloor S/2 \rfloor, r = \lceil S/2 \rceil$ (or shift $i_1, i_2$ in $j$, $m=k-j$, or $s=2k-j$). Does the symmetrized pair-kernel
       $$F(n, k, i_1) F(n, k, i_2) + F(n, k, i_2) F(n, k, i_1) - F(n, k-1, i_1) F(n, k+1, i_2) - F(n, k-1, i_2) F(n, k+1, i_1)$$
       or a **shifted pairing** $(i_1, i_2) \mapsto (i_1 + \delta, i_2 - \delta)$ satisfy pointwise nonnegativity for ALL $(n, k, i_1, i_2)$?!
     - **A2 (Local $2\times 2$ Prékopa conditions on $F(n, k, i)$):** Check ALL 3 discrete concavity conditions on $F(n, k, i)$ (for $i \in \{j, m=k-j, s=2k-j\}$):
       (i) $F(k, i)^2 \ge F(k-1, i) F(k+1, i)$ (LC in $k$),
       (ii) $F(k, i)^2 \ge F(k, i-1) F(k, i+1)$ (LC in $i$),
       (iii) $F(k, i)^2 \ge F(k-1, i-1) F(k+1, i+1)$ AND $F(k, i) F(k, i+1) \ge F(k-1, i) F(k+1, i+1)$ (and reverse diagonal $F(k, i)^2 \ge F(k-1, i+1) F(k+1, i-1)$, $F(k, i) F(k, i+1) \ge F(k+1, i) F(k-1, i+1)$).
       **CRITICAL THEOREM TO REMEMBER:** If a nonnegative grid $F(k, i)$ satisfies **BOTH** $F(k, i) F(k, j) \ge F(k-1, i) F(k+1, j)$ for $i \le j$ (NO — wait: if $F$ is **log-supermodular / $TP_2$** vs **log-submodular**) AND **diagonal log-concavity**:
       Specifically, **Theorem (Discrete Prékopa / Wang–Yeh / Chen–Wang):** If $F(k, i) \ge 0$ is supported on an interval in $i$ for each $k$ and satisfies BOTH:
       - $F(k, i) F(k, i+1) \ge F(k-1, i) F(k+1, i+1)$ (or $F(k-1, i+1) F(k+1, i)$) AND
       - $F(k, i)^2 \ge F(k-1, i) F(k+1, i)$ (or $F(k,i)F(k,j) \ge F(k-1,i-1)F(k+1,j+1)$ / `2x2` condition),
       THEN $c_k = \sum_i F(k, i)$ is log-concave in $k$! Test EVERY variant of the $2\times 2$ pairing theorem explicitly and check for ZERO violations across $n \le 60$!
   - **Route B (Split $B_n = E_n + D_n$ or $1/D(x,t)$ Binomial-Sum Positivity):**
     If $B_n$ has a tiny boundary defect (e.g. at $k=0$ or $k=1$ because of the numerator $N(x,t)$), test whether:
     - First prove $c_{n,k} = [x^n t^k] 1/D(x,t)$ is log-concave (or strictly LC) for ALL $n, k$!
     - OR write $B_n(t)$ directly via $A_n, C_n, F_n$ or $E_n, D_n$ closed forms!
     - Test if $b_{n,k} = \sum_i F(n, k, i)$ with a **single explicit algebraic $2\times 2$ inequality** (provable purely by clearing factorials into a polynomial inequality in $(n, k, i_1, i_2)$!) proves $b_{n,k}^2 - b_{n,k-1} b_{n,k+1} \ge 0$ for ALL $n \ge 1, k \ge 0$!
   - **Route C (Explicit Rational Function / Hadamard / Real-Rooted Factor or Saddle-Point + Exact Finite Bound):**
     If Route A/B hits a genuine finite-sign obstruction for some $(i_1, i_2)$ pair, find the EXACT minimal counterexample $(n, k, i_1, i_2)$ AND check whether:
     - Grouping consecutive $i$'s (e.g. pairing $i$ with $i+1$, or shifting by $\delta = \lfloor (i_2 - i_1)/2 \rfloor$ in the Hoggar/Liggett/Davenport–Pólya theorem) eliminates ALL negative pairs!
     - Check **Hoggar / Davenport–Pólya / Sagan–Yeh** condition: for fixed $n, k, S$, is $\sum_{i+j=S} (F(k, i) F(k, j) - F(k-1, i) F(k+1, j)) \ge 0$ for EVERY $(n, k, S)$?! (Note: summing over $i+j=S$ is a **strictly weaker** sufficient condition than pairwise nonnegativity, AND if $F(k, i)$ is the exact summand of $b_{n,k}$ then $\sum_S [\dots] = b_{n,k}^2 - b_{n,k-1} b_{n,k+1}$!)
     - Check ALSO the shifted diagonal sum $\sum_{i+j=S} (F(k, i) F(k, j) - F(k-1, i-1) F(k+1, j+1))$ and $\sum_{i+j=S} (F(k, i) F(k, j) - F(k-1, i+1) F(k+1, j-1))$ — ANY fixed integer shift $\Delta \in \{-2, -1, 0, 1, 2\}$ satisfies $\sum_S \sum_{i+j=S} F(k-1, i+\Delta) F(k+1, j-\Delta) = b_{n, k-1} b_{n, k+1}$!!
     **READ THAT AGAIN:**
     For ANY integer shift $\Delta$ (or even any shift depending on $S$!), $b_{n, k-1} b_{n, k+1} = \sum_{i, j} F(k-1, i+\Delta) F(k+1, j-\Delta)$!
     Wait: if you let $F(k, i)$ have peak at $i^*(k) \approx \alpha k$, then $i^*(k-1) + i^*(k+1) \approx 2 i^*(k)$, AND the shift $i^*(k+1) - i^*(k-1) \approx 2\alpha \in [0, 1]$! That means shifting by $\Delta = 0$ OR $\Delta = 1$ (or half-shift in $(m, j)$!) aligns the peaks of $F(k-1, \cdot)$ and $F(k+1, \cdot)$ directly under $F(k, \cdot)^2$!!

### Strict Requirements
- Pure exact `int` / `fractions.Fraction` Python ONLY (0 bare `assert`s, 0 floats in proof checks).
- Keep runtime `<= 10s` per run.
- Verify 3x parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and deterministic JSON certificate `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof/ERZ26_BINOMIAL_CERT.json`.
- If you find an ALL-$n$ algebraic proof (e.g., exact factorial-cleared polynomial identity showing EVERY slice/pair is $\ge 0$ for all $n, k$), state the COMPLETE, SELF-CONTAINED, RIGOROUS PROOF step by step in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof/PROOF_NOTE.md` AND verify every algebraic identity symbolically/exactly in Python!
- Write a crisp structured receipt (`<= 25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_binomial_proof_receipt.txt`.
