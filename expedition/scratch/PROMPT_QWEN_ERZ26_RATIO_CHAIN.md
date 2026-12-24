Task: Test our brand-new **Nonlinear Mediant / Ratio-Interlacing Induction Chain** for **OPEN Conjecture 4.6 of `[ERZ26]`** ($B_n(t; 123, 132)$ log-concave for ALL $n \ge 1$) — and check whether an exact nonlinear ratio-bracket or mediant/Cauchy-Schwarz invariant closes ALL-$n$ log-concavity!

### The Key Breakthrough Observation (Why Linear/Bilinear Cones Failed!)
Earlier (`erz26_conj46_proof_receipt.txt`), linear/bilinear cones had `CLOSED_CONE_SIZE = 0`, yet **mutual-$t$ sandwich** held through $n = 250$:
- $E_{n+1} = E_n + t D_n$, $D_{n+1} = D_n + t B_{n-1}$, $B_n = E_n + D_n$.
- Define adjacent ratios $r_k(P) := p_{k+1} / p_k$ (exact `fractions.Fraction`).
- Then:
  - $P$ is LC $\iff r_k(P) \le r_{k-1}(P)$.
  - $E_n \preceq_{\mathrm{LR}} t D_n \iff r_k(E_n) \le r_{k-1}(D_n)$.
  - $D_n \preceq_{\mathrm{LR}} t E_n \iff r_k(D_n) \le r_{k-1}(E_n)$.
- **MEDIANT PROPAGATION (NONLINEAR!):**
  1. From $E_{n+1} = E_n + t D_n$: $r_k(E_{n+1}) = \mathrm{mediant}(r_k(E_n), r_{k-1}(D_n)) \in [r_k(E_n), r_{k-1}(D_n)]$ AUTOMATICALLY whenever $r_k(E_n) \le r_{k-1}(D_n)$!
  2. From $D_{n+1} = D_n + t B_{n-1}$: if $r_k(D_n) \le r_{k-1}(B_{n-1})$, then $r_k(D_{n+1}) \in [r_k(D_n), r_{k-1}(B_{n-1})]$ AUTOMATICALLY!
  3. **HALF THE MUTUAL-$t$ SANDWICH CLOSES IN ONE LINE:** $r_k(E_{n+1}) \le r_{k-1}(D_n) \le r_{k-1}(D_{n+1})$!!
  4. **THE OTHER HALF CLOSES IMMEDIATELY IF** $r_{k-1}(B_{n-1}) \le r_{k-1}(E_n)$ (i.e., $B_{n-1} \preceq_{\mathrm{LR}} E_n$), giving $r_k(D_{n+1}) \le r_{k-1}(B_{n-1}) \le r_{k-1}(E_n) \le r_{k-1}(E_{n+1})$!!

### Exact Investigation & Proof Attack (Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_ratio_chain/probe_ratio_chain.py`)
1. **Check the Mediant Chain Conditions for ALL $n \le 120$ (exact `int` / `Fraction`):**
   - Check (C1) $r_k(E_n) \le r_{k-1}(D_n)$ ($E_n \preceq_{\mathrm{LR}} t D_n$)
   - Check (C2) $r_k(D_n) \le r_{k-1}(E_n)$ ($D_n \preceq_{\mathrm{LR}} t E_n$)
   - Check (C3) $r_k(D_n) \le r_{k-1}(B_{n-1})$ ($D_n \preceq_{\mathrm{LR}} t B_{n-1}$)
   - Check (C4) $r_k(B_{n-1}) \le r_k(E_n)$ ($B_{n-1} \preceq_{\mathrm{LR}} E_n$)
   - Check (C5) $r_k(E_n) \le r_k(B_n)$ and $r_k(D_n) \le r_k(B_n)$? (Which way does $B_n$ sit relative to $E_n, D_n$?)
   - Check (C6) **Explicit closed-form ratio envelope**! Using our exact single-sum formula $b_{n,k} = \sum_j \binom{k+2-j}{j} \binom{n-k-2+j}{k}$ (and $e_{n,k}, d_{n,k}$), inspect the ACTUAL values of $r_k(E_n), r_k(D_n), r_k(B_n)$ and the **ratio of ratios** $r_k(P)/r_{k-1}(P)$ AND the **mediant weight ratio** $\alpha_{n,k} = d_{n,k-1}/e_{n,k}$ and $\beta_{n,k} = b_{n-1,k-1}/d_{n,k}$!
2. **Test Closing LC of $E_{n+1}$ and $D_{n+1}$ via Monotone Mediant Weights!**
   - **CRITICAL LEMMA (Weighted-Average / Mediant Monotonicity):**
     Suppose $u_k = \frac{a_k + \alpha_k b_k}{1 + \alpha_k}$ where $a_k \le b_k$, $a_k$ is decreasing in $k$, and $b_k$ is decreasing in $k$.
     When is $u_k \le u_{k-1}$?
     Compute $u_{k-1} - u_k$! If **$\alpha_k \le \alpha_{k-1}$** (i.e., the weight on the LARGER sequence $b_k$ is **DECREASING in $k$**!), THEN $u_k \le u_{k-1}$ **HOLDS UNCONDITIONALLY BY 3 LINES OF ELEMENTARY ALGEBRA!!**
     CHECK WHAT $\alpha_k \le \alpha_{k-1}$ MEANS FOR $E_{n+1} = E_n + t D_n$:
     $\alpha_{n,k} = \frac{d_{n, k-1}}{e_{n, k}}$!
     $\alpha_{n, k} \le \alpha_{n, k-1} \iff \frac{d_{n, k-1}}{e_{n, k}} \le \frac{d_{n, k-2}}{e_{n, k-1}} \iff \frac{d_{n, k-1}}{d_{n, k-2}} \le \frac{e_{n, k}}{e_{n, k-1}} \iff r_{k-2}(D_n) \le r_{k-1}(E_n)$ (wait — check BOTH directions! Wait: $r_{k-2}(D_n) \ge r_{k-1}(E_n)$ means $\alpha_{n,k}$ is INCREASING, not decreasing! Check what the actual sign of $\alpha_{n,k} - \alpha_{n,k-1}$ is AND whether `E_n` & `D_n` satisfy the exact **2-variable mediant monotonicity inequality** $(a_{k-1}-a_k) + \alpha_k \alpha_{k-1}(b_{k-1}-b_k) + \alpha_{k-1}(b_{k-1}-a_k) + \alpha_k(a_{k-1}-b_k) \ge 0$!).
   - **ALSO CHECK THE EXACT OPPOSITE FACTORIZATION / 2-STEP & $n$-STEP RATIO BOUNDS:**
     Check if there exists an explicit rational function $f(n, k)$ such that for ALL $n \ge N_0$ and ALL $k$:
     - Does $\frac{e_{n, k+1}}{e_{n, k}}$ lie in an explicit tight interval $[L_E(n,k), U_E(n,k)]$ that satisfies $U_E(n, k) \le L_E(n, k-1)$ (wait: if $U_E(n,k) \le L_E(n,k-1)$ for all $n \ge N_0$, that would prove ALL-$n$ LC of $E_n$ in ONE LINE!)?
     - Check the EXACT gap $r_{k-1}(B_n) - r_k(B_n)$ and $r_{k-1}(B_n) / r_k(B_n)$ across ALL $n \le 120$ and ALL $k$! How big is the ratio $r_{k-1}(B_n)/r_k(B_n)$? Does it stay bounded away from $1$ by $\Omega(1/k)$ or $\Omega(1/n)$?
     - **CRITICAL CHECK ON $b_{n,k} = \sum_j \binom{k+2-j}{j} \binom{n-k-2+j}{k}$:**
       Since $b_{n,k} = \sum_j w_{k,j} \binom{n-k-2+j}{k}$ where $w_{k,j} = \binom{k+2-j}{j}$, check the **EXACT** $B_n(t)$ recurrence **in $n$** vs **ratio $b_{n, k+1}/b_{n, k}$** AND check **Saddle-Point / Exact Explicit Bounds on $b_{n,k}$** OR **exact Cauchy-Schwarz / Newton / real-rooted majorant**!
       Wait: ALSO check **is $B_n(t)$ ULTRA-log-concave after a shift, or is $B_n(t) + c t^d$ real-rooted, or is $(1 + \alpha t)^m B_n(t)$ real-rooted, or does $B_n(t)$ have a real-rooted decomposition $B_n(t) = P_n(t) + t Q_n(t)$ with interlacing roots?!**
       (WAIT A SECOND! TEST IF $E_n(t)$ OR $D_n(t)$ IS REAL-ROOTED, OR CHECK THE ROOTS OF $B_n(t), E_n(t), D_n(t)$! We know $B_n$ has complex roots for $n=7..30$, so check how close to real they are and whether $E_n, D_n$ have complex roots too!)

### Strict Requirements
- Pure exact `int` / `fractions.Fraction` Python for all inequality checks (0 bare `assert`s; runtime `<= 10s`).
- Verify 3x parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and write deterministic JSON cert `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_ratio_chain/ERZ26_RATIO_CHAIN_CERT.json`.
- Write concise structured receipt (`<= 25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_ratio_chain_receipt.txt` reporting exact PASS/FAIL + minimal witness for C1..C6, mediant closure status, ratio-envelope status, and any closed all-$n$ proof route discovered!
