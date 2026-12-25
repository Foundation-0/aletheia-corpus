# Task: Solve Real-Time Power Grid N-k Cascading Blackout Screening & Correlated-Nuisance PMU Sensor Placement (`gridschur-pmu`)

## Civilizational & Industrial Open Problem
Decarbonizing electrical power grids (high inverter-based solar/wind/battery penetration, lower rotational inertia, growing extreme-weather & cyber-attack threats) face TWO acute real-time mathematical bottlenecks in control-room Energy Management Systems (EMS):
1. **The Combinatorial $N-k$ Cascading Contingency Wall:** Checking whether losing $k = 2$ or $k = 3$ transmission lines simultaneously causes thermal overload or grid islanding/blackout requires solving $\binom{E}{k}$ perturbed network Laplacian systems $L' \theta = p$. For a 500-bus grid ($E \approx 750$ lines), $\binom{750}{2} = 280{,}875$ and $\binom{750}{3} \approx 7.0 \times 10^7$ contingencies — dense $O(n^3)$ refactorization takes hours to weeks, whereas grid operators need real-time screening in **seconds**!
2. **The Correlated-Nuisance PMU Placement & Stealth-Attack Wall:** Phasor Measurement Units (PMUs) cost `$40K–$100K` per installation. Standard greedy PMU placement assumes diagonal/uncorrelated measurement noise, ignoring strongly correlated weather/renewable/load-swing ambient disturbances across neighboring buses — leaving control rooms blind to stealthy false-data-injection (FDI) cyber-attacks and incipient oscillations by up to two orders of magnitude in SNR!

## Core Mathematical Weapons (Grounded in Our Verified Exact Theorems)
1. **Exact Rank-$k$ Woodbury–Schur Line-Outage & Islanding Kernel:**
   Losing a set $S$ of $k$ lines with branch-incidence columns $B_S \in \mathbb{R}^{n \times k}$ and susceptances $D_S$ perturbs the susceptance Laplacian by $L_S = L - B_S D_S B_S^\top$. By exact Woodbury–Schur complement:
   - Exact **islanding / topological-collapse certificate** in $O(k^3)$: the reduced $k \times k$ transfer matrix $M_S := I_k - D_S^{1/2} B_S^\top L^+ B_S D_S^{1/2}$ is singular ($\det M_S = 0$) **if and only if** removing $S$ disconnects (islands) the grid!
   - Exact **Line Outage Distribution Factors (LODF)** and post-contingency flows on ALL $E$ lines via a $k \times k$ linear solve ($k \in \{1,2,3\}$) instead of an $n \times n$ refactorization!
2. **Exact $O(E \cdot d^2)$ Cauchy–Binet / Faddeev–LeVerrier Global $k$-Outage Vulnerability Pushforward:**
   Rather than enumerating all $\binom{E}{k}$ tuples to quantify total $k$-line spanning-tree/conductance resilience, the weighted Gram pushforward
   $$\frac{1}{k!} \sum_{e_1,\dots,e_k} w_{e_1}\cdots w_{e_k} \det G_{e_1,\dots,e_k} = e_k(W) = [\lambda^k]\det(I_r + \lambda W)$$
   and Faddeev–LeVerrier adjugate recursion evaluate global $k$-tuple vulnerability AND single-line marginal $k$-contingency sensitivity $u_e^\top B_{k-1}(W) u_e$ across ALL $\binom{E}{k}$ combinations in polynomial time!
   *(Be 100% mathematically rigorous about what $e_k(W)$ computes exactly — e.g., weighted Kirchhoff effective-resistance / minor vulnerability index on a chosen spectral/modal subspace $d$ vs full exact Laplacian rank $n-1$ — verify every identity to exact machine/rational precision!)*
3. **Correlated-Nuisance $D_s$-Optimal PMU Placement & Schur-Whitened Fault/Cyber-Attack Detection (`SchurEig`):**
   Given signal sensitivity matrix $H$ (faults / cyber-attack injections / critical oscillation modes) and correlated ambient nuisance covariance $\Sigma_N = \sigma^2 I + U_N \Lambda_N U_N^\top$ (weather/load spatial correlation), maximizing the exact Schur-whitened information gain
   $$\Delta I(S) = \frac{1}{2} \log \det\!\big(I + \Sigma_S^{1/2} H_S^\top \Sigma_{N,SS}^{-1} H_S \Sigma_S^{1/2}\big)$$
   via incremental block-Schur updates + lazy accelerated submodular greedy (Minoux CELF) selects PMU sets that crush unwhitened diagonal-noise placement under correlated disturbances, AND pairs with exact Generalized Likelihood Ratio Test (GLRT) Schur-whitened bad-data/stealth-attack detection!

## Engineering & Scientific Deliverables (Inside `$PWD`: Clean, Self-Contained Open-Source Package `gridschur_pmu/`)
Build a rigorous, fast, production-quality power-systems engineering solver + realistic benchmark suite (pure CPU: Python 3 + NumPy/SciPy + optional compiled C99 fast path via `gcc -O3` — ZERO GPU, ZERO external cloud calls):

1. **Standard Power-Grid Testbeds (`gridschur_pmu/grids.py`):**
   - Include clean, accurately documented standard IEEE benchmark topologies (**IEEE 14-bus**, **IEEE 30-bus**, **IEEE 57-bus**, **IEEE 118-bus** with real branch topologies, reactances, and thermal limits) PLUS a realistic **500-bus synthetic meshed transmission grid** generator (planar/regional clusters + high-voltage tie lines + realistic renewable correlation clusters).
   - Verify connectivity, base-case DC power flow balance, and thermal margin sanity on all 5 testbeds.

2. **Exact Woodbury–Schur $N-1 / N-2 / N-3$ Contingency & Islanding Engine (`gridschur_pmu/contingency.py`):**
   - Vectorized exact $N-1$, $N-2$, and $N-3$ line-outage flow & islanding screener using $k \times k$ Schur-complement kernels (`k=1,2,3`), plus exact modal/subspace Cauchy–Binet / Faddeev–LeVerrier global $k$-tuple vulnerability scorer to prioritize top-risk corridors without brute-forcing all $\binom{E}{3}$ triplets!
   - **Head-to-head benchmark vs full dense/sparse refactorization (`scipy.sparse.linalg.spsolve`):**
     - Verify exact numerical agreement (`max |flow_schur - flow_exact| < 1e-11`, `100%` exact islanding detection match against graph BFS/DFS connected components!) on exhaustive $N-1$ and $N-2$ on IEEE 14/30/57/118 and sampled $N-2/N-3$ on 500-bus.
     - Measure real wall-clock throughput (contingencies/sec and end-to-end speedup `100x–10,000x`!).
     - Test Faddeev–LeVerrier corridor prioritization recall: how accurately does the $O(E d^2)$ pushforward rank the true top-1% worst $N-2$ / $N-3$ cascading contingencies on IEEE 118-bus and 500-bus? (Report exact recall@1% / NDCG honestly, including any failure modes!)

3. **Correlated-Nuisance $D_s$-Optimal PMU Placement & Stealth Cyber-Attack Detection (`gridschur_pmu/pmu_placement.py`):**
   - Implement exact incremental Schur-complement greedy (with CELF lazy evaluation) for correlated-nuisance $D_s$-optimal PMU placement.
   - Benchmark head-to-head against: (i) standard unwhitened diagonal-noise D-optimal placement, (ii) degree/betweenness centrality placement, and (iii) random placement across IEEE 30, IEEE 57, IEEE 118, and 500-bus grids under realistic spatially correlated renewable/weather nuisance ($\rho \in \{0.0, 0.5, 0.9, 0.99\}$).
   - Measure: exact Schur-whitened mutual information gain (nats), estimation MSE on target state/oscillation modes, and **ROC-AUC / detection rate at `1%` false-alarm rate** for stealthy False Data Injection (FDI) cyber-attacks and hidden line outages!
   - Verify the exact `nrdxp` complete-prefix information audit: demonstrate empirically that post-processing an ungrounded PMU subset cannot exceed its true $I(X; Y)$ ceiling, whereas adding a single Schur-optimal PMU jumps past the ceiling by exact $\Delta I(X; E \mid Y)$!

4. **Independent Exact Verification & Reproducibility Suite (`tests/verify_all.py`):**
   - Independent exact-$\mathbb{Q}$ (`fractions.Fraction`) small-grid oracle verifying:
     - Exact Woodbury–Schur islanding iff $\det M_S = 0$ on exact rational Laplacians
     - Exact Cauchy–Binet / Faddeev–LeVerrier pushforward equality (`0` floating-point error!)
     - Exact Schur-whitened vs unwhitened correlated-nuisance gain ratio (including `1002001/2001` exact rational witness!)
   - Full benchmark & parity suite passing cleanly in `-I -B`, `-I -O -B`, and `-I -B -W error` (`0` bare `assert`s, `0` `__pycache__`).
   - Generate `SHA256SUMS` (`sha256sum -c --strict SHA256SUMS` OK) and clean industry-ready `README.md` (ZERO `/home/<user>` paths, ZERO internal IDs, ZERO model/CLI names).

## Deliverable
Write a crisp engineering & benchmark receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS14_GRIDSCHUR_PMU_RECEIPT.md` summarizing:
- Exact $N-1 / N-2 / N-3$ throughput, speedup vs `spsolve`, numerical max error, and 100% islanding accuracy across IEEE 14/30/57/118 + 500-bus
- Faddeev–LeVerrier $O(E d^2)$ contingency prioritization recall & any honest failure modes
- Correlated-nuisance PMU placement SNR / MSE / FDI cyber-attack detection AUC gains vs unwhitened & centrality baselines across $\rho \in \{0.0, 0.5, 0.9, 0.99\}$
- Verification summary (`3× -I` parity, exact-$\mathbb{Q}$ oracle checks, `SHA256SUMS`).
