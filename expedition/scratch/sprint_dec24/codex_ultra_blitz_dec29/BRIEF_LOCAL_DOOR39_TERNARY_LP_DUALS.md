# Door 39: Exact Rational Linear-Programming Dual Certificates for New Ternary Linear-Code Upper Bounds

## Objective
Construct and independently verify in **exact rational arithmetic (`fractions.Fraction` / `int`, ZERO floating-point tolerance)** a portfolio of **new upper-bound improvements (or exact sharpenings of Grassl's `codetables.de` live bounds)** on the maximum dimension $k_3(n, d)$ (or minimum block length $n_3(k, d)$) of linear codes $[n, k, d]_3$ over $\mathbb{F}_3$ (and if fruitful, $\mathbb{F}_4$ / $\mathbb{F}_2$ side-checks), using:
1. **Weight-Divisibility & Modular-Weight Restrictions (Weight-Mod-3 / Residual-Code / Griesmer-MacWilliams Inequalities):**
   - For any $[n, k, d]_3$ linear code, combine the classical Delsarte / MacWilliams linear programming inequalities ($A_0 = 1$, $A_i \ge 0$, $A_i = 0$ for $1 \le i < d$, $B_j = \frac{1}{3^k} \sum_{i=0}^n A_i K_j(i; n, 3) \ge 0$, $B_0 = 1$, plus $B_1 = 0$ if no zero coordinate, $B_2 = 0$ for projective/non-repeated columns, $A_i \equiv 0 \pmod 2$ since $c \leftrightarrow -c$) with:
   - **Residual-code divisibility & zero-weight constraints:** If $c \in C$ has weight $w$, the residual code $\text{Res}(C, c)$ is an $[n-w, \ge k-1, \ge \lceil d - 2w/3 \rceil]_3$ code! Whenever the exact Griesmer bound (or a previously proved upper bound $n_3(k-1, d') > n - w$) proves NO $[n-w, k-1, d']_3$ code exists, we get the **100% rigorous zero-weight constraint $A_w = 0$**!
   - **Higher-order / split weight enumerator & MacWilliams-Extension / Ward divisibility constraints** (e.g., $A_w$ parity / multiples of $2$ / exact divisibility by $3^r$ for self-orthogonal / divisible subcodes, shortening/puncturing coupling inequalities, and $B_j$ lower bounds from minimum dual distance $d^\perp$!).
   - **Exact Rational Dual LP Certificates (Farkas Lemma):** Do NOT trust a floating-point LP solver alone! Use `scipy.optimize.linprog` (HiGHS) ONLY as an oracle to discover promising candidate $(n, k, d)$ targets where the tightened LP + residual-code exclusions proves infeasibility, then **project / lift the dual vector to exact rational numbers `y ∈ Q^m` (`fractions.Fraction` / common denominator `int`)** and prove algebraically with ZERO floating-point arithmetic that:
     $$y^\top A \ge 0 \quad \text{and} \quad y^\top b < 0$$
     (or strictly $M_{\text{upper}} < 3^k$ when bounding $\sum_{i=0}^n A_i = 3^k$, with exact strict gap $\Delta = 3^k - M_{\text{upper}} > 0$!).
2. **Live Prior-Art Grounding Against Markus Grassl's `codetables.de` (Law 4 — ZERO Title-Memory Claims!):**
   - Fetch the LIVE current upper bounds for $\mathbb{F}_3$ from `https://www.codetables.de/` (or its exact CGI endpoints / public tables; pin fetched pages/timestamps + SHA-256 receipts under `prior_art/`).
   - Also check recent literature / Brouwer–Grassl updates / ternary linear code tables (`2024–2026` arXiv papers on ternary linear codes / optimal ternary codes / divisible codes) via public HTTP fetches if needed, and verify EVERY claimed improvement strictly beats the LIVE `codetables.de` upper bound $k_{\text{upper}}(n, d)$!
   - If a candidate matches an already-known bound rather than beating live `codetables.de`, tag it honestly as `N0` (independent formal dual certificate reproducing known bound) and keep hunting across $n \in [20, 120]$, $d \in [8, 70]$ until you find **genuine strict improvements over live `codetables.de`** (`N1`/`N2`), OR prove a sharp scope-audited map of the exact LP+residual-code frontier!
3. **Target & Ambition:**
   - Systematically sweep ternary linear code parameter ranges $(n, k, d)$ where `codetables.de` currently has an open gap ($k_{\text{lower}} < k_{\text{upper}}$), applying:
     (a) Exact residual-code elimination $A_w = 0$ (both single-step and recursive/bootstrapped from proved bounds!),
     (b) Exact MacWilliams + $B_1 = 0$ (and $B_2 = 0$ via projective reduction when removing duplicate columns can't improve $k$),
     (c) Exact integer/rational Farkas duals + integer rounding cuts (`A_i ∈ 2 Z_{>=0}` for $i \ge 1$, `B_j ∈ 2 Z_{>=0}` for $j \ge 1$, plus exact $3$-divisibility when $d \equiv 0 \pmod 3$ or Ward's divisibility applies!),
     (d) **Exact $2$-weight / $3$-weight / projective cap / Baer / Griesmer defect & puncturing/shortening linear inequalities** (`A_i` upper bounds from Johnson/Singleton/Griesmer on subcodes!),
     (e) Optional check of **quaternary $\mathbb{F}_4$** and **binary $\mathbb{F}_2$** linear codes using the same exact-rational Farkas + residual-exclusion + divisibility engine if ternary sweeps finish early!
4. **Zero-Shared-Code Exact Independent Verifier (Laws 3 & 4):**
   - Write a standalone, dependency-free pure Python (`int` + `fractions.Fraction` ONLY — zero `numpy`/`scipy`!) verifier `verify_door39_ternary_duals.py` (ZERO bare `assert`s; R4 3/3 clean under `-I -B`, `-I -O -B`, `-I -B -W error`) that:
     - Recomputes every Krawtchouk polynomial $K_j(i; n, q)$ in exact `int` from first principles (`math.comb`),
     - Independently verifies EVERY residual-code exclusion $A_w = 0$ from the exact Griesmer bound (or a previously certified bound in topological DAG order — ZERO circular dependencies!),
     - Independently verifies every exact integer/rational Farkas dual inequality (including exact strict gap $> 0$),
     - Includes adversarial mutation tests (perturbing a single dual coordinate or dropping a required residual exclusion MUST fail verification!),
     - Seals all certificates and prior-art receipts with `SHA256SUMS`.
5. **SOP-27 Recursive Why-Peel:**
   - Why-peel the exact mechanism that closes each open gap (which exact weights $w$ excluded by residual Griesmer/bootstrapped bounds unlock the Delsarte LP dual, why standard floating-point LP misses or skips them, and where the next barrier sits!).

## Hard Operational Constraints
- **DO NOT touch GPU (`CUDA_VISIBLE_DEVICES=""`) and DO NOT run `lake build` (NO Lean!).**
- Keep RAM `< 2 GiB`, CPU cores polite (`<= 4` threads).
- Strict Law 4 honesty: NEVER claim a new record unless pinned against LIVE `codetables.de` AND double-checked for zero circularity in residual-code hypotheses!

## Required Deliverable
Write the complete report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door39_ternary_lp_duals/DOOR39_TERNARY_LP_DUALS_REPORT.md`
containing:
1. Summary table of ALL verified improvements over live `codetables.de` (`(n, d)`, old live `k_upper`, new proved `k_upper`, exact rational dual gap, residual-code exclusions used, dependency DAG depth, `N0/N1/N2` tag).
2. Complete exact mathematical proof structure (Krawtchouk identities, residual-code non-circular DAG, Farkas dual theorem, parity/divisibility cuts).
3. Live `codetables.de` prior-art receipts (URLs, UTC timestamps, SHA-256 hashes).
4. Independent R4 3/3 verification output + adversarial mutation test results + `SHA256SUMS`.
5. SOP-27 Recursive Why-Peel & PR staging plan for `Foundation-0/quotient-lp-bounds` + `codetables.de` submission readiness.
