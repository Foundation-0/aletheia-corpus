You are running a deep mathematical recursive "Why?" peel and live computational/theoretical push on **Cluster 1: Odd-Girth Unification**, covering Pilots #1, #4, #5 and Portfolio Bridges #1 and #2 from `./inputs/OPUS56_HIGH_EV_ROADMAP.md`.

### Strict Scope
Stay strictly inside your working directory (`./` and `./inputs/`). Do NOT browse outside it.
Files available in `./inputs/`:
- `OPUS56_HIGH_EV_ROADMAP.md`
- `p1_ball_switching.py`, `p2_orbits.c`, `p2_window.c`, `p3_halves.c`, `p3b_halves_sym.c`
- `ERDOS23_K5_CERT.json`, `verify_erdos23_k5_4col.py`

### Part A: Recursive "Why?" Peeling with Four-Test False-Bedrock Sieve
Apply layer-by-layer recursive "Why?" peeling (from symptoms down to exact algebraic/combinatorial bedrock, testing each candidate wall against **T1** prototype/bug/capacity split, **T2** basis/metric/representation swap, **T3** dual/quotient/inversion flip, and **T4** explicit true-bedrock certificate — never stopping at a hand-waved explanation without T4!) to ALL FIVE objects:
1. **Pilot #1 ($D_2(G) \le 2N^2/k^2$ & single-root wall $C=2$):** Why does the single-root ball inequality $F W_i \le e_i/2$ + $e_i \le s_i s_{i+1}$ saturate cleanly at $C=2$ on the profile $s_{2m-1}=s_{2m}=2mF$? Why does $C_{2k+1}$ sit at $(2k-1)/(2k+1)$ and $e_i = s_i s_{i+1}/2$ on cycle blow-ups? What exact two-root / double-counting invariant forces the bipartite density between spheres $i$ and $i+1$ below $1$?
2. **Bridge #1 (Affine Ball Rows $\frac{1}{2}e_i(v) - F W_i(v) \ge 0$ in Flag Certificates):** Why did the 4-colour $k=5$ problem stall near $1/101..1/102$ while 5 colours hit $1/121$? Does adding affine ball-inequality rows break that wall (T2 representation swap), or is there an exact dual feasible solution certifying why 4 colours still stall?
3. **Pilot #4 (Erdős Problem #23, $k=2$, Middle Density Window $2e/N^2 \in (0.2486, 0.3197)$):** Why is $C_5$ outside the window and why did sampling stall around $1/35.6$? What exact multiplier term enters maximizing-weight stationarity when edge density is constrained, and does the 6-point cut-labelled problem (`1,031` orbits) beat $1/22$ or $1/23.5$?
4. **Pilot #5 (Sparse Halves at Odd Girth $\ge 7$, $N^2/98$):** Why did all 246 symmetric graphs peak at ratio `1` with NO second extremal family (unlike the Petersen graph at $k=2$)? Is there a structural reason the tight face collapses to $C_{2k+1}$ blow-ups for $k \ge 3$, and what exact barrier sits in the $w \ge 1/2$ thinning rows?
5. **Bridge #2 (Sparse Halves $\leftrightarrow$ Bipartite Deletion on Regular Even-Order Graphs):** Where does $D_2(G) \le 2\min_{|S|=N/2} e(S)$ lose slack on non-regular graphs, and can degree-weighted or balanced-cut duality bridge irregular graphs too?

### Part B: Live Push (Code, Exact Arithmetic, Controls, and Verifiers!)
Do NOT stop at prose — run concrete live pushes (budget ~8 minutes total; use C / Python `Fraction` / `scipy` / exact LP or SDP checks as appropriate, keeping every claim backed by exact controls and zero unverified floats!):
1. **Push 1A (Beat $C=2$ via Two-Root / Multi-Root Averaging!):**
   - Formulate and solve the exact two-root (or root-averaged / neighborhood-overlap) inequality system for $k=3, 4, 5, \dots, 20$.
   - Either **prove a strictly sharper uniform constant $C < 2$** (ideally $C \le 1$ or $C = 1$ or $C < 1$!) with an exact proof + exact rational verifier, OR produce an **explicit feasible two-root profile** certifying the exact T4 obstruction!
   - Also check whether the $i=0,1$ base improvement ($W_1 = s_0 + s_1 \ge 2F = 4c^2$ vs $c^2$) gives a sharper exact finite-$k$ denominator (e.g. $2/(k+a)^2$!) for free!
2. **Push 1B (Bridge #1 Live Test — Ball Rows on 4-Colour $k=5$ Wall + Erdős #23 6-Point Window!):**
   - Implement the affine ball-inequality row generator (verifying mandatory control: every ball row evaluates $\ge 0$ on balanced $C_{11}$ blow-ups, and a deliberately reversed row is rejected!).
   - Test directly whether adding ball rows moves the 4-colour $k=5$ bound past `1/102` (and check what value it reaches!).
   - Settle the constrained-stationarity multiplier identity for Erdős #23 ($k=2$) in the middle density window $2e/N^2 \in (0.2486, 0.3197)$ and run a controlled 6-point cut-labelled probe (mandatory control: MUST fail at `1/25.5` without the density constraint!).
3. **Push 1C (Pilot #5 + Bridge #2 Live Test — Odd-Girth-7 Sparse Halves!):**
   - Test non-regular / asymmetric / weighted odd-girth-7 graphs up to $n=14$ for any violation of $N^2/98$.
   - Build a clean 5-point rooted-set LP/SDP with thinning-padded rows ($w \ge 1/2$) for odd girth 7, checking whether it breaks $1/80$ (or reaches $1/98$!) with exact controls.

### Deliverables (write inside `./`)
1. `./WHY_PEEL_ODD_GIRTH_CLUSTER.md`: Full recursive Why-Peel (`T1–T4` table + exact mathematical derivations + live push results + honest scope/kill-gate verdicts; zero em/en dashes, zero host paths).
2. Exact reproducible verifier script(s) (e.g. `./verify_cluster1_exact.py`) checked in 3-mode Python (`-I -B`, `-I -O -B`, `-I -B -W error`, zero `__pycache__`, zero bare asserts in verification paths).
3. `./RECEIPT_CLUSTER1.md` (`<=18 lines`: SHA-256s, exact constants/bounds proved or falsified in Push 1A/1B/1C, T4 bedrock tags, verifier counts & 3-mode R4 hash, and top unlocked next step).
