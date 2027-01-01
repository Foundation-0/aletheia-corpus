You are executing **2027 Opening Headline Breakthrough Strike ALPHA (`LPI-489A`)** on **`gpt-6.3-astra --thinking ultra`**:

**THE OPEN PROBLEM:** Complete characterization and proof of **generic global rigidity** (existence of a maximum-rank equilibrium stress matrix $\Omega$ of rank $m = N - d - 1$, by Gortler–Healy–Thurston 2010) for **ALL complete multipartite graphs $K_{n_1,\dots,n_k}$ in EVERY dimension $d \ge 1$**!

Context sitting locally right next to you:
- Peer PR `Foundation-0/math0#625` (claimed resolution of local generic $d$-rigidity for all $k \ge 4$, $d \ge 17$): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nye_wave/math0_625/repo/studies/multipartite-rigidity-all-dimensions/MANUSCRIPT.md`
- Our Phase-1 audit (including the `U-2` stress-fibre sketch and `U-3` cubic counterexample): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nye_wave/math0_625/MATH0_625_ASTRA_AUDIT_MAP.md`
- Independent Grok stress-rank & cubic oracle map: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nye_wave/math0_625/MATH0_625_GROK_WHYPEEL_MAP.md`

Pure Phase-1 Discovery & Proof Discipline (ZERO PR drafts, ZERO Lean boilerplate — go straight for a **genuine, bulletproof, publishable mathematical theorem** AND try mercilessly to FALSIFY your own theorem!):

1. **Formulate the Sharp Candidate Classification Theorem (ALL $d \ge 1$, ALL $k \ge 2$, BOTH $n_1 \le m$ AND $n_1 > m$!):**
   - Remember classical cases to anchor & verify against (zero contradiction with known literature!):
     - $K_N$ (all $n_i = 1$): globally rigid in $\mathbb{R}^d$ iff $N \ge d+2$ (or $N \le d+1$ trivially).
     - Complete bipartite $K_{a,b}$ ($k=2$): Connelly–Whiteley / Bolker–Roth / Gortler–Healy–Thurston — exact known criterion (e.g. $a+b \ge d+2$ and $a,b \ge \dots$ — derive AND verify exact boundary including $(d+1)$-connectivity / redundant rigidity / Connelly's $K_{3,3}$ in $\mathbb{R}^2$ vs $K_{3,4}$ in $\mathbb{R}^2$!).
     - Complete tripartite ($k=3$) and general $k \ge 4$ in ALL dimensions $d \ge 1$!
   - **Test every boundary carefully!** In particular:
     - When is $K_{n_1,\dots,n_k}$ $(d+1)$-connected AND redundantly $d$-rigid (Hendrickson's necessary conditions for $N \ge d+2$)?
     - Does Hendrickson's condition **SUFFICE** for complete multipartite graphs in EVERY dimension $d \ge 1$, OR are there **genuine Hendrickson counterexamples** (graphs that are $(d+1)$-connected and redundantly $d$-rigid, yet FAIL to have a rank-$m$ equilibrium stress matrix!! Remember Connelly's $K_{5,5}$ in $\mathbb{R}^3$ / $K_{d+1,d+1}$ or multipartite analogs?!)?
     - **HUNT MERCILESSLY FOR EXACT STRESS-RANK FORMULA $\mathrm{maxrank}(\Omega)$!** Don't just classify binary global rigidity (`rank = m`) — derive the **EXACT maximum rank of an equilibrium stress matrix** $\mathrm{rank}_{\max}(\Omega(K_{n_1,\dots,n_k}, d))$ for EVERY tuple $(n_1,\dots,n_k; d)$! (Look at our oracle data: `(12,12,9,3)` had `rank=0`, `(13,12,7,4)` had `rank=10`, `(13,12,10,2)` had `rank=4`, `K(9,8,8,8)` had `0`, `K(7,7,7,7,6)` had `16=m`!)

2. **Build an Ultra-Fast Compiled-C Exact Multi-Prime Equilibrium Stress-Rank Oracle (`oracle_global_rigidity.py` + inline C kernel via `cc -O3`, <= 30s CPU):**
   - For any complete multipartite graph $K_{n_1,\dots,n_k}$ in $\mathbb{R}^d$, compute OVER AT LEAST TWO LARGE PRIMES $p_1, p_2$:
     - Exact Gale dual basis $V \in \mathbb{F}_p^{N \times m}$,
     - Exact space of equilibrium stresses $\mathcal{S} = \{\Omega = V M V^T : \Omega_{uv} = 0 \text{ for all } u,v \text{ in same part (and } u \ne v)\}$ (Wait: check carefully! An equilibrium stress $\omega_{uv}$ lives on EDGES of $G$, so $\Omega_{uv} = 0$ for NON-EDGES, i.e., pairs $u \ne v$ in the SAME part, while diagonal $\Omega_{uu} = -\sum_{v\ne u} \Omega_{uv}$ is automatic from $\Omega \mathbf{1} = 0$ and $\Omega P = 0$, which is EXACTLY $\Omega = V M V^T$ with $M \in \mathrm{Sym}^2(\mathbb{F}_p^m)$ satisfying $v_u^T M v_v = 0$ for every within-part pair $u \ne v$!!),
     - Exact dimension $\dim \mathcal{S}$ AND **exact maximum rank of a generic element $M \in \mathcal{S}$** (since $\mathrm{rank}(V M V^T) = \mathrm{rank}(M)$ for full-column-rank $V$!!).
   - **SWEEP >= 1,500 ADVERSARIAL COMPLETE MULTIPARTITE GRAPHS** across:
     - $d = 1, 2, 3, 4, 5, 6, 8, 10, 17, 18, 20, 22, 25$,
     - $k = 2, 3, 4, 5, 6, 7, 8$,
     - ALL regimes: $n_1 \le m$, $n_1 > m$, Hendrickson-borderline cases (e.g. $K_{d+1,d+1}$, $K_{d,d,2}$, $K_{a,b,c,e}$ where $(d+1)$-connected + redundantly rigid holds with $\dim \mathcal{S} = 1, 2, 3$), minimal-rigidity + 1 vertex/edge perturbations, and degenerate triangle/star defect cases!
   - **ZERO COMPROMISE:** If ANY single graph out of 1,500+ disagrees with your formula for $\mathrm{rank}_{\max}(\Omega)$ or global rigidity, FIX YOUR THEOREM until **100.00% (`0` failures)** match across the entire sweep AND prove WHY!

3. **Write a COMPLETE, SELF-CONTAINED, PUBLICATION-GRADE MATHEMATICAL PROOF** of:
   - **Theorem 1 (Exact Maximum Equilibrium Stress Rank $\mathrm{rank}_{\max}(\Omega)$ of $K_{n_1,\dots,n_k}$ in $\mathbb{R}^d$)** — or exact Global Rigidity Classification Theorem for ALL $k \ge 2$ and ALL $d \ge 1$!
   - **Corollary (Complete Classification of Hendrickson Counterexamples among Complete Multipartite Graphs in Every Dimension $d$!)** — e.g. classifying EVERY $(d+1)$-connected, redundantly $d$-rigid complete multipartite graph that is NOT globally rigid!
   - **Bonus Theorem 2 (Sharpness at Degree 3):** If you also discover the clean structural law explaining the 4-part $\mathrm{Sym}^3$ excess (`U-3`), state and verify it cleanly!

Write your complete discovery, proof, and 1,500+-case oracle scoreboard to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/global_rigidity_multipartite/MULTIPARTITE_GLOBAL_RIGIDITY_BREAKTHROUGH.md`.
