# World-Record Frontier Strike: Rigorous Exact-Rational Lower Bounds on Grothendieck's Constants $K_G(d)$ ($d \in \{3, 4, 5, 6, 7, 8\}$)

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/grothendieck_kg_frontier`
Target output: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/grothendieck_kg_frontier/ASTRA17_GROTHENDIECK_REPORT.md`

## Scientific Target & Verified World Records (Read `GROTHENDIECK_RECORDS.md` in CWD!)
For $d \ge 2$, the order-$d$ real Grothendieck constant is
$$K_G(d) = \sup_{m, n, M \in \mathbb{R}^{m \times n} \setminus \{0\}} \frac{\sup_{u_i, v_j \in S^{d-1}} \sum_{i=1}^m \sum_{j=1}^n M_{ij} (u_i \cdot v_j)}{\max_{a \in \{\pm 1\}^m, \, b \in \{\pm 1\}^n} \sum_{i=1}^m \sum_{j=1}^n M_{ij} a_i b_j}.$$
Any explicit matrix $M \in \mathbb{Z}^{m \times n}$, explicit vectors $u_1,\dots,u_m, v_1,\dots,v_n \in \mathbb{R}^d$ with certified norm bounds $\|u_i\|^2 \le R_u^2, \|v_j\|^2 \le R_v^2$, and certified exact upper bound $\beta_L(M) = \max_{a \in \{\pm 1\}^m} \|M^\top a\|_1 \le B$ gives the **exact rigorous lower bound**:
$$K_G(d) \ge \frac{\sum_{i,j} M_{ij} (u_i \cdot v_j)}{R_u R_v \cdot B}.$$

**Verified World Records as of 2026-12-30 (from `GROTHENDIECK_RECORDS.md`, primarily Márton–Bene–Diviánszky–Vértesi `arXiv:2611.22893` Nov 2026):**
- **$K_G(3) \ge 1.438746$** (`81 × 321` exact IBB; upper `< 1.44705`, `arXiv:2612.28059`).
- **$K_G(4) \ge 1.486092$** (`72 × 360` exact IBB; heuristic conjecture `> 1.50584` in `arXiv:2609.35399` is NOT rigorous!).
- **$K_G(5) \ge 1.498904$** (`80 × 269` exact IBB — only `0.001096` below `3/2 = 1.5`!).
- **$K_G(6)$:** No exact record listed in `arXiv:2611.22893` beyond `K_G(5) >= 1.498904` (check `E_6` $m = 36$ antipodal roots!).
- **$K_G(7) \ge 1.499667$** (`M_91` exact IBB — only `0.000333` below `3/2 = 1.5`!; `E_7` square gave `1.48719`).
- **$K_G(8) \ge 165/109 \approx 1.513761$** is **ONLY CONJECTURAL / HEURISTIC** (`E_8`-based, NOT rigorously solved!). **Even crossing `3/2 = 1.500000` rigorously for $K_G(5)$, $K_G(6)$, $K_G(7)$, or $K_G(8)$ — or turning $K_G(8) \ge 165/109$ into a rigorous machine-checked theorem — is a historic first!**

## Primary Mission (Pick the Highest-Payoff Shatterable Targets & Certify Rigorously!)
You have **38 minutes (`2280s` wall-clock target inside `2400s` timeout)** on pure CPU (`OMP_NUM_THREADS=4`, **ZERO GPU, ZERO Lean**). Do NOT spend 30 minutes chasing an impossible wall — test fast in C++ (`-O3 -march=native`), follow the hottest signal, and **SEAL AT LEAST TWO WORLD-RECORD, MACHINE-CHECKABLE EXACT CERTIFICATES** (ideally crossing **`K_G(d) > 3/2`** rigorously for the FIRST time in $d \in \{5, 6, 7, 8\}$ AND/OR smashing **`K_G(4) > 1.486092`** or **`K_G(3) > 1.438746`**!).

### High-Payoff Attack Lines (Test Rapidly in Minutes 0–12, Push Winners in Minutes 12–30)
1. **Line A — Root-System & Polytope Rectangular Lifts (`E_6` in $d=6$, `E_7` in $d=7$, `D_8`/`E_8` in $d=8$, `H_4` 600-cell in $d=4$):**
   - **Why rectangular $m \times n$ ($m$ small, $n$ large) is a superweapon:** $\beta_L(M) = \max_{a \in \{\pm 1\}^m} \sum_{j=1}^n |(M^\top a)_j|$ ONLY branches over $m$ binary variables $a \in \{\pm 1\}^m$, while Bob's $n$ vectors can densely sample the entire unit sphere $S^{d-1}$ (or all Weyl orbits of minimal weights, shell-2/shell-3 lattice vectors, face centers, etc.)!
   - **Fastest first test ($d = 6$, $E_6$):** $E_6$ has **ONLY $m = 36$ antipodal root pairs** (`|W(E_6)| = 51,840`)! Using exact integer $E_6$ roots on Alice's side ($m = 36$) and multiple $W(E_6)$ orbits (e.g., $27$ minimal weights, $36$ roots, $216$ / $360$ / $720$ integer vectors on $S^5$) with Frank-Wolfe / LP / mirror-ascent optimized integer weights $M_{ij} \in \mathbb{Z}$, test immediately if **$K_G(6) > 1.500000$** (beating `K_G(7) >= 1.499667` ALREADY in $d = 6$!!)! With $m = 36$ and symmetry + C++ B&B, $\beta_L(M)$ can be solved to **100% exact optimality in seconds**!
   - **Second test ($d = 7$, $E_7$):** $E_7$ has **$m = 63$ antipodal root pairs** (`|W(E_7)| = 2,903,040`) — take $m = 63$ roots (or high-symmetry subsets $m \in \{36..63\}$) × $W(E_7)$ orbits ($28$ antipodal minimal weights, $63$ roots, $378$ / $1008$ shell vectors) to smash **`K_G(7) >= 1.499667`** and push well past **`1.500000`** (toward `1.51+`)!
   - **Third test ($d = 8$, $E_8$ & $D_8$):**
     * $D_8$ has ONLY **$m = 56$ antipodal root pairs** (`|W(D_8)| = 5,160,960`) × $E_8$ / half-spinor weights ($64$ antipodal spinor vectors, $120$ $E_8$ roots, $1080$ norm-4 vectors) — test if $m = 56$ or $m = 64$ ($D_8^+$ spinors!) ALREADY crosses **`1.513761` (`165/109`)** rigorously!!
     * ALSO test full $E_8$ ($m = 120$ antipodal root pairs) via **symmetry-reduced exact rational SDP + triangle-inequality (`MET`) / odd-cycle / degree-4 SOS dual relaxation**! Because $W(E_8)$ has order `696,729,600` and acts transitively on vertices, edges, and triangles of $\text{srg}(120, 56, 28, 24)$, check whether the **symmetric `MET` + SDP relaxation** of $E_8$ ALREADY gives an exact, zero-branching upper bound $\beta_L(M) \le B$ beating `1.500` or `165/109`!
   - **Fourth test ($d = 4$, 600-cell $H_4$ & $F_4$/$D_4$):**
     * $600$-cell has **$m = 60$ antipodal vertices** (`|W(H_4)| = 14,400`) × $300$ antipodal 120-cell vertices + $360$ edge midpoints + $600$ face centers (exact $\mathbb{Q}(\sqrt{5})$ coordinates, OR exact integer rational approximations on $S^3$ via Pythagorean 4-tuples!). Test if we smash **`K_G(4) >= 1.486092`** toward `1.495`–`1.505+`!
   - **Fifth test ($d = 5$ and $d = 3$):**
     * In $d = 5$, test $D_5$ (`20` antipodal roots) + `16` half-spinors (`36` pairs) + `5` axes (`41` pairs) + Sloane/Gosset orbits ($m \in \{40..75\}$) × dense $S^4$ Bob set to smash **`K_G(5) >= 1.498904`** and cross **`1.500000`**!
     * In $d = 3$, test icosahedral / geodesic / Fibonacci / Frank-Wolfe antipodal sets ($m \in \{45..80\}$) × dense $S^2$ Bob set to check if we can beat **`K_G(3) >= 1.438746`**!

2. **Line B — EXACT Optimization of Matrix $M$ (Frank-Wolfe / Cutting-Plane over the Cut Polytope):**
   - For ANY fixed Alice set $U \in \mathbb{R}^{m \times d}$ and Bob set $V \in \mathbb{R}^{n \times d}$, how do you find the **OPTIMAL** integer matrix $M \in \mathbb{Z}^{m \times n}$ maximizing $\frac{\langle M, U V^\top \rangle}{\beta_L(M)}$?
   - **Exact Cutting-Plane / Frank-Wolfe Algorithm (Designolle / Diviánszky / Márton):**
     Maintain a growing pool of high-scoring local strategies $a^{(1)}, \dots, a^{(K)} \in \{\pm 1\}^m$ (and corresponding $b^{(k)} = \operatorname{sign}(M^\top a^{(k)})$), solve the **LP** maximizing $\langle M, U V^\top \rangle$ subject to $(a^{(k)})^\top M b^{(k)} \le 1$ (or directly via **orbit-averaged symmetry-invariant LP** when $U, V$ are $G$-invariant — then the LP has ONLY **5–20 scalar variables**, one per $G$-orbit of pairs $(u_i, v_j)$, and solves in milliseconds!!), round $M$ to exact small integers (or $\{-1, 0, +1\}$ / small $\mathbb{Z}$), find the true maximizer $a^*$ of $\|M^\top a\|_1$, add $a^*$ to the pool, and iterate to convergence!
   - **THINK ABOUT THAT SYMMETRY-REDUCED LP!** On $E_6$ ($36 \times N$), $E_7$ ($63 \times N$), $D_8$ ($56 \times N$), $E_8$ ($120 \times N$), or $H_4$ ($60 \times N$), a $G$-invariant matrix $M_{ij} = f(u_i \cdot v_j)$ has ONLY **3 to 15 scalar parameters** (one integer weight per inner-product level $u_i \cdot v_j$!!), so optimizing $M$ over the FULL symmetry-reduced space is nearly instantaneous AND preserves the **FULL automorphism group $G$** for symmetry-reduced exact $\beta_L(M)$ certification!!

## MANDATORY ZERO-FLOAT MACHINE-CHECKABLE PROOF CERTIFICATE (`Law 3` — NO "TRUST MY C++ BINARY"!)
Every single claimed world record $K_G(d) \ge L$ MUST be backed by a **self-contained, compressed JSON certificate** verified from scratch by a standalone **pure Python stdlib verifier** (`verify_grothendieck.py`, `int`/`fractions.Fraction`/`gzip`/`json`/`hashlib` ONLY — **ZERO floats anywhere in verification**, **ZERO bare `assert`s**, raise explicit `ValueError`!):
1. **Numerator verification (exact `int` / `Fraction` / exact $\mathbb{Q}(\sqrt{5})$ arithmetic):**
   - Check every vector $u_i, v_j$ satisfies exact squared-norm bound $\|u_i\|^2 \le R_u^2$ and $\|v_j\|^2 \le R_v^2$.
   - Compute exact $Q = \sum_{i,j} M_{ij} (u_i \cdot v_j)$ directly from $M, U, V$ (and verify $Q > 0$).
2. **Exact Local-Bound Proof Certificate $\beta_L(M) \le B$:**
   Emit EITHER (or BOTH!):
   - **(A) Exact Certified Branch-and-Bound Proof Tree** (`cert_tree_*.json.gz`, ideally `< 5 MB`, verifying in `< 20s` in pure Python stdlib!):
     * Each node either:
       - `split`: specifies index $i$ (unassigned) and two child subtrees for $a_i = +1$ and $a_i = -1$;
       - `sym_prune`: specifies an explicit signed symmetry $(P_g, Q_g)$ (from a small table of explicit generators/elements ALREADY verified in `verify_grothendieck.py` to satisfy $P_g M Q_g^\top = M$!) proving that EVERY completion of this partial assignment maps under $g$ to a lexicographically strictly smaller partial assignment already covered by the tree (verify this exact lexicographic dominance check explicitly in pure Python — zero hand-waving!!);
       - `leaf_elem`: proves directly in pure integer arithmetic that $\sum_{j=1}^n (|s_j| + r_j) \le B$ where $s_j = \sum_{i \text{ fixed}} M_{ij} a_i$ and $r_j = \sum_{i \text{ free}} |M_{ij}|$;
       - `leaf_dual`: proves $\max_{a \text{ in leaf}} \|M^\top a\|_1 \le B$ via an explicit exact-rational LP / triangle-inequality / SDP dual certificate (exact non-negative multipliers + exact rational $LDL^\top$ PSD check — pure `Fraction` arithmetic!).
     * Note: If you combine a **tiny exact branch-and-bound tree** (using `sym_prune` + `leaf_elem` / `leaf_dual` — e.g., branching on $10$–$25$ coordinates + fast exact LP/dual cuts at leaves, OR pure `leaf_elem` with `sym_prune` when the tree has `< 200,000` leaves!) AND verify the ENTIRE tree in pure Python stdlib in `< 30s`, then the proof is **100% airtight, zero-float, zero-trust-in-C++, and trivially auditable by an independent family!**
   - **(B) Pure Zero-Branching Exact Rational Dual Certificate (`SDP + MET / Cuts`):** If an exact rational PSD matrix + non-negative valid cut inequalities on $\{\pm 1\}^m$ proves $\beta_L(M) \le B$ with ZERO branching, verify every single cut identity & $LDL^\top$ pivot in exact `Fraction` arithmetic!
3. **Also verify an explicit witnessing assignment $(a^*, b^*)$** attaining $a^{*\top} M b^* = B_{\text{tight}} \le B$ (confirming our bound is sharp or near-sharp and that no bug inverted signs!).
4. **Adversarial Mutation Suite & `3× R4` Parity:**
   - Include `>= 40` deterministic mutations in `verify_grothendieck.py` (testing tightened bound $B \to B - 1$, corrupted vector norm, flipped $M_{ij}$ sign, missing tree branch, forged symmetry permutation not preserving $M$, invalid `sym_prune` lexicographic claim, corrupted leaf dual multiplier, negative $LDL^\top$ pivot, wrong dimension $d$!) — require **`100%` kill rate (`0` survived)**.
   - Run `3× R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical stdout SHA-256!

## Strict Resource & Hygiene Constraints
- **CPU ONLY (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=4`, `OPENBLAS_NUM_THREADS=4`)** — NEVER touch the GPU (another worker owns the GPU!).
- **ZERO Lean / `lake` / `leanchecker` calls** in this run.
- Peak RAM `< 6 GiB`; keep `PYTHONDONTWRITEBYTECODE=1`; zero edits outside your working directory.
- Write `PROGRESS.md` as you hit each milestone (Minutes 10, 20, 30) and finish `ASTRA17_GROTHENDIECK_REPORT.md` cleanly with >= 3 minutes to spare before timeout!
