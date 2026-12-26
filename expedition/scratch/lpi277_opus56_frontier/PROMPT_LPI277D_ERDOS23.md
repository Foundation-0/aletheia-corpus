# Frontier Math Strike: Triangle-Free Bipartite Edge-Deletion (Erdos #23)

## Environment Rules (Strict)
- Stay strictly inside your current working directory. Do NOT inspect parent directories, do NOT run `ls ..`, and do NOT use WebSearch or WebFetch.
- Every numerical claim must use exact integer (`int`) or exact rational (`fractions.Fraction`) arithmetic, or compiled C++ (`g++ -O3 -std=c++20 -Wall -Wextra -Werror`) with exact integer arithmetic. Zero floating-point tolerances in proofs or certifications.
- Do not use em dashes or en dashes anywhere in reports or code comments.
- Any Lean 4 file you create must compile standalone with `lean` using ZERO imports (`0` Mathlib, `0` Std), ZERO `sorry`, ZERO `axiom`, and ZERO `native_decide` or `ofReduceBool`. Verify with `#print axioms` showing only standard Lean axioms (or none).

## The Open Problem
For a simple graph $G = (V, E)$ on $N = |V|$ vertices, let $D_2(G)$ denote the minimum number of edges whose deletion makes $G$ bipartite:
$$D_2(G) := |E(G)| - \operatorname{maxcut}(G) = \min_{S \subseteq V} \bigl(|E(G[S])| + |E(G[V \setminus S])|\bigr).$$
Erdos's Problem #23 conjectures that every triangle-free graph $G$ on $N$ vertices satisfies
$$D_2(G) \le \frac{N^2}{25}$$
(equivalently, every triangle-free graph on $5n$ vertices can be made bipartite by deleting at most $n^2$ edges), with equality attained by the balanced blowup of $C_5$.

## Mission
Attack Erdos #23 with maximum mathematical rigor, aiming for genuinely new exact theorems, sharp stability / structural / spectral / girth-restricted bounds, and exact finite certifications. Specifically:

1. **Exact Zero-Float Finite Certification & Extremal Landscape:**
   - Build a fast exact C++ (`g++ -O3 -std=c++20 -Wall -Wextra -Werror`) generator/branch-and-bound solver with exact integer arithmetic to certify $D_2(G) \le \lfloor N^2 / 25 \rfloor$ on ALL triangle-free graphs up to as large $N$ as cleanly certifiable, and identify ALL exact-equality graphs and tightest non-$C_5$-blowup runners-up (including small odd-girth $\ge 7$, Clebsch, Grotzsch, Petersen, Andrasfai graphs, and blowups of small vertex-critical triangle-free graphs).
   - Explicitly test the **non-$C_5$-blowup gap** (analogous to non-split gap): if a triangle-free graph $G$ is NOT a blowup of $C_5$ (or is $C_5$-free, i.e., odd girth $\ge 7$), what is the sharp supremum of $D_2(G) / N^2$? For $C_7$-blowups it is $1/49$ (or for $C_5$-free triangle-free graphs, check Petersen/Grotzsch/Andrasfai blowups to find the TRUE supremum!).

2. **Hunt for Genuine New Unconditional or Structural Theorems:**
   - **Elementary & Weighted Blowup / Homomorphism Inequalities:** Recall that for a vertex-weighted blowup of any triangle-free template $H$ with weights $x \in \Delta_k$, $D_2(H(x)) = \min_{S \subseteq V(H)} \bigl(\sum_{ij \in E(S)} x_i x_j + \sum_{ij \in E(S^c)} x_i x_j\bigr)$. Can you prove an EXACT sharp upper bound on $\sup_{x \in \Delta_k} D_2(H(x))$ for every small maximal triangle-free template (e.g., all Andrasfai graphs $\Gamma_k$, Grötzsch, Clebsch, all $C_5$-free templates, or all 3-colorable / 4-colorable triangle-free graphs)?
   - **Sharp Edge-Density / Minimum-Degree / Maximum-Degree / Independence-Number / Spectral Regimes:**
     - Derive from first principles exact algebraic bounds on $D_2(G)$ in terms of $N$, $m = |E(G)|$, $\delta(G)$, $\Delta(G)$, $\alpha(G)$, adjacency eigenvalues $\lambda_1, \lambda_{\min}$, and Laplacian/cut-SDP bounds!
     - Specifically: using a neighborhood-cut / two-step neighborhood partition (since $N(v)$ is an independent set in any triangle-free graph!), notice that deleting all edges outside the bipartite cut $(N(v), V \setminus N(v))$ leaves ONLY edges inside $V \setminus (N(v) \cup \{v\})$! Taking the minimum over $v \in V$ (or over pairs of adjacent vertices, or independent sets $I$ of size $\alpha(G)$, or weighted/randomized/greedy 2-step partitions!) yields sharp quadratic identities!
     - Push these exact algebraic neighborhood/independent-set/degree-sequence identities as far as possible: can you prove a sharp new unconditional theorem (e.g. closing $D_2(G) \le N^2/25$ for a new sharp range of $\alpha(G)/N$, $\Delta(G)/N$, $e(G)/N^2$, $\delta(G)/N$, odd girth $\ge 7$, or tightening the elementary unconditional constant $c$ in $D_2(G) \le c N^2$ purely algebraically without float SDP rounding)?
   - **Exact $C_5$-Free / Odd-Girth $\ge 7$ Sharp Conjecture & Theorem:** Test whether every triangle-free, $C_5$-free graph satisfies a strictly sharper exact constant (e.g., $\le N^2 / 49$ or whatever exact supremum the extremal blowup attains!). Check counterexamples carefully before conjecturing!

3. **Exact Independent Verification & Zero-Import Lean 4 Formalization:**
   - Write `verify_erdos23.py` (strictly stdlib `int`/`Fraction`, zero floats, zero bare `assert`s, byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`) verifying all finite certifications, blowup optima, and algebraic inequalities.
   - Write `Erdos23Bounds.lean` (ZERO imports, ZERO `sorry`, ZERO custom axioms) formally proving your strongest algebraic/combinatorial/weighted-cut/neighborhood-partition theorems and verify `lean Erdos23Bounds.lean` exits 0 with clean `#print axioms`.
   - Write `REPORT_ERDOS23.md` with full self-contained proofs, exact tables, certified extremal graphs, and honest scope / obstructions.

## Deliverables (must exist in current working directory)
- `REPORT_ERDOS23.md`
- `Erdos23Bounds.lean`
- `verify_erdos23.py`
