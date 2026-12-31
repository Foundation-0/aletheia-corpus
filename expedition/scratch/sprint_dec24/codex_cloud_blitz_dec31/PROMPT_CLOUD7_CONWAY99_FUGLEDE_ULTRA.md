# Frontier Pure-Mathematics Challenge (Exact Arithmetic ONLY): Conway's 99-Graph Problem (`srg(99, 14, 1, 2)`) New Modular/Chain-Ring/Rook-Grid Obstructions + Fuglede $M=144$ Cyclotomic Obstruction

You are running on Codex Cloud with Python available. Use 100% exact stdlib integer/rational arithmetic (`int`, `fractions.Fraction`) — ZERO floating-point proofs!

## Part 1 (Primary Frontier Target): Conway's 99-Graph Problem `srg(99, 14, 1, 2)`
A Conway 99-graph is a strongly regular graph $\Gamma = \mathrm{srg}(99, 14, 1, 2)$:
- $v = 99$ vertices, degree $k = 14$, every adjacent pair has $\lambda = 1$ common neighbor (so every edge lies in a UNIQUE triangle, and the 14-vertex neighborhood $\Gamma(u)$ is $7 K_2$!), every non-adjacent pair has $\mu = 2$ common neighbors.
- Adjacency matrix $A$ satisfies $A^2 + A - 12 I = 2 J$, spectrum $14^1, 3^{54}, (-4)^{44}$.
- **Known Baseline (DO NOT merely repeat!):**
  - Prime-order automorphisms: only order 3 (with 0, 3, or 9 fixed points — Makhnev–Minakova / Behbahani–Lam) can exist; no involutions, no $p \ge 5$ automorphisms.
  - Over $\mathbb{F}_7$: note $14 \equiv 0$, $3 \equiv 3$, $-4 \equiv 3 \pmod 7$! So $(A - 3I)(A - 14I) \equiv (A - 3I)A \equiv 2J \pmod 7$, and `level-7` rank exclusions over $\mathbb{F}_7$ have been studied (e.g., ranks 28/30/32 exclusions via theta series / self-orthogonal codes / `<= 120` $3\times 3$ rook-grid $K_3 \square K_3$ subgraphs!).
- **YOUR FRONTIER MISSION ON `srg(99, 14, 1, 2)`:**
  Attack `srg(99, 14, 1, 2)` using **exact finite-ring / chain-ring ($\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/9\mathbb{Z}$, $\mathbb{Z}/49\mathbb{Z}$), local-triangle-incidence, and triple-intersection / Krein / root-lattice / rook-grid algebra**:
  1. **Exact Chain-Ring Lift Obstruction over $\mathbb{Z}/49\mathbb{Z}$ & $\mathbb{Z}/4\mathbb{Z}$:**
     Notice that for $p = 7$, the two non-trivial eigenvalues $3$ and $-4$ COLLIDE modulo $7$ ($3 \equiv -4 \pmod 7$) while separating at the **$\mathbb{Z}/49\mathbb{Z}$ Witt-carry level** ($3 - (-4) = 7$)! Similarly, over $p = 2$, $14 \equiv -4 \equiv 0 \pmod 2$ while $3 \equiv 1 \pmod 2$ (and mod 4, $14 \equiv 2$, $-4 \equiv 0$, $3 \equiv 3$)!
     - Derive the EXACT Smith normal form / elementary-divisor bounds of $A$, $A - 3I$, and $A + 4I$ over $\mathbb{Z}_2$, $\mathbb{Z}_3$, and $\mathbb{Z}_7$!
     - Derive EXACT constraints on the binary code $C_2 = \operatorname{row}_{\mathbb{F}_2}(A)$, the $\mathbb{Z}/4\mathbb{Z}$-lift / Witt-carry quadratic form, and the **$\mathbb{F}_7$ self-orthogonal code $C_7 = \operatorname{row}_{\mathbb{F}_7}(A - 3I)$** (exact dimension bounds, minimum weight, weight-enumerator divisibility, MacWilliams / Gleason / theta-series constraints!). Can you prove a **NEW exact rank exclusion** or **tighter upper bound on the number of $3 \times 3$ rook grids (`< 120`!)** or **new forbidden local 2nd-neighborhood / triangle-graph configuration**?!
  2. **Exact Local $7 K_2$ + $84$-Vertex Second-Neighborhood Algebra & Triple-Intersection Equations:**
     For any vertex $u$, $\Gamma(u) \cong 7 K_2$ (7 disjoint edges $e_1, \dots, e_7$) and the 84 vertices in $\Gamma_2(u)$ each have exactly 2 neighbors in $\Gamma(u)$ (forming a multi-graph on 14 vertices of 84 edges, 12 edges incident to each vertex, zero edges inside any $e_i$!).
     - Derive the EXACT integer triple-intersection & triangle-packing equations on the 84 vertices of $\Gamma_2(u)$, the exact relation between the number of $K_3 \square K_3$ rook grids containing $u$ and the triangle graph on $\Gamma_2(u)$, and prove the sharpest possible exact integer upper/lower bounds on local invariants (especially pushing below `<= 120` global rook grids OR proving a new exact modular congruence on the global rook-grid count $R_{99}$!)!

## Part 2 (Secondary Target — Exact Cyclotomic Check): Fuglede Spectral–Tiling Obstruction at $M = 144$
- For $G = \mathbb{Z}/144\mathbb{Z}$ (where $144 = 2^4 \cdot 3^2$, the minimal Coven–Meyerowitz threshold where $\Phi_d$ cyclotomic mask interactions become subtle):
  - Prove an exact algebraic/cyclotomic obstruction theorem in $\mathbb{Q}(\zeta_{144})$ (exact `int` polynomial arithmetic modulo $\Phi_d(x)$ for $d \mid 144$, ZERO floats!) characterizing which subsets $A \subset \mathbb{Z}/144\mathbb{Z}$ satisfy Coven–Meyerowitz (T1)/(T2) vs. fail spectrality/tiling, and identify exact minimal mask witnesses separating (T1) from (T2) or spectral from tiling!

## Strict Output Requirements
- Execute all exact integer linear algebra, Smith normal form, code-weight, local-graph, and cyclotomic polynomial verifications in Python inside your cloud container (100% exact `int`/`Fraction` arithmetic, ZERO floats).
- Be brutally honest on novelty (`N0` known literature vs `N1`/`N2` newly tightened bounds, new congruences, or new obstructions!).
- Return in your final response:
  1. **Executive Verdict Table** of all proved theorems, exact congruences/bounds, and minimal witnesses.
  2. **Complete, rigorous self-contained proofs**.
  3. **A complete, self-contained, zero-dependency Python 3 verification script** (`verify_cloud7_conway99_fuglede.py`) in a single fenced python code block runnable locally in `< 60s` with 100% exact arithmetic!
