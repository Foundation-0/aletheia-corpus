# Specialist Brief: `vector1-nonexch-sdp` (Round 4 Vector 1)

You own **Vector 1** in `vibe_swarm_hodge_grothendieck_r4`. Coordinate with `@lead` and `@adversary-oracle` on the board.

## Settled Context (Do Not Re-Prove)
- Averaged degree-2 Hodge-Riemann and $\le 2$-anchor all-degree 4-point SDP blocks for the putative $(7,30,75)$ spherical / equiangular-line configuration (`n=75`, $d=20$, eigenvalues $-7$ mult $55$ and $15$ mult $20$? Check exact parameters of the Seidel matrix $S$ with $S^2 = (n-1)I + \dots$ on $n=75$ equiangular lines in $\mathbb{R}^{20}$ at angle $1/5$, wait: for `(7,30,75)` verify exact parameters directly from the Seidel/Gram equations of the 75-line configuration: $M = 77I + 4S - S^2 \equiv 3J \pmod 4$, $(S^3)_{ii} = 5402 - 4t_i$ where $t_i$ is the integer triple count — derive and verify the exact minimal polynomial of $S$ from scratch!).
- Earlier exact work already proved Case I positivity for all averaged $\le 2$-anchor blocks (primitive eigenvalues `1620/18033911`, `433350/45395707`, `208360944/226978535`; tail margins `7717/18125`, `641/1152`, `194323/308357`), while the known integer obstruction rules out `n=75` via $M = 77I + 4S - S^2 \equiv 3J \pmod 4$ (margin `630`, requiring $\ge 45$ vertices).

## Your Exact Two Mathematical Targets (Pure Exact `int`/`Fraction`, ZERO Floats)

### Target 1A: Non-Exchangeable 3-Anchor / Subset-Conditioned Positivity vs Pure Real-SDP Blindness at `(7,30,75)`
1. Derive from first principles the exact Gram/Seidel algebraic identities for the putative $(7,30,75)$ configuration (the 3 isomorphism / 8 labeled 3-vertex classes, exact triple Gram determinants in $\{2048, 2112, 2160\}/2401$, exact relation $(S^3)_{ii} = 5402 - 4t_i$, and the mod-4 matrix $M = 77I + 4S - S^2$).
2. Build an **exact-$\mathbb{Q}$ non-exchangeable 3-anchor / subset-conditioned positivity block** (breaking orbit averaging by conditioning on the 45-vertex $(-7)$-eigenspace support or parity strata of $t_i$) using exact Bareiss / `LDL^T` over `Fraction`.
3. **Dual-Outcome Kill Gate (Accept Whichever Is True!):**
   - **Outcome I (Positivity Breakthrough):** Exhibit an exact-$\mathbb{Q}$ Bareiss / Farkas infeasibility certificate ruling out `n=75` purely from 3-anchor real PSD constraints (without invoking $t_i \in \mathbb{Z}$ / mod-4 integrality!).
   - **Outcome II (Real-SDP Blindness Theorem):** Exhibit an explicit, exact-$\mathbb{Q}$ **feasible** 3-anchor real PSD moment table satisfying all real positivity / symmetry / trace / eigenspace constraints while violating integrality $t_i \in \mathbb{Z}$ (with exact rational Bareiss positivity witness and exact fractional $t_i$ witness!), proving that pure finite-anchor real SDP is strictly blind to the mod-4 integer obstruction!

### Target 1B: 4th-Clause Obstruction Completeness Test (2-Primary Divided-Power / Koszul Obstruction)
1. Test the 3-clause shadow obstruction framework (Clause 1: depth/Smith invariant; Clause 2: framed corner / off-diagonal torsion; Clause 3: classical polarization / sign) against:
   - the 2-primary divided-power / Koszul sign obstruction ($\varepsilon = +1$, $z = -\beta c^2 / 2 \notin \mathbb{Z}_2$ where $2$-divisibility fails at $\ell = 2$), AND
   - coupled relative-position types $((0,3,3), (0,2,4))$ (unit-dependent depth-2 coupling).
2. **Kill Gate:** Either prove an exact reduction of the $\ell=2$ non-integrality obstruction into Clauses 1–3, OR exhibit an explicit minimal exact-$\mathbb{Q}$ / $\mathbb{Z}_2$-localized witness pair with identical Clauses 1–3 invariants that separates ONLY on the 4th clause (`2`-primary divided-power / Koszul class), refuting 3-clause completeness!

## Deliverables & Rules
- Write clean standalone Python module `vector1_nonexch_sdp.py` (pure stdlib `int`/`Fraction`, zero floats, zero `assert`, zero `/`, `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`) and technical note `VECTOR1_FINDINGS.md`.
- ZERO internal tracking IDs, ZERO host paths, ZERO vendor/model names, ZERO em/en dashes.
- Post concise exact equations, verdict (`PROVED` / `REFUTED` / `PARTIAL`), and file pointers to `@lead` and `@adversary-oracle`.
