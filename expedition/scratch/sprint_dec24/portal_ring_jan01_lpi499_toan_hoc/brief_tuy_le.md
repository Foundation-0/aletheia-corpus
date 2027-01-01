# Phase-1 Discovery Ring Brief — `tuy-dc-le-cycles` (`LPI-499`: Layer-2 Vietnamese Modern Structural Operators — Hoàng Tụy & Lê Dũng Tráng)

**PHASE-1 DISCOVERY RING ONLY (Strict Two-Phase Wall `LPI-479`):**
NO Lean boilerplate, NO R4 packaging, NO PR drafts, NO `apros` formatting.
**STRICT LAW-5 DISCIPLINE:** Explicitly label your domain as **Layer-2 Modern Vietnamese Mathematical School (20th–21st c.)** — zero anachronistic conflation with 15th–19th c. *Toán pháp*! Your mission is to extract **TWO world-class bare operators** from the Vietnamese mathematical school and test them LIVE against our hardest open `N2` frontiers!

## Operator 1 — Hoàng Tụy (1927–2019): DC (Difference-of-Convex) Programming, Concave Minimization & Tuy Cuts
- **Bare Operator:** Every $C^2$ (and every polynomial/quadratic!) function on a compact domain decomposes as $f(x) = g(x) - h(x)$ with $g, h$ convex; minimizing $g(x) - h(x)$ lifts to **concave minimization over a convex set** solved globally by **Tuy's outer-approximation / intersection cuts** (constructing half-spaces from extreme rays of the shifted cone at a local incumbent to certify global optimality on nonconvex landscapes!).
- **EXPLOSIVE LIVE COLLISION (`LPI-495 U-1` — `GtzWeighted 6 3` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_gtz63_real_barrier_assault/`):**
  - Look at the 1997 GTZ rank-3 single remaining open cell `GtzWeighted 6 3`: minimizing $\max_{|C|=3} \lambda_{\min}(S_C)$ over 6 real rank-1 PSD matrices $\sum_{i=1}^6 w_i u_i u_i^\top = I_3$!
  - Notice that $\lambda_{\min}(S_C)$ is **CONCAVE** in $(w_i u_i u_i^\top)$, so $\max_{|C|=3} \lambda_{\min}(S_C)$ is a **MAXIMUM OF 20 CONCAVE FUNCTIONS**, while the rank-1 real symmetric constraint $M_i = u_i u_i^\top \in \mathrm{Sym}_3(\mathbb{R})$ ($\mathrm{tr}(M_i)=1$, $M_i \succeq 0$, $\mathrm{tr}(M_i^2)=1$) is a **REVERSE-CONVEX (DC) CONSTRAINT** ($\|M_i\|_F^2 \ge 1$)!
  - **TEST THIS RIGHT NOW IN PYTHON:** Express `GtzWeighted 6 3` (reading `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_gtz63_real_barrier_assault/gtz_README.md`!) as a **Hoàng Tụy DC / reverse-convex optimization problem** over the 6-tuple $(M_1,\dots,M_6) \in (\mathrm{Sym}_3(\mathbb{R}))^6$! Because $\dim\mathrm{Sym}_3(\mathbb{R}) = 6$ (vs $\dim\mathrm{Herm}_3(\mathbb{C}) = 9$), does a **Tuy cut / DC convex-envelope relaxation over the real Veronese polytope** cut off the `-0.0137` complex witness while certifying real `GtzWeighted 6 3` (or tightening `[-4/27, 0)`)?! If yes, that is an **instant `N2` live injection into Swarm AM (`grok-gtz63-real-barrier-assault`)**!

## Operator 2 — Lê Dũng Tráng (1947–): Lê Cycles, Lê Numbers & Milnor–Lê Fibration of Non-Isolated Singularities
- **Bare Operator:** Arnold's classical Milnor number $\mu$ only applies to *isolated* hypersurface singularities. **Lê Dũng Tráng's Lê cycles $\Lambda^k(f)$ and Lê numbers $\lambda^k(f, 0)$** (computed via polar varieties $\Gamma^k_f$ and iterated generic hyperplane sections!) handle **NON-ISOLATED singularities** — where the singular locus $\Sigma(f)$ has positive dimension — decomposing the topology of the Milnor fiber into an exact alternating Euler-characteristic sum over strata of $\Sigma$!
- **EXPLOSIVE LIVE COLLISION (`LPI-495` Arnold–Vassiliev + `Pal_n^G` + `mockingbird` + Buckmaster PDE caustics):**
  - Look at EVERY discriminant/singularity surface in our active frontiers:
    (a) The **singular locus of the GTZ(6,3) minimax landscape** (where 3+ triples tie simultaneously at $\lambda_{\min}=1$ — a *non-isolated* stratified singular set!),
    (b) **Vassiliev discriminant $\Sigma \subset \mathcal{P}_d$** (codimension-1 hypersurface whose singular locus $\Sigma_{\text{sing}}$ is codimension 2 — NON-ISOLATED!),
    (c) **Ferromagnetic Ising Lee–Yang zero locus / $\mathrm{Pal}_n^G(x)$ (`Swarm AE`)** and **`mockingbird` `CERT8` step-8 $A_2$ quintic**!
  - Compute explicit toy polar varieties / Lê numbers for the degree-3/4/5 real discriminant strata relevant to `GtzWeighted 6 3` and `Pal_n^G`, and test whether Lê-cycle stratification exposes a sharp real obstruction missed by isolated-singularity (Milnor) methods!

## Output & Collaboration
- Save derivations & exact Python scripts under `t0_raw/tuy_le_operators.md` (and `t0_raw/*.py`).
- Ping-pong vigorously on the board with `@toan-phap-classical`, `@ngo-hitchin-ha-padic`, and `@toan-skeptic-weaver`!
