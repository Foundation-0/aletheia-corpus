# Findings: Effective Multiplicative Unlikely Intersections & Skolem Bridge

1. **Lean 4.37.1 Kernel Verification:** [ZilberPinkUnlikelyIntersectionBridge.lean](ZilberPinkUnlikelyIntersectionBridge.lean) (4,274 lines, `import Std` only, 154 theorems, 0 `sorry`, 0 custom axioms, 0 `native_decide`, 0 warnings) passes `lean -o` and `leanchecker --fresh` with `RC=0`.

2. **Pillar I (Lattices & $V^{\mathrm{oa}}$ Necessity):** Proved Holder duality, HNF linear independence, $\mathrm{GL}_3(\mathbb{Z})$ saturation witnesses $U_k$ ($\det U_k = -1$), infinite rank-2 intersections on $x y = 1$ and $x y = 1, z = 2x$ in $\mathbb{G}_m^3$, and open-anomalousness of $x + y = 1$ in $\mathbb{G}_m^2(\mathbb{Q})$.

3. **Pillar II (Heights & $\{2,3\}$-Unit Descent):** Proved valuation height isolation, Minkowski–Siegel short relations under $(2nBH+1)^r < (2B+1)^n$, unbounded $\mathbb{Z}^4$ classification of all 7 positive and 21 signed $\{2,3\}$-unit solutions to $x + y = 1$ (box height $\le 3$), and all 6 $\{2,3\}$-unit points on $C_6 \subset \mathbb{G}_m^3$ (unique rank-2 points $x \in \{2, -3\}$).

4. **Pillar III (Skolem Bridge):** Proved `skolem_zero_iff_torus_hyperplane`, equivalence of root-ratio non-degeneracy with diagonal torsion-coset avoidance, infinite zero progressions for $\alpha_1/\alpha_2 = -1$, $p$-adic ceilings, and full $\mathbb{N}$-proof that $u_{k+3} = 6u_{k+2} - 11u_{k+1} + 6u_k$ ($u_0=-1, u_1=0, u_2=0$) vanishes iff $k \in \{1,2\}$.

5. **Pillar IV (`P1 + P2 + P4` Equivalence):** Proved `zp_p124_bidirectional_morphism`, linear ceiling $H \le B_{\mathrm{lin}}/M \iff M > 0$, quadratic defect dichotomy under $4\kappa_2 B_{\mathrm{lin}} \le M^2$ with factor-$1/2$ contraction under $8\kappa_2 B_{\mathrm{lin}} \le M^2$, Northcott box size $2(2H+1)^r$, and `zp_three_way_boundary_sharpness`.

6. **Dual Exact Verifiers:** [verify_zilber_pink_bridge.py](verify_zilber_pink_bridge.py) (2,739 checks, 12/12 negative controls killed) and zero-shared-code [verify_zilber_pink_bridge_independent.py](verify_zilber_pink_bridge_independent.py) (423 checks, 14/14 mutations killed) pass byte-identically across `-I -B`, `-I -O -B`, and `-I -B -W error`.

7. **Scope Boundary:** All results prove exact lattice, valuation, $\{2,3\}$-unit, pigeonhole, and conditional coercivity theorems in Lean 4.37.1; general Zilber–Pink on mixed Shimura varieties and general order-$m$ Skolem decidability are not claimed.
