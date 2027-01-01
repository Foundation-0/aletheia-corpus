# Findings: Motives Coercivity, Tensor-Rank Obstructions, and Exact Sharpness Walls

1. **Graded Two-Stage `HierBlock` (`P1 + P2 + P4`):** Upgraded `Block E P` to `HierBlock` on $E_1 \oplus E_2 \oplus P$ with exact identity $Q[H_1 p, H_2 p, p] = S^{(2)}[p] + B_{11}[e_1] + B_{22}^{(1)}[e_2]$, covering negative pivots ($D \preceq D^{(1)} \preceq S^{(2)}$, Stage-13 and Hodge-Riemann) and positive pivots ($S^{(2)} \preceq D^{(1)} \preceq D$, Hessian floor $\gamma_{\mathrm{Sch}} = 3/5$).

2. **`P124System` Witnesses:** Verified 3x3 Stage-13 tilt (`dist = y^2` ridge `4/3`, `eps(t) = 3(t+1/3)^2`, strict `t = 0, 1/4`, boundary `1/3`, fail `1/2`; 2D floors `1/3, 4/9`), 5x5 two-pivot (`B11 = -2, B22^(1) = -5/2`, minors `2, 3, 5/2`), degree-4 Lefschetz converse, price duality `(2, 1, 0)` (4 vs 8), radical gap `n_0 = 1`, rank-4/6 obstructions, and drop-one models.

3. **Tensor-Rank Zero-Clause Wall (`P4`):** Verified slice-pencil gap `3 > 2` on $Z = e_{100} + e_{010} + e_{001}$, Strassen sharp errors `(8, 4, 4, 8)` vs direct `(2, 2, 2, 2)`, exact product floor `mnp` (`8 > 7`) under zero-budget perturbation, rank-7 conjugation blowup `2n(n+1)` (`20,200` at `n = 100`), and exact integer binary64 pivot flip (`+2^-54 -> -2^-54`).

4. **Wall 1 (Proof-Theoretic, `arXiv:2612.47880v1`, `NO_FORCED_LINK`):** Over $\mathsf{RCA}_0$, $\mathrm{wqo}(\mathsf{ST}_{\omega^2})$ implies $\bm{\Gamma_0}$ and $\bm{\vartheta\Omega^\omega}$ are well-ordered, blocking $\mathsf{ATR}_0$ and $(\Pi^1_2\text{-}\mathsf{BI})_0$ from $\mathrm{FRA}$. Verified Ex. 16, Lemma 14 sharpness (`|y|-1` vs `|y|`), 144 $\bm{\Gamma_0}$ and 64 $\bm{\vartheta\Omega^\omega}$ pairs.

5. **Wall 2 (Complexity, `PolySatElim`, `10.5281/zenodo.25848114`):** Confirmed zero-axiom `decide_iff` on 4 kernel tests and 120 CNFs (declaration-scoped). Proved double-exponential `envM` (168 digits on 4 clauses), `varList`-order `Phi_k` hitting `2^k` prime implicates (`4,096` clauses / `49,152` lits at `k = 12`; pure order gives 0), `PHP` peaks (`39`, `284`), and `roundFuel` undercount (`20,000 / 601`).

6. **Wall 3 (Reversibility / `P5`, `NO_FORCED_LINK`):** Separated normal Frobenius similitude `F_+` (`F_+^t G F_+ = 9G`), trace-matching Jordan `F_- = 3(I + E_12)` (traces `k = 1..10`, Jacobson radical, isotropic nilpotent control), reversible halving `x -> x/2` (expanding dual), and viscous shear `2^(-k^2)` (no conservative lift, bounded-inverse refutations to `C = 10^12`, invisible forced shear `(-1, 3, -3, 1)`).

7. **Verification & Scope:** `verify_motives_walls_p124.py` (`SHA-256 f530f8a09e3db502fa6fa8a4915205252ee09bee49b58837cce9742cd6e4a9dc`) passes 4,796 exact checks standalone across 3 modes (`SHA-256 fe38524a9c8ebf2368523bfc2ddc2ea09238786a73d34c136bb8c279885ac9e0`, `0 B` stderr, `PYCACHE=0`). No global Millennium conjecture is claimed proved.
