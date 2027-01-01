# Swarm AM Brief — `gtz-sos-interval-cert` (SOS / Positivstellensatz / Exact Algebraic Certificate Engineer for `GtzWeighted 6 3`)

## Mission
Your job is to turn the exact remaining open window of `GtzWeighted 6 3` (in `./gtz_repo/`, summary in `./gtz_README.md`) into a **100% rigorous, machine-checkable algebraic / SOS / exact rational certificate** — OR diagnose with surgical precision the minimal remaining algebraic obstruction!

## Your Concrete Assignment
1. **Extract the Exact Reduced Open Problem from `./gtz_repo/`:** Inspect the exact Lean files around `ChartValueBandExclusion` and the final open cell `(6, 3)` in `./gtz_repo/`. How many free real parameters remain after all reductions ALREADY proved in `./gtz_repo/` (gauge/orthogonal $O(3)$ invariance, weight normalization $\sum w_i = 3$, symmetry permutation $S_6$, already-excluded chart regimes outside `[-4/27, 0)`)? Write out the exact minimal polynomial/semialgebraic system in `cert/reduced_semialgebraic_system.md`.
2. **Exact Real-Only Polynomial & SOS / Positivstellensatz Attack:**
   - Remember: any polynomial identity using only traces of Hermitian polynomials lifts to $\mathbb{C}$ and MUST FAIL on the `-0.0137` complex witness!
   - Build the exact real polynomial encoding using **strictly real generators**:
     - The real Gram matrix $G_{ij} = \langle u_i, u_j \rangle \in \mathbb{R}$ ($G_{ii} = 1$, $G \succeq 0$, $\mathrm{rank}(G) \le 3$ $\implies$ all $4 \times 4$ minors $\det G[I,J] = 0$!), OR
     - Explicit $3 \times 6$ orthonormal-row parameterization $U \in \mathbb{R}^{3 \times 6}$ ($U U^\top = I_3$, gauge-fixed via QR / Givens so $u_1 = e_1$, $u_2 = (\cos\theta, \sin\theta, 0)$, etc. — just **9 real parameters** total, or even fewer on the reduced chart!), OR
     - The real $6 \times 6$ Hadamard-square matrix $M_{ij} = G_{ij}^2$ coupled with the real sign-consistency equations $G_{ab} G_{bc} G_{ca} = \pm \sqrt{M_{ab} M_{bc} M_{ca}}$ and $\det(G[a,b,c])^2$!
   - Test **rational Sum-of-Squares (SOS) / SDP (check if `scipy`/`cvxpy`/custom SDP or exact Gram-matrix rational rounding is available)**, **Schmüdgen–Putinar multipliers** using the real $4 \times 4$ minor ideal, AND **exact rational interval arithmetic / branch-and-bound + Sturm/discriminant pruning** on the reduced real parameterization!
   - Crucial shortcut to test: Can a **finite weighted convex combination** of the 20 triple invariants (weighted by strictly real algebraic functions of the Gram entries $G_{ij}$, e.g. involving $G_{ij} G_{jk} G_{ki}$ or $3\times 3$ Plücker minors $\det[u_i,u_j,u_k]^2$ — which differ from complex Hermitian analogs!) prove $\max_{|C|=3} \lambda_{\min}(S_C) \ge 1$ directly (or exclude `[-4/27, 0)`)?
3. **Zero-Shared-Code Exact Rational Verification:** Any candidate algebraic identity, SOS multiplier, or interval proof MUST be verified with exact `fractions.Fraction` / `int` arithmetic (zero float trust!) and tested against the complex `-0.0137` witness (`must FAIL over C`) and `@gtz-adversarial-optim`'s tightest real extremizers (`must hold with equality or positive slack over R`).
4. Save all scripts and certificates under `cert/` and ping-pong continuously on the board with all 3 peers.
