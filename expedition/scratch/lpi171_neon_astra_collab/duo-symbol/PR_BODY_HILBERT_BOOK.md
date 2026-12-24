## Summary

This PR adds `studies/hilbert-book-signed-inertia/`: a self-contained Lean 4.36.0 formalisation (Mathlib only, 22 modules, 204 audited theorems, zero `sorry`, zero custom axioms, zero `native_decide`) and an independent exact-$\mathbb{Q}$ Python oracle (`verify_hilbert_book.py`, 119 checks, zero bare `assert` statements) studying how indefinite Lorentzian star geometry and inverse Blaschke Pick kernels emerge inside a single complete CAT(0) cone.

Gluing positive-definite Hilbert sheets along a closed convex seam cone $Q \subseteq H$ yields a complete `CatZeroCone` `Book(Q, κ)` whose cross-sheet pairing obeys the exact dual-cone minimax support law
$$P_Q(x, y) \;=\; \min_{\substack{\|t\| = \|y\| \\ \langle t, q\rangle \ge \langle y, q\rangle\;\forall q \in Q}} \langle x, t\rangle.$$
Because direct gluing of indefinite Krein spaces breaks metricity, variational coercivity, and first-order normal inequalities, this positive-definite seam gluing is the mechanism that lets a branching $n$-arm star linearly coupled to an isometric flat orthant $\mathbb{R}_{\ge 0}^r$ generate Lorentzian signature $(n-1, 1, 0)$ and entrywise rank-$r$ inverse Blaschke Pick kernels on the same complete space.

## Key Theorems Verified in Lean 4.36.0

- **General Hilbert-Book CAT(0) Functor (`BookPath`, `BookMetric`, `BookSupport`, `Book`, `BookStar`):** Complete `CatZeroCone (Book Q κ)` for any finite-dimensional real Hilbert space $H$, any closed convex cone $Q \subseteq H$ (polyhedral or non-polyhedral), and any finite sheet index $\kappa$, paired with the product-antipodal obstruction (`FoldStar.product_opposite`, `same_split`) showing pure Cartesian products cannot realise $r \ge 2$ stars.
- **Seven Exact Sharp Geometric Minima (`HilbertBookMaster`, `BookMinimum`, `TiltedSharp`):** Across all complete CAT(0) cones carrying $n$ pairwise-opposite unit arms and an isometric flat orthant $\mathbb{R}_{\ge 0}^r$ with linear arm pairings (signed correlations allowed) and strictly negative Schur form on $\mathbb{R}^r \setminus \{0\}$ (`feasibleDim r n`),
  $$n_{\min}(1) = 11,\quad n_{\min}(2) = 14,\quad n_{\min}(3) = 16,\quad n_{\min}(4) = 19,\quad n_{\min}(5) = 20,\quad n_{\min}(6) = 22,\quad n_{\min}(7) = 24$$
  (`sharp_eleven`, `sharp_fourteen`, `sharp_three`, `sharp_four`, `sharp_five`, `sharp_six`, `sharp_seven`), including the square-root-free Pythagorean $(3,4,5)$ isotropic witness $S(x,y) = -\frac{1}{25} x^\top y$ at $r = 2, n = 14$ (`Fourteen`).
- **Universal Signed Lower Barriers and Sub-$3r$ Upper Ceiling (`SignedBarrier`, `TiltedSharp`):**
  $$2 + 8\sqrt{r} \;<\; n_{\min}(r) \;\le\; \max\!\big(3r,\; \lfloor r + 4\sqrt{r} + 6\rfloor + 1\big) \quad (r \ge 2),$$
  $$2r + \frac{2r}{r - 2\sqrt{r} - 1} \;<\; n_{\min}(r) \quad (r \ge 12),$$
  $$n_{\min}(r) \;\le\; 8\lfloor r/3\rfloor + 3(r\bmod 3) + 5 \;\le\; \frac{8}{3} r + 5 \;<\; 3r \quad (r \ge 19),$$
  tightening the axis-only upper ceiling $8r + 3$ (`general_feasible`) to $3r$ (for $r \ge 10$) and to $\frac{8}{3} r + 5$ (for $r \ge 19$, via a rational $(5,12,13)$ eight-vector three-block with uniform column sum $-37/13$ and five diagonal arms).
- **Simultaneous Four-Way Inertia, Rank, Winding, and Curvature Conservation (`PickDet`, `StarInertia`, `PickPhase`, `PickInertiaWinding`, `FoldDefect`, `HilbertBookMaster`):** For any positive distances $d_1, \dots, d_r > 0$ (arbitrary multiplicities allowed), distinct regular samples $u_1, \dots, u_r > \max_k d_k$, and positive ray weights $\ell_i = \log p_i$,
  $$\operatorname{ind}_-\!\big(G_{\mathrm{bord}}(\log p)\big) - 1 \;=\; \operatorname{ind}_-\!\big(K_{1/B}\big) \;=\; \operatorname{rank}(F) \;=\; -\frac{1}{2\pi}\lim_{T\to\infty}\big(\Phi(ds, T) - \Phi(ds, -T)\big) \;=\; r,$$
  simultaneously on the same complete cone with exact ordered-fold defect conservation (`Fold.conservation`), even/odd unit-star defect saturation ($168$ at $n = 14$, $(8r+2)^2$ at $n = 8r+3$), and vanishing defects on the flat test sheet (`TestLaw`).

## Scope Boundaries & Verification

- `feasibleDim` assumes linear arm pairings on the isometric flat orthant; primality supplies only positive weights $\log p_i > 0$ (Sylvester congruence uses no prime-distribution estimates); phase winding governs finite Blaschke products (`invProd ds`) with no analytic Rouché comparison to $\zeta(s)$.
- Every Lean module builds with `lean -DwarningAsError=true` on `leanprover/lean4:v4.36.0`, passes `leanchecker -v`, and depends only on `[propext, Classical.choice, Quot.sound]` (`python3 -I -B check_all.py`).
- `verify_hilbert_book.py` passes `119/119` exact-$\mathbb{Q}$ checks and negative controls under `-I -B`, `-I -O -B`, and `-I -B -W error` (zero AST `Assert` nodes).
