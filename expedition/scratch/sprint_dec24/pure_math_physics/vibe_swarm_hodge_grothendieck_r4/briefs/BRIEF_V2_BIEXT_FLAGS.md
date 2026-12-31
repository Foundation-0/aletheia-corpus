# Specialist Brief: `vector2-biext-flags` (Round 4 Vector 2)

You own **Vector 2** in `vibe_swarm_hodge_grothendieck_r4`. Coordinate with `@lead` and `@adversary-oracle` on the board.

## Settled Context & Prior-Art Discipline
- Over $R = \mathbb{Z}_3[i]$ (unramified quadratic extension of $\mathbb{Z}_3$ with Frobenius/conjugation $\sigma$), semilinear cocycles $[c] \in R / (\sigma - 1)R \simeq \mathbb{Z}_3$ can be trace-invisible on unframed quotients.
- Minimal mixed-sign quaternionic period counterexample exists in real dimension 8 with signatures `((8,0), (4,4))` (dimension 4 is forced single-sign).
- Symmetric two-flag ambiguity ideal: for slope set $S \subset \mathbb{Z}_{\ge 2}$, the polynomial kernel generator is
  $$G_S(x,y) = (1-x)(1-y)(1-xy)(y-x)^2 \prod_{s \in S} (1 - x^s y)(1 - x y^s)$$
  with sharp symmetric ambiguity widths $4 + \sum_{s \in S} (s+1)$ (e.g. `(2,3,4,7)` -> ranks `(3,4,8,12)` for empty/small $S$).
- **MANDATORY PRIOR ART ATTRIBUTION (`N0`):** The unrestricted rectangular-grid line-sum kernel ideal $\prod_d (1 - x^{a_d} y^{b_d})$ and sharp width $\sum |a_d|, \sum |b_d|$ over $\mathbb{Z}$ are **established prior art** due to **L. Hajdu and R. Tijdeman**, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), Theorem 1 & Remark 1. Always mark the unrestricted kernel `N0`; scope ONLY the symmetric refinement, biextension couplings, and Hodge-Riemann positivity interactions as `N1_prov` / `N2_prov`!

## Your Exact Three Mathematical Targets (Pure Exact `int`/`Fraction`, ZERO Floats)

### Target 2A: Framed Biextension Self-Fusion $F_{PP}(z)$ over $\mathbb{Z}_3[i]$ vs Semilinear Cocycle Blindness
1. Implement an exact algebraic model of the framed biextension self-fusion pairing $F_{PP}(z)$ over $R = \mathbb{Z}_3[i]$ (and its quotients modulo $3^k$).
2. Test whether the **framed** biextension isomorphism class canonically recovers $[c] \in R/(\sigma - 1)R \simeq \mathbb{Z}_3$, AND check explicitly what happens under **unframed** lattice gauge transformations!
3. **Kill Gate:** If an unframed lattice gauge trivializes $c \in \mathbb{Z}_3^\times$, explicitly **REFUTE** unframed biextension rescue and characterize the exact minimal framing datum needed for visibility.

### Target 2B: Necessary & Sufficient Criterion for Rank-2 Biextension Regulator Positivity
1. Combine the one-directional purity bridge ($Q_S$ definite + $\varphi C_F = C_F \varphi$ + $q$-similitude $\implies |\lambda|^2 = q$) with quaternionic block-sign agreement (from the real-dim 8 `(8,0)/(4,4)` obstruction).
2. Construct an exact-$\mathbb{Q}$ rank-2 biextension regulator test family (including an exact rational rank-2 curve model such as `389a1` height/regulator geometry alongside explicit Lorentzian / mixed-sign countermodels).
3. **Kill Gate:** If an explicit rank-2 biextension satisfies `PolPos` + local block-sign agreement yet yields an indefinite regulator ($\det \mathrm{Gram} < 0$), **REFUTE** local-to-global sufficiency and report the exact minimal countermodel! Otherwise prove the exact sufficient + necessary condition over $\mathbb{Q}$.

### Target 2C: Hodge-Riemann `PolPos` Action on the Symmetric Two-Flag Ambiguity Kernel $I_S$
1. Take the minimal symmetric ambiguity polynomials $G_S(x,y)$ at sharp width 4 (rank 8) and width 7 (rank 12), split each into its exact nonnegative positive and negative support tables $A = A^+ - A^-$ (so $A^+, A^- \ge 0$ have identical margins, positions, weights, and slopes, hence identical relative-position projections!).
2. Test whether imposing Hodge-Riemann positivity (`PolPos`: `Hdg_1` log-concavity / `2x2` minor positivity and `Hdg_2` signature / primitive Lefschetz positivity on the symmetric bidegree table $A^+ + B_0$ vs $A^- + B_0$ for an exact positive background table $B_0$) **separates** or **collapses** the ambiguity!
3. **Kill Gate:** If BOTH $B_0 + A^+$ and $B_0 + A^-$ satisfy full `PolPos` (`Hdg_1` + `Hdg_2`) strictly with exact-$\mathbb{Q}$ Bareiss certificates, prove **Hodge-Riemann Blindness to Symmetric Two-Flag Ambiguity** (and compute the exact minimal background scale $B_0$)! If `PolPos` forces separation on any sharp width, prove the exact obstruction!

## Deliverables & Rules
- Write clean standalone Python module `vector2_biext_flags.py` (pure stdlib `int`/`Fraction`, zero floats, zero `assert`, zero `/`, `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`) and technical note `VECTOR2_FINDINGS.md`.
- ZERO internal tracking IDs, ZERO host paths, ZERO vendor/model names, ZERO em/en dashes.
- Post concise exact equations, verdict (`PROVED` / `REFUTED` / `PARTIAL`), and file pointers to `@lead` and `@adversary-oracle`.
