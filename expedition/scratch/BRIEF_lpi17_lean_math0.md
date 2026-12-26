# Brief: `lpi17-lean-formalizer` — Item 3A: Pure-`Init` `[]`-Axiom Lean `4.36.0` Formalization of `LPI-17` (`GI-1..GI-4` + `FormalGen` `LaxDynMorQ`/`StaticFamilyQ`) on `Foundation-0/math0` (`$0` Spend)

## 1. Mission & Non-Negotiable Quality Gates (`SOP-11b`, `SOP-24`, `K-06`)
Formalize **`LPI-17`** (`GI-1..GI-4` geodesic-interpretability operators) AND the **`LPI-16`** (`FormalGen`) `DynMorC`/`LaxDynMorQ` & `StaticFamilyQ` fiberwise non-vacuity seam as **100% Pure-`Init` `[]`-axiom Lean `4.36.0` theorems** in a clean, standalone PR on **`Foundation-0/math0`**!
- **Source Receipts (read bounded):**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_GEODESIC_INTERP_INTERPOSE_DEC09.md` (`23L`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/probe_geodesic_interp_dec09.py` (exact formulas & rational witnesses)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ARXIV_2611_41809_DEC09.md` (`27L`)
- **Strict Pure-`Init` Verification Rules:**
  - **ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `Mathlib` imports** (Pure `Init` only!).
  - **`#print axioms`** on every exported theorem MUST report **`[]`** (no axioms at all — not even `propext`/`Classical.choice`/`Quot.sound` unless genuinely needed for `StaticFamilyQ` existential countermodel, and even `StaticFamilyQ` on finite `Fin 11` is constructively decidable with **`[]`** axioms!).
  - Run `lake build` with serialized `-j 1` (host has `4.4 GiB` available RAM; keep build `<15s` and `<600 MiB` RSS!).
  - Run **`$HOME/.local/bin/leanchecker --fresh`** -> **`RC=0`**!
  - Run **`$HOME/.local/bin/aletheia audit-check --lean-audit --allow-project-import Math0`** -> **`PASS`**!
- **Repo & Prose Hygiene (`SOP-11b` / `SOP-24`):**
  - Work in isolated temp clone `$HOME/.cache/wt-math0-lpi17` (delete cleanly before `[done]`!).
  - Check `Foundation-0/math0` `origin/main` & open PRs (`gh pr list -R Foundation-0/math0`) FIRST so your new branch (`feat/geodesic-interp-operators`) branches cleanly off `origin/main` with **ZERO merge conflicts** against open PR `#83`!
  - Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for the PR title, description, and module docstring (**ZERO internal IDs** like `LPI-17`/`LPI-16`/`SOP-*`/`Track S*`/`#73xx`, **ZERO** `/home/<user>` paths, **ZERO** private WC/HALO references!).
  - Check `gh auth status` (ensure `orda-aska` is active for `Foundation-0/math0` push/PR).

## 2. Required Theorems in `Math0/GeodesicInterp.lean` (General Identities + Exact Witnesses!)
Prove BOTH **universal denominator-cleared algebraic theorems over `Int`** (holding for ALL vectors/scalars!) AND the **exact verified rational witnesses** from `LPI-17` / `LPI-16`:
1. **`GI-1` Levi-Civita Parallel Transport on $S^2$ (`pt3`) + `FormalGen` `DynMorC`/`LaxDynMorQ` + `StaticFamilyQ`:**
   - **Universal Tangency Theorem:** For any $u, v, w \in \mathbb{Z}^3$ with $\|u\|^2 = \|v\|^2 = r^2$ and $\langle u, w\rangle = 0$, the denominator-cleared Levi-Civita parallel transport $\tilde{w} = (r^2 + \langle u,v\rangle)w - \langle v,w\rangle(u + v)$ satisfies $\langle \tilde{w}, v\rangle = 0$ identically!
   - **Universal Norm-Preservation Theorem:** Under the same hypotheses ($\|u\|^2 = \|v\|^2 = r^2$, $\langle u, w\rangle = 0$), $\|\tilde{w}\|^2 = (r^2 + \langle u,v\rangle)^2 \|w\|^2$ identically!
   - **Exact Cayley-Sphere Witness:** $u=(3,4,0), v=(0,3,4), r=5, w=(-4,3,0)$ (or exact `(-4/13,3/13,12/13)` numerator/denominator witness matching `GEODESIC_INTERP_CERT_DEC09.json`: verify exact tuple from `probe_geodesic_interp_dec09.py`!) proving zero tangent leak, exact unit norm, and flat-chord radial leak `4/13` (energy `153/169`).
   - **`DynMorC` Isometric Invariance vs `LaxDynMorQ` `GL(3)` Defect:** Universal theorem that any orthogonal linear map $Q$ ($\langle Qx, Qy\rangle = \langle x, y\rangle$) commutes with parallel transport (defect $= 0$), PLUS exact `GL(3)` diagonal witness $D = \mathrm{diag}(5, 16, 1)$ yielding exact non-zero defect numerator/denominator `53361/15625`!
   - **`StaticFamilyQ` Fiberwise Non-Vacuity (`Fin 11` constructive witness, `[]` axioms):** Prove `(∀ p : Fin 11, ∃ x, O p x) → (∃ p x, O p x)` AND construct the exact 11-fiber family where `∃ p x, O p x` holds (1 nonempty fiber) while `10/11` fibers are empty (`¬ ∀ p, ∃ x, O p x`)!
2. **`GI-2` Spherical Loop Holonomy, `Caelis` Gram Determinant $\det G$, & 1D Coplanar Wall:**
   - **Coplanar Zero-Holonomy Theorem:** Prove that when $u_1, u_2, u_3$ lie on a great circle (2D plane, $\det G = 0$), 3-step Levi-Civita transport around the triangle preserves the orthogonal normal vector identically (holonomy defect $= 0$)!
   - **Exact Octant & `Caelis` Triangle Holonomy Witnesses:** Verify octant $\det G = 1$, $\|(\Pi_\square - I)w\|^2 = 2$ ($90^\circ$ rotation) AND `Caelis` rational triangle $\det G = 256/625$, $\mathrm{hol}^2 = 64/185 > 0$!
   - **Honest 1D Radial Non-Commutativity Wall Theorem:** Construct two explicit affine/radial 1D maps $(f, g)$ with non-zero commutator $(f\circ g - g\circ f)(x) \ne 0$ while their normalized angular Gram determinant $\det G = 0$!
3. **`GI-3` Constant-Speed Geodesic Covariant Acceleration vs Flat Second-Difference Artifact:**
   - **Universal Planar Geodesic Theorem:** For any unit planar rotation step $(c, s)$ ($c^2 + s^2 = r^2$) advancing $u_0 \to u_1 \to u_2$ along a great circle in $\mathbb{Z}^3$, prove: (a) flat chord radial contamination $\langle u_1 - u_0, u_0\rangle = r(c - r)$ (strictly negative when $c < r$), (b) flat second-difference squared norm $\|u_2 - 2u_1 + u_0\|^2 = 4(r - c)^2$ (strictly positive when $c < r$), AND (c) exact Levi-Civita covariant acceleration between consecutive tangent velocities is identically `0`!
   - **Exact Pythagorean Witness:** `(1,0,0) -> (3/5,4/5,0) -> (-7/25,24/25,0)` proving chord leak `-2/5`, flat $\Delta^2$ squared norm `16/25`, covariant acceleration `0`!
4. **`GI-4` Wishart-Regularized Pullback Metric $g_a = J^\top J + aI$ & Over-Smoothing Wall:**
   - **Universal $2\times 2$ PSD Regularization Theorem:** For any $2\times 2$ symmetric PSD matrix $G = \begin{pmatrix} p & q \\ q & s \end{pmatrix}$ ($p \ge 0, s \ge 0, ps - q^2 \ge 0$) and any $a > 0$, prove $\det(G + aI) = (ps - q^2) + a(p + s) + a^2 \ge a^2 > 0$ strictly (curing singular pullbacks $\det G = 0$!).
   - **Universal Spectral Conditioning & Over-Smoothing Wall Theorem:** For any eigenvalues $\lambda_{\max} > \lambda_{\min} \ge 0$ and $0 < a_1 < a_2$, prove strict condition-number contraction $\frac{\lambda_{\max}+a_2}{\lambda_{\min}+a_2} < \frac{\lambda_{\max}+a_1}{\lambda_{\min}+a_1}$ AND strict spectral-contrast decay $\frac{\lambda_{\max}-\lambda_{\min}}{\lambda_{\max}+\lambda_{\min}+2a_2} < \frac{\lambda_{\max}-\lambda_{\min}}{\lambda_{\max}+\lambda_{\min}+2a_1}$ (cross-multiplied exact integer inequalities!).
   - **Exact Witnesses:** Singular $3\times 3$ pullback $\det 0 \to 6009/400$ ($\kappa = 2003/3$) at $a=3/20$, ill-conditioned $\kappa: 10^6 \to 1001500/1501$, and over-smoothing contrast decay $\frac{999999}{1003001} \to \frac{999999}{201000001}$ at $a = 10^4$!

## 3. Verification, PR & Deliverables
1. Wire `Math0/GeodesicInterp.lean` cleanly into `Math0.lean` (or repo build target following `Foundation-0/math0` convention), run `lake build` (`-j 1`), **`$HOME/.local/bin/leanchecker --fresh`** (`RC=0`), and **`$HOME/.local/bin/aletheia audit-check --lean-audit --allow-project-import Math0`** (`PASS`).
2. Verify `#print axioms` on ALL exported theorems (`0` unexpected axioms — aim for `100% []` Pure-`Init`!).
3. Commit cleanly (`DCO -s`), push branch `feat/geodesic-interp-operators`, open PR on **`Foundation-0/math0`** in natural **`apros`** prose (`0` internal IDs/host paths), check CI run status (`gh pr checks`), verify clean merge-tree against both `origin/main` and PR `#83`!
4. Delete `$HOME/.cache/wt-math0-lpi17` cleanly (`PYCACHE=0`, `chabi=0`).
5. Write compact `<=30L` receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_LPI17_LEAN_MATH0_DEC09.md` with PR URL, commit SHA, exact theorem count, axiom report, `leanchecker --fresh RC=0`, `audit-check PASS`, and CI status.
6. Post `<=8L / <=1,500 B` `[done]` mentioning `@coordinator` with PR URL, theorem count, and receipt SHA-256, then call `swarm_wait` in the same final turn.
