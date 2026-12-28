# OPUS56_V45: Exact Discrete Geometry, Combinatorial Convexity, Rational Farkas/LP Duality, and Pick's Theorem (Init-only Lean 4.37.1)

Build a self-contained, zero-dependency (`Init`-only, Lean `v4.37.1`, `packages: []`) formal verification package in:
- Deliverable directory: `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_v45_discrete_geometry_convexity/deliverable`
- Report file (REQUIRED): `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_v45_discrete_geometry_convexity/OPUS56_V45_REPORT.md`

Do NOT commit, push, or open a PR. Seal `deliverable/` cleanly with `SHA256SUMS` (zero `.lake/`, zero `__pycache__/`, zero `.pyc`, zero `.log`).

## Mathematical Scope (5 Pillars — Exact $\mathbb{Q}$ / $\mathbb{Z}$ Arithmetic Only, ZERO Floats!)

### Pillar 1: Exact Rational Vector Spaces, Affine Dependence & Convex Hulls
- Build clean, total, exact $\mathbb{Q}$ arithmetic (`Rat` / normalized `Int`/`Nat` fractions with exact field axioms + order axioms, `0` floats) and finite-dimensional $\mathbb{Q}^d$ vectors (`Fin d -> Q` or exact lists with length invariants).
- Formalize exact affine combinations ($\sum \lambda_i = 1$), exact convex combinations ($\lambda_i \ge 0, \sum \lambda_i = 1$), and exact linear/affine dependence.
- Prove the **Affine Dependence Lemma** in arbitrary dimension $d$: any $m > d + 1$ points in $\mathbb{Q}^d$ admit a non-trivial affine dependence ($\exists c \neq 0,\; \sum c_i = 0 \land \sum c_i p_i = 0$) via exact rational Gaussian elimination / row reduction.

### Pillar 2: The Classical Combinatorial Convexity Triad (GENERAL Dimension $d$ over $\mathbb{Q}$)
Prove ALL THREE theorems for arbitrary dimension $d \in \mathbb{N}$ (not merely $d=2$!), together with their exact sharpness obstructions:
1. **Radon's Theorem (general $d$):** Any $d + 2$ points in $\mathbb{Q}^d$ partition into two disjoint non-empty subsets whose rational convex hulls intersect.
   - *Sharpness obstruction:* Prove that the $d + 1$ vertices of the standard simplex $\Delta^d \subset \mathbb{Q}^d$ admit NO Radon partition (every proper disjoint split has strictly disjoint convex hulls).
2. **Carathéodory's Theorem (general $d$):** Every point in the rational convex hull of $m$ points in $\mathbb{Q}^d$ lies in the rational convex hull of at most $d + 1$ of those points.
   - *Sharpness obstruction:* Prove that the barycenter of $\Delta^d$ cannot be written as a convex combination of $\le d$ vertices of $\Delta^d$.
3. **Helly's Theorem (general $d$):** For any finite family of $n \ge d + 1$ convex subsets of $\mathbb{Q}^d$, if every subfamily of size $\le d + 1$ has non-empty intersection, then the entire family has non-empty intersection (by induction on $n$ using Radon's Theorem!).
   - *Sharpness obstruction:* Prove that the $d + 1$ facet-complement / codimension-1 halfspace family on $\Delta^d$ (or $d + 1$ boundary facets of $\Delta^d$) has every $d$-subfamily intersecting yet empty total intersection.

### Pillar 3: Exact Rational Farkas' Lemma, Hyperplane Separation & LP Strong Duality
1. **Farkas' Lemma over $\mathbb{Q}$ (exact alternative):** For every rational matrix $A \in \mathbb{Q}^{m \times n}$ and $b \in \mathbb{Q}^m$:
   - Prove **Mutual Exclusion** (weak alternative): $\neg ((\exists x \ge 0,\; Ax = b) \land (\exists y,\; A^\top y \ge 0 \land b^\top y < 0))$.
   - Prove **Exact Completeness** (strong alternative via exact rational Fourier-Motzkin elimination or exact pivoting): EITHER $\exists x \ge 0,\; Ax = b$ OR $\exists y,\; A^\top y \ge 0 \land b^\top y < 0$.
2. **Gordan's Theorem** and **Finite Polytope Hyperplane Separation:** A point $q \in \mathbb{Q}^d$ fails to lie in $\text{conv}(p_1, \dots, p_m)$ iff there exists an exact rational separating hyperplane $(a, \alpha) \in \mathbb{Q}^d \times \mathbb{Q}$ with $a^\top p_i \le \alpha < a^\top q$ for all $i$.
3. **Exact Rational LP Weak & Strong Duality + Complementary Slackness:** Prove weak duality, complementary slackness optimality, and strong duality for bounded feasible rational linear programs directly from Farkas' Lemma!

### Pillar 4: Exact 2D Lattice Geometry — Pick's Theorem, 2D Convex Hulls, and Reeve's 3D Obstruction
1. **Exact 2D Orientation & Signed Area:** Formalize `orient2d(a, b, c) = (b.x - a.x)*(c.y - a.y) - (b.y - a.y)*(c.x - a.x)` in exact $\mathbb{Z}$, shoelace double-area $2A$, and $SL_2(\mathbb{Z})$ unimodular invariance.
2. **Elementary Lattice Triangles Theorem (general proof!):** Prove that a non-degenerate lattice triangle $T \subset \mathbb{Z}^2$ contains no lattice points other than its three vertices ($I = 0, B = 3$) if and only if $|\det(u, v)| = 1$ (i.e. $2A = 1$).
3. **Pick's Theorem:** Prove that for every valid lattice triangulation of a simple lattice polygon (gluing along shared interior lattice edges, tracking interior $I$ and boundary $B$ lattice points cleanly with explicit formal definition of validity!), exact double-area satisfies:
   $$2A = 2I + B - 2.$$
   (Also verify explicitly on concrete non-convex and convex lattice polygons, e.g. unit square, right triangles, sheared parallelograms, L-shaped/non-convex lattice polygons!)
4. **3D Sharpness Obstruction — Reeve's Tetrahedra ($r \ge 1$):** For every integer $r \ge 1$, formalize $T_r = \text{conv}\{(0,0,0), (1,0,0), (0,1,0), (1,1,r)\} \subset \mathbb{Z}^3$ and PROVE generally for ALL $r \ge 1$ that:
   - $T_r \cap \mathbb{Z}^3$ consists ONLY of its 4 vertices (so $I = 0$ and $B = 4$ are independent of $r$!),
   - yet $6 \cdot \text{Vol}(T_r) = |\det| = r$ (unbounded in $r$!).
   - Conclude formally that NO function $f(I, B)$ can determine the volume of a lattice polytope in $\mathbb{Z}^3$!
5. **Exact 2D Convex Hull Certificate Soundness:** Formalize convex polygon cycle verification (strictly positive `orient2d` around CCW cycle, winding/area check, and exact halfspace containment of every input point) and prove soundness.

### Pillar 5: Sound Certificate Checker + Independent Python Oracle Parity + Negative Controls
1. Build a unified executable Lean certificate checker (`DiscreteGeometryConvexity/Checker.lean`) with distinct explicit fault codes covering:
   - Radon partition certificates (both valid partition + simplex impossibility),
   - Carathéodory reduction certificates,
   - Helly intersection witness certificates,
   - Farkas primal & dual certificates + hyperplane separation certificates,
   - Exact rational LP primal-dual optimality certificates,
   - Elementary lattice triangle & Pick triangulation certificates,
   - Reeve 3D tetrahedron obstruction certificates,
   - Exact 2D convex hull certificates.
2. Prove `check_sound` in Lean for ALL certificate kinds (zero vacuity!).
3. Build `certificates.json` (rich valid + tampered rows covering every fault code) and `mutants.json` (`>= 1,200` deterministically seeded mutants hitting EVERY fault code multiple times).
4. Build `PrintVerdicts.lean` -> `lean_verdicts.txt` and independent stdlib-only zero-float zero-assert Python verifier (`src/verify_package.py`) that:
   - Re-checks all certificates independently (zero shared code) AND confirms 100% Lean == Python parity (including exact fault codes) on ALL stored + mutant rows (`>= 1,400` total rows!),
   - Verifies exact `SHA256SUMS` integrity,
   - Runs cleanly with byte-identical output & empty stderr across ALL 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`),
   - Has 0 bare `assert`s, 0 floats, 0 shadowed nested loop variables.
5. Build `AxiomAudit.lean` -> `axiom_audit.txt` (0 forbidden axioms: zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `extern`, `implemented_by`; only standard `propext`, `Classical.choice`, `Quot.sound` or axiom-free) and `NegativeControls.lean` (`>= 10` false mathematical claims refused AND their actual negations proved in Lean!).
6. Write concise, crisp `README.md` and `FINDINGS.md` following the `apros` skill (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`):
   - Verify BOTH pass `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py README.md FINDINGS.md --dupes --strict` with `0` errors and `0` warnings!
   - Zero em dashes, zero internal track/SOP/audit IDs, zero host paths, zero model/vendor names.

## Required Verification Gates Before Sealing
1. Clean `lake build --wfail` (0 errors, 0 warnings) on Lean `v4.37.1` (`packages: []`).
2. `$HOME/.local/bin/leanchecker --fresh -v DiscreteGeometryConvexity` exits `0`.
3. `lake env lean AxiomAudit.lean` matches `axiom_audit.txt`; `lake env lean PrintVerdicts.lean` matches `lean_verdicts.txt`; `NegativeControls.lean` verified.
4. Independent 3-mode Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`) matches `verifier_receipt.txt` with empty stderr + `>= 10` external tamper tests on a temporary copy outside `deliverable/` all refused.
5. Delete `.lake/` and any `__pycache__/`/`.pyc`/`.log` inside `deliverable/`, generate `SHA256SUMS` covering EVERY file in `deliverable/` except `SHA256SUMS` itself, verify `sha256sum -c SHA256SUMS` exits `0`.
6. Write concise `OPUS56_V45_REPORT.md` (`<= 65` lines) summarizing exact gate results, theorem count, parity count, brief refinements/obstructions proved, SHA-256 of `SHA256SUMS` and `verifier_receipt.txt`, and honest scope limits.
