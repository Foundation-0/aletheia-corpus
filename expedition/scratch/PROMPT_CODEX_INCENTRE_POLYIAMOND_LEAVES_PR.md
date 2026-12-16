# Task: Formalize, Verify & Ship `studies/polyiamond-leaf-defect-exact` in `Foundation-0/incentre-lattices`

You are in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/incentre_polyiamond_leaves` on branch `feat/polyiamond-leaf-defect-exact-lean`.

## Mathematical Context & Independent Zero-Shared-Code Requirement
Read the problem statement and formal gap list (for mathematical context only — DO NOT copy any code or Lean proofs; build every oracle and theorem cleanly from scratch!):
- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/polyiamond-leaves/README.md`
- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/polyiamond-leaves/REVIEW.md`
- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/polyiamond-leaves/paper/main.tex`

Notice `REVIEW.md:16-22` explicitly notes that the existing Lean file assumes the discrete Eisenstein-lattice geometry (`classicalBound`, `budget`, `erase`, `saved`, Lemma 3 singleton support-line unit saving, and the concrete 13-cell equality / 8-cell Kurz obstruction) as external hypotheses, AND uses `Classical.choice`, `propext`, and `Quot.sound`!
We are closing that exact formalization gap in **Pure-`Init` `[]`-axiom Lean `v4.36.0`** (zero Mathlib, zero `Classical.choice`, zero `propext`, zero `Quot.sound`), backed by an independent zero-shared-code exact-$\mathbb{Z}$ Python verifier!

Also check an existing study in `studies/` (e.g. `studies/maraldi-rhombic-dodecahedron-exact` or `studies/brocot-unimodular-lattices`) for repo layout conventions.

## Deliverables under `studies/polyiamond-leaf-defect-exact/`
1. **Pure-`Init` Lean `v4.36.0` Package (`lean/lean-toolchain` = `leanprover/lean4:v4.36.0`, `lean/lakefile.toml`, NO Mathlib!):**
   - Formalize the discrete triangular-lattice (Eisenstein $\mathbb{Z}[\omega]$) polyiamond geometry and both main bounds in pure `Init` (`Nat`/`Int`/`Bool`/structures/lists — zero Mathlib, zero floats):
     1. **Triangular-Lattice Cells, Support Functionals & Exact Unit-Triangle Hull Area:** Define up/down unit triangles in axial integer coordinates `(x, y, orient)`, exact 6-direction support functionals (`min/max` of `x`, `y`, `x + y`), exact truncated-quadratic hex-hull area formula in unit triangles, and the exact tree potential $\Psi(T)$ and defect $D(T) = \Psi(T) - A(\operatorname{conv}(T))$.
     2. **Discrete Geometric Lemmas Discharging `REVIEW.md:16-22`:**
        - Prove the exact support-line shift identities under adding/deleting a down-leaf or up-leaf,
        - Prove the **Lemma 3 singleton support-line unit saving** directly in integer `(x, y, x+y)` coordinates (when the surviving singleton does not move the perpendicular support line of $K + \Delta$, its visible-edge contribution is $0$ rather than $1$, yielding an exact $+1$ saving!),
        - Prove the exact truncated-quadratic difference inequalities (Equation (1) & Proposition L5) purely in `Int`/`Nat` without `Classical.choice` or `Real`,
        - Prove the **Leaf Inequality ($D \ge \nu - 6$)** and **Apex Inequality (`apex_bound` & `apex_sharp` at $D = 0$)** in pure `[]`-axiom `Init`!
     3. **Certified Sharpness & Obstruction Witnesses:**
        - Formally verify the **13-cell 7-leaf equality tree** (4 up-cells of degree 3, hull area 18, $\Psi = 19$, $D = 1 = 7 - 6$, exact equality!),
        - Formally verify **Kurz's 8-cell counterexample** showing why the multiplicity $\le 2$ qualification is strictly necessary when $D > 0$,
        - Include exact matched-null perturbations showing that removing/moving a leaf breaks equality or restores the apex bound.
   - Target `>= 95` non-vacuous, nontrivial `[]`-axiom theorems (zero `sorry`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `Classical.choice`, zero `propext`, zero `Quot.sound` — every theorem `#print axioms` MUST report `does not depend on any axioms`!).
   - Include a dedicated `Audit.lean` that `#print axioms` every exported theorem and verifies zero non-empty axiom lists.
   - Build under `flock /tmp/lean_build.lock` (NO `-j 1` flag on Lean `v4.36.0`!):
     ```bash
     flock /tmp/lean_build.lock bash -lc 'cd studies/polyiamond-leaf-defect-exact/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh PolyiamondLeafDefect && lake env "$HOME/.local/bin/leanchecker" --fresh PolyiamondLeafDefect.Audit'
     ```
     Confirm `0` warnings and `RC=0` from `leanchecker --fresh`!
2. **Independent Zero-Shared-Code Exact-$\mathbb{Z}$ Python Verifier & Certificate (`verify_polyiamond_leaf_defect.py`, `POLYIAMOND_LEAF_DEFECT_CERT.json`):**
   - Standalone stdlib-only exact integer script (zero floats, zero bare `assert`s, zero code copied from `mgpai22/math`, zero internal IDs or host paths):
     - Independent triangular-lattice coordinate engine + exact convex hull area in unit triangles (via exact 2D integer Andrew monotone chain & shoelace `2*Area` normalized to unit triangle area = `1`!).
     - Independent exhaustive enumeration of small polyiamonds with spanning trees (up to `n = 8` or `9` fast in `< 5s`), plus explicit verification of the 13-cell 7-leaf equality witness ($D = \nu - 6 = 1$, area `18`), the 8-cell Kurz counterexample, Lemma 3 unit saving across all admissible deletions, and matched-null violations of the unqualified apex bound!
   - Verify 3x `-I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) producing identical SHA-256 of `POLYIAMOND_LEAF_DEFECT_CERT.json`.
3. **Documentation & Manifest (`README.md`, `SHA256SUMS`):**
   - Crisp, restrained technical prose in `README.md` (author: **Ahraz Arifuddin**; properly cite Kurz `arXiv:2612.18485v1` pp. 73–85 & 109 and `mgpai22/math` `polyiamond-leaves`; zero internal IDs, zero AI/model/CLI names, zero host paths).
   - Generate `SHA256SUMS` covering all study files (excluding `lean/.lake` and `SHA256SUMS`) and confirm `sha256sum -c SHA256SUMS` PASS. Do NOT commit `.lake/` or `__pycache__/`.
4. **Hygiene & Quality Gates:**
   - Run `$HOME/.local/bin/aletheia audit-check studies/polyiamond-leaf-defect-exact` -> MUST report `PASS`.
5. **Commit, Push & Open PR:**
   - Commit cleanly on `feat/polyiamond-leaf-defect-exact-lean` (NO `Co-Authored-By`, NO AI/model names, NO internal IDs).
   - Push to `origin`: `git push -q -u origin feat/polyiamond-leaf-defect-exact-lean`
   - Open PR on `Foundation-0/incentre-lattices` using `--body-file - <<'EOF'`.
6. **Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/incentre_polyiamond_leaves_pr_receipt.txt`:
   ```
   PR_URL=<url>
   COMMIT_SHA=<full 40-char sha>
   THEOREM_COUNT=<N>
   AXIOMS_NONEMPTY=0
   LEANCHECKER_FRESH=RC0
   PY_CHECKS=<N>
   PY_FAILURES=0
   CERT_SHA256=<sha256>
   PY_3X_PARITY=PASS
   SHA256SUMS=PASS
   AUDIT_CHECK=PASS
   ```
