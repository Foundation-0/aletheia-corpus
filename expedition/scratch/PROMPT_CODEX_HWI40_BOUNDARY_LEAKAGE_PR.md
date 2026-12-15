You are a formal-methods and discrete-topology engineer shipping a self-contained Pure-`Init` Lean `v4.36.0` (`[]` axioms) + exact-rational Python study to `Foundation-0/continuum` (working directory is cloned on branch `feat/continuum-boundary-leakage`).

### Strict Hygiene & Build Constraints
- ZERO internal project IDs (`HWI-*`, `LPI-*`, `EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`) anywhere in code, comments, Lean docstrings, README, or commit messages.
- ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/vendor/model names, ZERO `Co-Authored-By` trailers.
- Pure-`Init` Lean `v4.36.0` ONLY (`lean-toolchain` = `leanprover/lean4:v4.36.0`, NO Mathlib!). Every public theorem MUST report empty axioms `[]` under `#print axioms`.
- ALWAYS acquire `flock /tmp/lean_build.lock` around `lake build` and `lake env "$HOME/.local/bin/leanchecker" --fresh ...` (NO `-j 1` flag!).
- Pure Python stdlib ONLY (`fractions.Fraction`, `json`, `hashlib`, `math` — ZERO floats, ZERO bare `assert` statements).
- Reference verified Stage-1 oracle on disk (read-only inspiration; do NOT copy any internal IDs): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi40_continuum_boundary_leakage/verify_hwi40_boundary_leakage.py`.

### Study Directory & Mathematical Architecture
Create `studies/continuum-boundary-leakage/` containing:
1. `lean-toolchain` (`leanprover/lean4:v4.36.0`), `lakefile.toml`, `.gitignore` (`.lake/`), `BoundaryLeakage.lean` root import, and modular Pure-`Init` Lean files under `BoundaryLeakage/`:
   - `BoundaryLeakage/DiscreteIVT.lean`:
     * Formalize arbitrary 1D finite binary labelings `f : Nat -> Bool` on a path `{0, ..., N}` with `f 0 = false` and `f N = true`.
     * Prove **Exact 1D Discrete IVT Odd-Parity Theorem** (`boundary_transitions_odd`): the number of sign-flip edges `{i < N | f i != f (i + 1)}` is **ODD** (`% 2 = 1`) for EVERY `N >= 1` and EVERY labeling `f` with `f 0 != f N`!
     * Prove **Mandatory Boundary Existence** (`exists_boundary_edge`): there ALWAYS exists at least one boundary-crossing edge `i < N` with `f i != f (i + 1)` — discrete partitioning of a connected path CANNOT avoid an unavoidable boundary seam!
     * Prove **Sharpness / Homotopy Parity Conservation**: flipping ANY interior vertex `0 < k < N` changes the transition count by `-2`, `0`, or `+2` (preserving parity mod 2!), whereas flipping an endpoint changes parity by `1`.
     * Prove **Honest Disconnected-Domain Boundary**: on a disconnected two-component domain (where the edge between `m` and `m + 1` is deleted), a labeling with `f 0 = false` and `f N = true` CAN have `0` crossing edges (`disconnected_zero_leakage`) — proving connectedness is strictly necessary!
   - `BoundaryLeakage/SpernerParity.lean`:
     * Formalize the 2D triangulated Kuhn–Sperner simplex grid (vertices `(i, j)` with `i + j <= n`, 3-coloring `c : Nat -> Nat -> Fin 3` obeying Sperner boundary conditions: `c 0 0 = 0`, `c n 0 = 1`, `c 0 n = 2`, bottom edge `j = 0` uses `{0, 1}`, left edge `i = 0` uses `{0, 2}`, hypotenuse `i + j = n` uses `{1, 2}`).
     * Prove the **Handshaking / Door-Counting Parity Lemma**: for every triangle `T`, the number of `{0, 1}`-colored edges of `T` is `1` iff `T` is panchromatic (`{0, 1, 2}`), and `0` or `2` (even!) otherwise!
     * Prove **Exact 2D Sperner Odd-Parity Theorem** (`sperner_panchromatic_odd`): summing `{0, 1}`-doors over all triangles cancels every interior shared edge mod 2 and equals the number of `{0, 1}` boundary edges on the bottom side `j = 0` (which is ODD by `DiscreteIVT.boundary_transitions_odd`!), proving the count of panchromatic (3-class simultaneous boundary!) triangles is **ODD** (`>= 1`) for EVERY `n >= 1` and EVERY valid Sperner coloring `c`!
     * Prove **Boundary-Condition Minimality Mutant**: violating a single Sperner boundary rule allows a coloring with `0` panchromatic triangles (`broken_boundary_zero_panchromatic`).
   - `BoundaryLeakage/MatrixWallAndMargin.lean`:
     * Formalize the **Continuous Matrix-Wall Homotopy Obstruction**: for any two $2 \times 2$ integer matrices $A, B$ with $\det A > 0$ and $\det B < 0$, define the exact linear homotopy $M(t) = (q - t) A + t B$ ($t \in \{0, \dots, q\}$). Prove via exact integer quadratic discriminant / intermediate sign change that NO discrete sign-constant jump avoids crossing a singular wall (`det_homotopy_sign_change`, plus exact Lipschitz/denominator blowup for sharp step classifiers vs continuous rational barycentric soft-margin `L <= 1`!).
     * Formalize **Exact Soft-Margin / Barycentric Lipschitz Bound (`L <= 1`)**: prove for any two normalized rational probability/barycentric vectors $p, q$ on the simplex that `|margin(p) - margin(q)| <= 2 * L1_dist(p, q)` (or exact cleared-denominator Lipschitz bound `<= 1` for the continuous signed margin function), contrasted against unbounded discrete hard-argmax jump (`jump = 2` for arbitrarily small perturbation `epsilon = 1/N`!).
   - `BoundaryLeakage/VerifyAxioms.lean`: `#print axioms` on EVERY public theorem (`0` nonempty axiom sets!).
   Target ~75–100 crisp, universal, zero-warning Pure-`Init` theorems (`lake build` fast, ~30–40s).
2. `verify_boundary_leakage.py` — Pure-stdlib exact-$\mathbb{Z}/\mathbb{Q}$ oracle (`0` floats, `0` bare `assert`s, `0` internal IDs, `0` host paths), generating `BOUNDARY_LEAKAGE_CERT.json` with deterministic `cert_sha256`; verify 3x parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
3. `README.md` — Clean, honest mathematical prose (no hype, no internal IDs, no model names).
4. `SHA256SUMS` — Covering all tracked files (excluding `.lake/` and `SHA256SUMS`); verify `sha256sum -c SHA256SUMS`.

### Build, Verify, Commit, Push & PR
1. Run locked Lean build & kernel check:
   `flock /tmp/lean_build.lock bash -c 'lake build BoundaryLeakage BoundaryLeakage.VerifyAxioms && lake env "$HOME/.local/bin/leanchecker" --fresh BoundaryLeakage && lake env "$HOME/.local/bin/leanchecker" --fresh BoundaryLeakage.VerifyAxioms'`
2. Verify `AXIOMS_NONEMPTY=0`, `PY_3X_PARITY=PASS`, `SHA256SUMS=PASS`, and:
   `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check "$HOME/.cache/aletheia-work/continuum_hwi40_boundary_leakage/studies/continuum-boundary-leakage" --safety-scan`
3. Commit cleanly on `feat/continuum-boundary-leakage` (do NOT track `.lake/`), push with `git push -q -u origin feat/continuum-boundary-leakage`, and open PR on `Foundation-0/continuum` via `gh pr create --repo Foundation-0/continuum --base main --head feat/continuum-boundary-leakage --title "..." --body-file - <<'EOF'`.
4. Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi40_boundary_leakage_pr_receipt.txt`:
   - `PR_URL=<url>`
   - `COMMIT_SHA=<sha>`
   - `THEOREM_COUNT=<int>`
   - `AXIOMS_NONEMPTY=0`
   - `LEANCHECKER_FRESH=RC0`
   - `PY_CHECKS=<int>`
   - `PY_FAILURES=0`
   - `CERT_SHA256=<hex>`
   - `PY_3X_PARITY=PASS`
   - `SHA256SUMS=PASS`
   - `AUDIT_CHECK=PASS`
