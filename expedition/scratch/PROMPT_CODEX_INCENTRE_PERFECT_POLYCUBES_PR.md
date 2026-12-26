# Task: Formalize, Verify & Ship `studies/perfect-polycube-cycle-obstruction` in `Foundation-0/incentre-lattices`

You are in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/incentre_perfect_polycubes` on branch `feat/perfect-polycube-cycle-obstruction-lean`.

## Mathematical Context & Independent Zero-Shared-Code Requirement
Read the problem statement and gap list (for mathematical context only — DO NOT copy any code or Lean proofs; build every oracle and theorem cleanly from scratch!):
- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/perfect-polycubes/README.md`
- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/perfect-polycubes/REVIEW.md`
- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/perfect-polycubes/paper/main.tex` (sections on tight polycubes, the axis-dependency digraph `i -> j`, the 2-color alternating 4-step contraction, the 3-color/k-color cycle star obstruction, and the acyclic source-elimination volume factorization).

Notice `REVIEW.md:26` explicitly notes the existing Lean development did NOT construct the colored tree, encode the discrete convex hull / supporting inequalities, or prove the directed-cycle volume obstruction! That exact gap is what we are formally closing here in **Pure-`Init` `[]`-axiom Lean `v4.36.0`** (zero Mathlib, zero `Classical.choice`, zero `propext`, zero `Quot.sound`), backed by an independent exact-$\mathbb{Z}/\mathbb{Q}$ verifier.

Also check an existing study in `studies/` (e.g. `studies/maraldi-rhombic-dodecahedron-exact` or `studies/brocot-unimodular-lattices`) for repo layout conventions.

## Deliverables under `studies/perfect-polycube-cycle-obstruction/`
1. **Pure-`Init` Lean `v4.36.0` Package (`lean/lean-toolchain` = `leanprover/lean4:v4.36.0`, `lean/lakefile.toml`, NO Mathlib!):**
   - Build a clean, zero-axiom formal theory in pure `Init` (`Nat`/`Int`/`Bool`/structures/lists — zero Mathlib, zero floats):
     1. **Tight Polycubes & Axis-Dependency Digraph (`i -> j`):** Define finite lattice cell sets / axis-colored adjacency trees, tightness (`sum_i width_i = n - 1`), coordinate monotonicity along paths, and the exact height-dependency relation `dep i j` (edges parallel to axis `i` occur at two distinct heights along axis `j`).
     2. **Acyclic Source-Elimination & Maximal Volume Formula:** Prove that every acyclic dependency digraph on `d` axes admits a source (and topological elimination order), and prove the exact rational/scaled-integer volume factorization / balance maximizer inequality (widths differing by at most 1 maximize the product $\prod w_i$, exact Turán/AM-GM discrete balance theorem for integer partitions of $n-1$ into $d$ parts, plus exact 2D and 3D unit-cube Minkowski-sum hull volume formula `6 * Vol(conv(P))` for acyclic tight trees!).
     3. **Exact Directed-Cycle Volume Obstructions (2-Color & 3-Color + Star Facets):**
        - Prove the **2-color alternating 4-step contraction obstruction** (explicit halfspace/supporting-inequality cutting off a non-empty simplex of strictly positive volume from the product simplex, giving an exact strict deficit below the factorial bound!).
        - Prove the **3-color directed-cycle star obstruction** (exact supporting facet hyperplane and exact strict volume deficit in scaled integer `6 * Vol`, including formal verification of Kurz's page-55 7-cell 3D obstruction `[[0,1,0],[0,1,1],[1,0,1],[1,1,1],[1,1,2],[1,2,2],[2,0,1]]` and Kurz's page-56 8-cell counterexample `[[0,0,0],[0,0,1],[0,1,1],[0,2,1],[0,2,2],[1,2,2],[2,2,2],[2,2,3]]` — verifying the former has a directed cycle and strict volume deficit while the latter is acyclic and achieves maximum hull volume!).
        - Include exact matched-null / sharpness theorems showing that removing any single edge of the cycle restores acyclicity and achieves the exact factorial bound.
   - Target `>= 95` non-vacuous, nontrivial `[]`-axiom theorems (zero `sorry`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `Classical.choice`, zero `propext`, zero `Quot.sound` — every theorem `#print axioms` MUST report `does not depend on any axioms`!).
   - Include a dedicated `Audit.lean` that `#print axioms` every exported theorem and verifies zero non-empty axiom lists.
   - Build under `flock /tmp/lean_build.lock` (NO `-j 1` flag on Lean `v4.36.0`!):
     ```bash
     flock /tmp/lean_build.lock bash -lc 'cd studies/perfect-polycube-cycle-obstruction/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh PerfectPolycubeCycleObstruction && lake env "$HOME/.local/bin/leanchecker" --fresh PerfectPolycubeCycleObstruction.Audit'
     ```
     Confirm `0` warnings and `RC=0` from `leanchecker --fresh`!
2. **Independent Zero-Shared-Code Exact-$\mathbb{Z}/\mathbb{Q}$ Python Verifier & Certificate (`verify_perfect_polycube_obstruction.py`, `PERFECT_POLYCUBE_OBSTRUCTION_CERT.json`):**
   - Standalone stdlib-only exact integer/`Fraction` script (zero floats, zero bare `assert`s, zero code copied from `mgpai22/math`, zero internal IDs or host paths):
     - Independent exact 2D area (`2*Area` via integer cross products) and exact 3D convex-hull volume (`6*Vol` via exact integer 3D hull / tetrahedron signed determinants over all $8n$ cube vertices).
     - Independent BFS face-connectivity + tightness + axis-dependency digraph + cycle detector.
     - Exhaustive independent verification on all small tight 2D polyominoes (`n <= 9`) and 3D tight polycubes (`n <= 8`), plus Kurz p. 55 obstruction, Kurz p. 56 counterexample, explicit 2-color 4-step alternating families, explicit 3-color star families, and matched-null perturbations confirming `acyclic <=> achieves exact maximal factorial-product volume` with `0` discrepancies!
   - Verify 3x `-I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) producing identical SHA-256 of `PERFECT_POLYCUBE_OBSTRUCTION_CERT.json`.
3. **Documentation & Manifest (`README.md`, `SHA256SUMS`):**
   - Crisp, restrained technical prose in `README.md` (author: **Ahraz Arifuddin**; properly cite Kurz `arXiv:2612.18485v1` §§II.5/II.11 and the `mgpai22/math` `perfect-polycubes` draft; direct technical opening, zero hype/stock intros, zero internal tracking IDs like `LPI-*`/`HWI-*`/`SOP-*`, zero AI/model/CLI names, zero host paths).
   - Generate `SHA256SUMS` covering all study files (excluding `lean/.lake` and `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` passes.
   - Do NOT commit `.lake/` or `__pycache__/`.
4. **Hygiene & Quality Gates:**
   - Run `$HOME/.local/bin/aletheia audit-check studies/perfect-polycube-cycle-obstruction` -> MUST report `PASS`.
   - Check `git status` and `git diff --stat` to confirm clean study-only additions.
5. **Commit, Push & Open PR:**
   - Commit cleanly on `feat/perfect-polycube-cycle-obstruction-lean` (NO `Co-Authored-By`, NO AI/model/CLI names, NO internal IDs).
   - Push to `origin`: `git push -q -u origin feat/perfect-polycube-cycle-obstruction-lean`
   - Open PR on `Foundation-0/incentre-lattices` using `--body-file - <<'EOF'` (concrete technical PR summary in Ahraz's restrained voice, citing Kurz `arXiv:2612.18485v1` and `mgpai22/math` `perfect-polycubes`, reporting exact theorem count, `leanchecker --fresh RC=0`, exact `PY_CHECKS`, `SHA256SUMS`, `audit-check PASS`, zero internal IDs/AI mentions).
6. **Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/incentre_perfect_polycubes_pr_receipt.txt` with exact key=value lines:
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
