Task: Ship a self-contained Pure-Init Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-Z/Q Python verifier PR to `Moissanite-Labs/siliquant` under `studies/constrained-grpo-euclidean-projection/`.

### Ground-Truth Source Files (Read First!)
Read our verified clean-room exact-Q verifier & findings at:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal690_baseten_nibbling_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal690_baseten_nibbling/PORTAL690_EXCAVATION.md` (Section "Stage B -> SiliGoedel-V3.3b / SGQ4" & "Proposed correction")
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal690_baseten_nibbling/verify_portal690_nibbling_ops.py`
(Clean-room exact convex-optimization & KKT Euclidean projection formalization; ZERO third-party code copied!)

### Workspace & Git Hygiene (STRICT)
1. Clone `https://github.com/Moissanite-Labs/siliquant.git` into `$HOME/.cache/aletheia-work/siliquant_constrained_grpo_lean` (NEVER `/tmp` tmpfs, NEVER SSH).
2. Configure git identity: `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
3. Create branch `studies/constrained-grpo-euclidean-projection` from `main`.
4. Inspect an existing Pure-Init study directory in `studies/` (e.g. `studies/moe-router-flip-asymmetry` or recent `studies/*` on `main`) so `lakefile.lean`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), `README.md`, `SHA256SUMS`, and conventions match cleanly.
5. ZERO internal IDs (`LPI-*`, `EXP-*`, `Portal 69*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/` host paths, ZERO AI/model/CLI names or `Co-Authored-By` trailers anywhere.

### Required Formalization Scope (Pure-Init `v4.36.0`, `0` Mathlib, `[]` Axioms!)
Organize under `studies/constrained-grpo-euclidean-projection/ConstrainedGrpoProjection/`:
1. **Exact Cleared-Denominator Rational / Integer Vector & Inner-Product Algebra (`VecAlgebra.lean`):**
   - Finite vectors `Fin n -> Int` (or `List Int`), sum `vecSum`, squared norm `normSq`, inner product `dot`, exact expansion of `normSq (a - y) = normSq (a - z) + normSq (z - y) + 2 * dot (a - z) (z - y)`.
2. **Exact KKT Optimality & Uniqueness of Euclidean Projection onto the Sign-Constrained Zero-Sum Cone (`KktProjection.lean`):**
   - Define the feasible cone for wrong-answer mask `W : Fin n -> Bool`:
     `Feasible W y := vecSum y = 0 /\ (forall i, W i = true -> y i <= 0)`.
   - Define a **KKT Certificate** `(z, t, mu)` (in cleared-denominator exact integers `d > 0`, where `d * z_i` represents the rational coordinate):
     - `Feasible W z`
     - `forall i, d * a_i - z_i = t + mu_i` (stationarity `a - z = t * 1 + mu`)
     - `forall i, mu_i >= 0` (dual nonnegativity)
     - `forall i, W i = false -> mu_i = 0` (dual support restricted to `W`)
     - `forall i, W i = true -> z_i < 0 -> mu_i = 0` (complementary slackness: `mu_i * z_i = 0`).
   - **Master Universal Theorems (ALL `n`, ALL `a`, ALL `W`, `[]` axioms!):**
     - `dot_kkt_nonneg`: For EVERY feasible `y`, `dot (d * a - z) (z - y) >= 0`!
     - `kkt_global_minimizer`: For EVERY feasible `y`, `normSq (d * a - z) <= normSq (d * a - y)`!
     - `kkt_unique_minimizer`: If `normSq (d * a - y) <= normSq (d * a - z)` and `Feasible W y`, then `y = z`!
     - `all_wrong_collapses_zero`: If `forall i, W i = true`, then the UNIQUE feasible point (and projection) is `z = 0`!
3. **Water-Filling Active-Set Monotonicity & Exact Termination (`WaterFilling.lean`):**
   - Prove the exact **mean-drop lemma**: removing any subset of coordinates whose values strictly exceed the current mean strictly lowers (or keeps `<=`) the mean of the remaining coordinates!
   - Consequence: once a constrained coordinate `i in W` binds (`a_i - t > 0 -> z_i = 0`), after recomputing `t'` on the remaining active coordinates, `t' <= t`, so `a_i - t' >= a_i - t > 0` — **removed coordinates NEVER unbind**, guaranteeing exact termination in `<= |W|` rounds and producing a valid KKT certificate!
4. **Obstruction & Failure-Mode Certificates (`Obstructions.lean`):**
   - Prove exact concrete integer/rational witnesses (`[]` axioms!) for ALL FOUR algebraic obstructions:
     1. **Raw Affine-Cost Brevity Flip:** Equal zero-quality (`q_1 = q_2 = 0`) attempts costing `C_1 = 10, C_2 = 60` at `\lambda = 1/100` yield raw centered advantage `A = (+1/4, -1/4)` (strictly positive advantage on the shorter wrong answer!).
     2. **Simple Clipping Breaks Zero-Mean Centering:** Applying `min(0, A_i)` on `W` leaves non-zero sum (`sum z != 0`), breaking baseline variance cancellation.
     3. **Clip-Then-Recenter Reintroduces Positive Wrong Advantage:** Explicit minimal witness showing clipping wrong coordinates to `0` and subtracting the new mean flips a previously negative/zero wrong coordinate strictly positive (`> 0`)!
     4. **Net-Reward Sign Mislabels Costly Correct Answers:** Explicit witness where a correct answer (`q = 1`) with high cost (`\lambda C > 1`) has negative net reward `u < 0`, proving the mask `W` must come from independent correctness rather than `u <= 0`!
     5. **Binary Science Hinge Zero-Wrong Safety:** When wrong trajectories always receive `0` and correct trajectories receive `>= 0`, no wrong trajectory can exceed the nonnegative group mean.
5. **`Audit.lean`:** `#print axioms` verifying `[]` for every exported theorem.

### Required Python Exact Verifier & Verification Gates
1. Include a standalone exact-$\mathbb{Z}/\mathbb{Q}$ verifier `studies/constrained-grpo-euclidean-projection/verify_constrained_grpo_projection.py` (0 bare `assert`s, `int`/`fractions.Fraction`, deterministic JSON cert) reproducing the `9^4` grid (`85,349` checks: `516` raw wrong-positive coords, `378` centering losses under simple clip, `0` violations for exact KKT water-filling projection + binary hinge!).
2. Run 3x parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — bit-exact SHA-256 parity, `0` failures.
3. Build and verify Lean under `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/siliquant_constrained_grpo_lean/studies/constrained-grpo-euclidean-projection" && lake build'`
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/siliquant_constrained_grpo_lean/studies/constrained-grpo-euclidean-projection" && lake env "$HOME/.local/bin/leanchecker" --fresh ConstrainedGrpoProjection'`
   - Confirm `0` warnings, `0` `sorry`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`.
4. Generate & verify `SHA256SUMS` (`sha256sum -c SHA256SUMS`) and run `$HOME/.local/bin/aletheia audit-check` (`PASS`).
5. Push branch `studies/constrained-grpo-euclidean-projection` (`git push -q -u origin ...`) and open PR via `gh pr create --body-file - <<'EOF'` in crisp technical prose (British/natural register, zero hype, zero internal IDs, zero AI mentions).
6. Immediately remove `$HOME/.cache/aletheia-work/siliquant_constrained_grpo_lean` post-PR.
7. Write compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_constrained_grpo_pr_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=...`, `AXIOMS_NONEMPTY=0`, `LEAN_WARNINGS=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
