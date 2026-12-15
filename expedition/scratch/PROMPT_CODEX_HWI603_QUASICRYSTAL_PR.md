You are formalizing and shipping a self-contained Pure-Init Lean 4 (v4.36.0, zero external dependencies, zero non-empty axioms) + exact-Z/Q Python stdlib verification study on `Foundation-0/continuum` covering quasicrystal Fricke-Vogt trace-map invariance, Sturmian-Fibonacci / Farey unimodular balance, and projective Mobius / Weber-Stevens scale invariance vs linear-difference non-invariance.

## Working Directory & Source Inputs
- Worktree (already cloned & on branch `feat/quasicrystal-scale-invariants`): `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/continuum_hwi603_quasicrystal`
- Target study directory: `studies/quasicrystal-scale-invariants/`
- Primary Stage-1 reference files (READ ONLY — DO NOT copy internal IDs like `HWI-603` or host paths into the repo!):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi603_quasicrystal_invariants/verify_hwi603_invariants.py`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi603_quasicrystal_invariants/HWI603_QUASICRYSTAL_INVARIANTS_CERT.json`

## Core Deliverables inside `studies/quasicrystal-scale-invariants/`
1. **Pure-Init Lean 4 (`v4.36.0`) Package (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml`, zero external deps, zero `sorry`, zero warnings, `[]` axioms on EVERY theorem):**
   - `QuasicrystalInvariants.lean` (root import file)
   - `QuasicrystalInvariants/FrickeVogt.lean`:
     - Exact cleared-denominator integer / rational Fricke-Vogt invariant $I(x, y, z) = x^2 + y^2 + z^2 - xyz - 4$ and Kohmoto trace map $T(x, y, z) = (y, z, yz - x)$ (and its inverse $T^{-1}(x, y, z) = (xy - z, x, y)$).
     - Universal theorems:
       - `fricke_vogt_invariant`: `∀ x y z : Int, frickeVogt (traceMap (x, y, z)) = frickeVogt (x, y, z)`
       - `fricke_vogt_iter_invariant`: `∀ n x y z, frickeVogt (traceMapIter n (x, y, z)) = frickeVogt (x, y, z)`
       - `traceMap_left_inv` / `traceMap_right_inv`: exact invertibility $T^{-1} \circ T = \mathrm{id} = T \circ T^{-1}$ and `frickeVogt` invariance under $T^{-1}$.
       - `kohmoto_escape_step` & `kohmoto_escape_monotone`: universal escape-cone theorem proving that once $y \ge 2 \land z > 2 \land yz - x > z$ (or $x \ge 2 \land y \ge 2 \land z > y$), iterating $T$ stays inside the escape cone and grows strictly monotonically (`z_{n+1} > z_n`), yielding a formal Cantor-spectrum gap certificate!
       - `cayley_cubic_zero_iff` / `nonzero_potential_separates_surface`: exact level-set separation between $I = 0$ (periodic zero-potential crystal) and $I = V^2 > 0$ (aperiodic Fibonacci quasicrystal coupling $V \ne 0$).
       - Exact rational/integer trace-map witness trajectories matching the Stage-1 verifier (`0` Fricke-Vogt drift + perturbation kills breaking $I$).
   - `QuasicrystalInvariants/SturmianFarey.lean`:
     - Exact Fibonacci recurrence `fib` and universal **Cassini identity**: `∀ n, (fib (n + 2) : Int) * fib n - (fib (n + 1) : Int) ^ 2 = (-1) ^ (n + 1)` (unimodular $2\times 2$ transfer determinant $\pm 1$!).
     - Universal **d'Ocagne / Catalan Fibonacci identities** and consecutive Fibonacci coprimality (`Int.gcd (fib n) (fib (n+1)) = 1` or unimodular Bezout certificate).
     - Universal **Farey Adjacency & Mediant Theorem**: for integers $a, b, c, d$ with $b > 0, d > 0$ and unimodular adjacency $b c - a d = 1$:
       - Strict ordering: `a * (b + d) < (a + c) * b` and `(a + c) * d < c * (b + d)` (mediant strictly between endpoints),
       - Preserved unimodular adjacency on BOTH sides: `(b) * (a + c) - a * (b + d) = 1` AND `(b + d) * c - (a + c) * d = 1`!
     - Exact Fibonacci-word substitution generator (`a -> ab`, `b -> a`) and verified Sturmian balance certificate (`|count_1(u) - count_1(v)| <= 1` for all equal-length factors across tested prefix levels) + non-Sturmian imbalanced counterexample!
   - `QuasicrystalInvariants/MobiusScaleInvariance.lean`:
     - Exact cleared-denominator 4-point cross-ratio `crNum (x1 x2 x3 x4) = (x1 - x3) * (x2 - x4)` and `crDen (x1 x2 x3 x4) = (x1 - x4) * (x2 - x3)` (and exact equality relation `crEq a b c d := a * d = b * c`).
     - Universal theorems:
       - `cross_ratio_translation_invariant`: shifting all 4 points by `+ b` leaves `crNum` and `crDen` identically unchanged!
       - `cross_ratio_scale_invariant`: scaling all 4 points by `c ≠ 0` multiplies both `crNum` and `crDen` by `c^2`, preserving the exact cross-ratio (`crEq`) universally!
       - `cross_ratio_inversion_invariant`: cleared-denominator inversion identity proving $x_i \mapsto 1/x_i$ preserves cross-ratio identically!
       - `cross_ratio_mobius_invariant`: FULL universal $GL_2$ Mobius invariance for $M(x) = (ax + b)/(cx + d)$ with $ad - bc \ne 0$ (cleared-denominator polynomial identity: numerator and denominator both scale by $(ad-bc)^2 \prod (cx_i+d)$ factors, so the cross-ratio is identically preserved)!
       - `stevens_power_ratio_scale_invariant`: for every natural exponent $p$, scaling $(c x)^p / (c y)^p$ preserves the ratio $(x / y)^p$ (`(c * x)^p * y^p = (c * y)^p * x^p`)!
       - **Honest Boundary Witness (`linear_difference_not_scale_invariant`, `linear_difference_not_mobius_invariant`):** prove explicitly that additive differences $x_1 - x_2$ fail scaling ($c \ne 1$) and inversion, establishing the exact algebraic boundary between linear/Fourier differences and scale/projective invariants.
   - `QuasicrystalInvariants/VerifyAxioms.lean`: `#print axioms` on EVERY public theorem (`0` non-empty axioms, `leanchecker --fresh RC=0`).
2. **Independent Pure-Stdlib Exact-$\mathbb{Z}/\mathbb{Q}$ Python Verifier (`verify_quasicrystal_invariants.py` + `QUASICRYSTAL_INVARIANTS_CERT.json`):**
   - Port & clean the Stage-1 verifier (`verify_hwi603_invariants.py` — ZERO internal IDs like `HWI-603`, ZERO host paths, ZERO floats, ZERO bare `assert`s) into `studies/quasicrystal-scale-invariants/verify_quasicrystal_invariants.py`.
   - Verify `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with bit-identical JSON SHA-256 (`sort_keys=True`, `0` failures).
3. **`README.md` (clean direct prose, zero hype, zero internal tracking IDs, zero host paths, zero AI/vendor/model mentions) & `SHA256SUMS`:**
   - Document the mathematical objects, universal Lean theorems, verifier checks, honest scope boundary (algebraic/combinatorial invariance theorems only — no unverified psychophysical claims), and exact reproduction commands.
   - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS`.

## Mandatory Verification & Shipping Steps
1. Lock EVERY Lean build & kernel check with `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock bash -lc 'cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/continuum_hwi603_quasicrystal/studies/quasicrystal-scale-invariants && lake build'`
   - `flock /tmp/lean_build.lock bash -lc 'cd [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/continuum_hwi603_quasicrystal/studies/quasicrystal-scale-invariants && lake env "$HOME/.local/bin/leanchecker" --fresh QuasicrystalInvariants && lake env "$HOME/.local/bin/leanchecker" --fresh QuasicrystalInvariants.VerifyAxioms'`
   - Confirm ZERO warnings, ZERO `sorry`, ZERO non-empty axioms.
2. Ensure `.lake/` and `__pycache__/` are untracked (`.gitignore` in study dir).
3. Run Aletheia hygiene audit:
   - `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check [REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/continuum_hwi603_quasicrystal/studies/quasicrystal-scale-invariants --lean-audit --allow-project-import QuasicrystalInvariants --safety-scan`
4. Verify ZERO leaks in `git diff`: NO `/home/`, NO `HWI-`, NO `LPI-`, NO `EXP-`, NO `Track S`, NO `SOP-`, NO `CS-`, NO `Co-Authored-By`, NO AI/model/CLI names.
5. Commit cleanly (NO AI trailers), push `feat/quasicrystal-scale-invariants`, and open PR against `Foundation-0/continuum` using `gh pr create --body-file - <<'EOF'`.
6. Write concise key-value receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi603_quasicrystal_pr_receipt.txt`:
   - `PR_URL=...`
   - `COMMIT_SHA=...`
   - `THEOREM_COUNT=...`
   - `AXIOMS_NONEMPTY=0`
   - `LEANCHECKER_FRESH=RC0`
   - `PY_TOTAL_CHECKS=...`
   - `PY_FAILURES=0`
   - `CERT_SHA256=...`
   - `SHA256SUMS=PASS`
   - `AUDIT_CHECK=PASS`
