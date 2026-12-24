You are an autonomous Pure-`Init` Lean 4 (`v4.36.0`) and exact-rational verification researcher shipping a PR to `Moissanite-Labs/siliquant`.

# Task
Create and verify a brand-new standalone study `studies/nvfp4-hadamard-bent-duality` inside `Moissanite-Labs/siliquant`, then open a clean PR to `Moissanite-Labs/siliquant` (`main`).

# Source Material (Read-Only Reference — DO NOT cite internal scratch paths in public files)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/nvfp4_attn_drift_fwht/NVFP4_ATTN_DRIFT_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/nvfp4_attn_drift_fwht/verify_nvfp4_attn_drift.py` (for exact format constants if helpful)

# Mathematical Theorems to Formalize in Pure-`Init` Lean 4 (`v4.36.0`, ZERO Mathlib, ZERO external packages, `[]` axioms, ZERO warnings)
Build a modular Pure-`Init` Lean 4 library `Nvfp4HadamardBentDuality` (with `lakefile.toml`, `lean-toolchain` = `leanprover/lean4:v4.36.0`, `Nvfp4HadamardBentDuality.lean` root importing clean submodules) proving ALL of the following with zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings, and `lake env "$HOME/.local/bin/leanchecker" --fresh Nvfp4HadamardBentDuality` exit code `0`:

1. **Sylvester Hadamard Algebra & Exact Parseval (`Hadamard.lean`):**
   - Recursive definition of Sylvester Hadamard entries `hadamardEntry (k : Nat) (i j : Nat) : Int` (taking values in `{-1, 1}` via parity of `i &&& j`, or recursive block definition — prove BOTH characterizations agree!).
   - Exact orthogonality for ALL `k : Nat` (universal in `k`, not just fixed sizes!):
     `∑_{m < 2^k} H_k(i, m) * H_k(j, m) = if i = j then (2^k : Int) else 0` (for `i, j < 2^k`).
   - Exact symmetry `H_k(i, j) = H_k(j, i)` and involution `H_k^2 = 2^k I`.
   - Exact inner-product preservation (universal in `k`): `(q H_k) · (v H_k) = 2^k (q · v)` for all vectors `q, v : Nat -> Int`.
   - Exact Parseval identity (universal in `k`): `‖x H_k‖_2^2 = 2^k * ‖x‖_2^2`.
   - Block-local vs. full-head transform: `I_{2^a} ⊗ H_{2^b}` also preserves inner products (scaled by `2^b`) and preserves every block norm `∑_{m < 2^b} (x_{r,m})^2` individually.

2. **Exact Refutation of `crest(x) * crest(x U) >= sqrt(d)` via Rothaus Quadratic Bent Vectors (`BentDuality.lean`):**
   - Define the integer bent vector `bent (m : Nat) (i : Nat) : Int` for `d = 4^m = 2^(2m)` via the quadratic form `(-1)^(∑_{r < m} bit(2r, i) * bit(2r+1, i))` (equivalently tensor power of `(1, 1, 1, -1)`).
   - Prove universally for ALL `m : Nat`:
     - Unit-magnitude: `|bent m i| = 1` (i.e., `(bent m i)^2 = 1`) for all `i < 4^m`.
     - Exact flat norm: `‖bent m‖_2^2 = 4^m`.
     - **Universal Self-Dual Eigenvector Theorem:** `(bent m * H_{2m})_j = 2^m * bent m j` for ALL `m : Nat` and ALL `j < 4^m`!
     - **Universal Crest-Product Refutation:** For all `m >= 1` (`d = 4^m >= 4`, instantiated explicitly at `d = 4, 16, 64`), `max_sq(bent m) = 1`, `max_sq(bent m * H_{2m}) = 4^m`, so in exact integer scaling `C^2(x) * C^2(x U) = 1 * 1 = 1 < 4^m = d`!

3. **Exact Support Uncertainty Principle (`Uncertainty.lean`):**
   - Define exact integer support count `suppCount n x`, `L1` sum `l1Norm n x`, `L2^2` norm `l2Sq n x`, and `L_infty` bound `linfMax n x`.
   - Prove discrete Cauchy–Schwarz over support (universal in `n`): `(l1Norm n x)^2 <= suppCount n x * l2Sq n x`.
   - Prove `L_infty` transform bound (universal in `k`): `(linfMax (2^k) (x H_k))^2 <= (l1Norm (2^k) x)^2 <= suppCount (2^k) x * l2Sq (2^k) x`.
   - Prove `L2^2 <= supp * Linf^2` (universal in `n`): `l2Sq n y <= suppCount n y * (linfMax n y)^2`.
   - **Universal Support Uncertainty Theorem:** For EVERY `k : Nat` and EVERY nonzero vector `x` on `2^k` coordinates (`l2Sq (2^k) x > 0`),
     `suppCount (2^k) x * suppCount (2^k) (x H_k) >= 2^k`!
   - Exact tightness witnesses for all `k`: impulse `e_0` (`1 * 2^k = 2^k`) and constant Walsh row `1` (`2^k * 1 = 2^k`), plus explicit contrast with `bent m` (`4^m * 4^m = 16^m` with minimal crest `1`).

4. **Exact Sign-Diagonal Stabilizer Asymmetry (`StabilizerAsymmetry.lean`):**
   - For ANY sign-symmetric (odd) coordinatewise quantizer `Q : Int -> Int` (`∀ z, Q (-z) = -Q z`) and ANY sign vector `s : Nat -> Int` (`∀ i, s i = 1 ∨ s i = -1`):
     - **Post-sign commutation (`U D`):** `Q ((x H_k)_j * s j) = Q ((x H_k)_j) * s j`, and `((x H_k)_j * s j)^2 = ((x H_k)_j)^2` (exact no-op on magnitudes, block peaks, and squared errors!).
     - **Pre-sign non-commutation (`D U`) & Universal Separation Theorem:** For every `m >= 1` (`d = 4^m`), on the constant Walsh row `w_i = 1` with bent sign diagonal `s_i = bent m i`:
       - Post-sign `w H_{2m} D` has `suppCount = 1` and peak `4^m` (maximal crest `2^m = sqrt(d)`),
       - Pre-sign `(w D) H_{2m} = bent m * H_{2m} = 2^m * bent m` has `suppCount = 4^m` and uniform magnitude `2^m` (minimal crest `1`)!

5. **Microscaled Block Crest, Erasure, Contamination & Popoviciu Variance Bounds (`BlockQuantization.lean`):**
   - Universal crest bounds `1 <= C^2 <= B` in exact integer form: for any block of length `B >= 1` with peak `M = linfMax B x`, `M^2 <= l2Sq B x` and `l2Sq B x <= B * M^2`.
   - Universal blockwise quantization error inequality: if `|x_i - xhat_i| <= U` for all `i < B`, then `l2Sq B (x - xhat) <= B * U^2`, hence `M^2 * l2Sq B (x - xhat) <= U^2 * (B * M^2)` (exact rational form of `rel_sq_err <= (U/M)^2 * C^2`).
   - Exact block-local (`I_4 ⊗ H_{16}`) vs. full-head (`H_{64}`) contamination obstruction on the `d = 64` orthogonal spike `q = (A, 1, ..., 1)`:
     - Under `I_4 ⊗ H_{16}`, blocks `1, 2, 3` remain strictly invariant (`(16, 0, ..., 0)` per block, independent of `A`, zero cross-block contamination for all `A : Int`!),
     - Under `H_{64}`, every coordinate in blocks `1, 2, 3` receives `±(A - 1)` — so for all `A >= 2`, blocks `1, 2, 3` strictly increase peak magnitude from `1` to `|A - 1|` (`A = 64 -> 63`), proving exact `[H_{64}, Π_{16}] ≠ 0` cross-block contamination!
   - Exact Popoviciu variance bound over finite exact-rational/integer weighted distributions: for nonnegative weights `p_i >= 0` with `W = ∑ p_i > 0` and values `δ_i ∈ [a, b]` with range `R = b - a`, prove in pure exact integer arithmetic:
     `4 * (W * ∑ p_i δ_i^2 - (∑ p_i δ_i)^2) <= W^2 * R^2` (exact `Var_p(δ) <= R^2 / 4` without divisions or reals!).
   - Exact binary-choice trajectory ratios (`d = 64`): prove `(2/3)^64` and `E[ρ^2] = (10/9)^64`, `ESS = (9/10)^64` via exact integer identities (`2^64 / 3^64`, `( (2/3)^2 + (4/3)^2 ) / 2 = 10/9`).

# Deliverables in `studies/nvfp4-hadamard-bent-duality/`
1. `lean-toolchain` (`leanprover/lean4:v4.36.0`)
2. `lakefile.toml`
3. `Nvfp4HadamardBentDuality.lean` + clean submodules (`Hadamard.lean`, `BentDuality.lean`, `Uncertainty.lean`, `StabilizerAsymmetry.lean`, `BlockQuantization.lean`)
4. `verify_hadamard_bent_duality.py` — independent 0-shared-code exact `int`/`Fraction` Python verifier checking all universal identities across `k = 0..6`, bent vectors `m = 1..3`, random/adversarial `D U` vs `U D` checks, `d = 16` / `d = 64` erasure & contamination sweeps, Popoviciu variance checks, and binary trajectory ESS checks. Must pass `3x -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), emit deterministic canonical SHA-256 certificate, and use ZERO bare `assert`s.
5. `README.md` — concise, technically rigorous, written in Ahraz Arifuddin's voice (load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `source-examples.md` — crisp causal density, zero stock hype/intros, British spelling where natural, honest scope statements: pure algebraic + finite-format model, no production GPU traces).
6. `SHA256SUMS` covering all committed study files (verify `sha256sum -c SHA256SUMS`).

# Hard Hygiene & Verification Gates
- Work ONLY in an ephemeral clone at `$HOME/.cache/aletheia-work/siliquant_nvfp4_hadamard` (cloned via `https://github.com/Moissanite-Labs/siliquant.git`, new branch `study/nvfp4-hadamard-bent-duality`).
- Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. ZERO `Co-Authored-By` trailers, ZERO AI/model/vendor names, ZERO internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `Portal *`, `HWI-*`, `B3`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO secrets, ZERO private repo references.
- Serialize `lake build` and `leanchecker` under `flock /tmp/lean_build.lock` (DO NOT pass `-j 1` to `lake build` on Lean `v4.36.0`).
- Verify EVERY theorem in the root module has `#print axioms` = `[]` (no `propext`, `Quot.sound`, `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`) and `lake env "$HOME/.local/bin/leanchecker" --fresh Nvfp4HadamardBentDuality` exits `0` with `0` warnings.
- Run `$HOME/.local/bin/aletheia audit-check studies/nvfp4-hadamard-bent-duality --lean-audit --allow-project-import Nvfp4HadamardBentDuality --safety-scan` and confirm `PASS`.
- Push branch and open PR on `Moissanite-Labs/siliquant` using `gh pr create --repo Moissanite-Labs/siliquant --title "..." --body-file - <<'EOF' ... EOF`.
- Delete `$HOME/.cache/aletheia-work/siliquant_nvfp4_hadamard` cleanly AFTER verifying PR URL and commit SHA.
- Write a compact `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_nvfp4_hadamard_pr_receipt.txt` with: `PR_URL`, `COMMIT_SHA`, `THEOREM_COUNT`, `AXIOMS`, `LEANCHECKER_RC`, `WARNINGS`, `PY_CHECKS`, `PY_SHA256`, `THREE_X_I`, `SHA256SUMS`, `AUDIT_CHECK`, `WORKTREE_CLEANED`.
