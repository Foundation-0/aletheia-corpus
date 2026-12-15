Build, formally prove in Pure-`Init` Lean 4 (`v4.36.0`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, `#print axioms` strictly `[]`), verify with exact-`ℤ`/`ℚ` `3× -I`, and ship as a clean pull request on `Foundation-0/verge` (branch `feat/int64-gram-psd-cert`) a self-contained study in `studies/int64_gram_psd_cert/` certifying **Exact `int64` Shifted-Cholesky Gram-Residual Gershgorin PSD Verification**.

### 1. Workspace & Zero-Conflict Layout
- Clone `Foundation-0/verge` cleanly on disk into `$HOME/.cache/aletheia-work/verge_int64_gram_psd` (do NOT clone into `/tmp/`, which is RAM-backed `tmpfs`!) from `main`, and create branch `feat/int64-gram-psd-cert`.
- Keep ALL changes strictly inside `studies/int64_gram_psd_cert/` (do NOT touch `lean/`, `verge/`, or `tests/`, so there is ZERO merge conflict with other open PRs on `Foundation-0/verge`).
- Copy and inspect the Stage-1 verified exact-integer Python harness and certificate from:
  - `$HOME/Projects/expedition/scratch/int64_gram_psd_cert/verify_int64_gram_psd.py`
  - `$HOME/Projects/expedition/scratch/int64_gram_psd_cert/INT64_GRAM_PSD_CERT.json`
  Verify `verify_int64_gram_psd.py` uses ZERO bare `assert`s, ZERO floats in exact checks, and runs cleanly `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) producing bit-identical `INT64_GRAM_PSD_CERT.json` (`104/104` checks, `failures=0`, unshifted `0/11` vs shifted `11/11`, `n=64` `2/2`, `8/8` adversarial kills, `10/10` Bareiss agreement). Fix any hygiene issues (no `/home/<user>` paths, no internal IDs, no bare asserts) if found; if unchanged, keep exact match.

### 2. Pure-`Init` Lean 4 (`v4.36.0`, `[]` Axioms) Formalization Architecture
Create a self-contained Lean 4 package inside `studies/int64_gram_psd_cert/` with:
- `lean-toolchain`: `leanprover/lean4:v4.36.0`
- `lakefile.toml` with library `Int64GramPsd` and verification module `VerifyAxioms`
- Clean modular `Int64GramPsd/` files (Pure `Init` ONLY — NO `Mathlib`, NO `Std` imports that pull classical axioms, NO `propext`, NO `Classical.choice`, NO `Quot.sound` — EVERY public theorem MUST have `#print axioms` = `[]` — NO axioms at all!):
  1. `Int64GramPsd/Quadratic.lean`:
     - Exact finite-dimensional integer vectors & matrices (`Fin n → Int`, `Fin n → Fin n → Int`) or list/indexed finite sums `sumFin : (n : Nat) → (Fin n → Int) → Int` with pure constructive induction lemmas (linearity, nonnegativity, strict positivity when a term is `> 0`, swapping double sums, transpose symmetry).
     - Exact dot product `dot`, Gram entry `(G Gᵀ)_{ij}`, quadratic form `quadForm M v = ∑ i, ∑ j, v i * M i j * v j`.
     - **Gram Nonnegativity Theorem:** For any `n × k` integer matrix `G` and vector `v`, `quadForm (gramMatrix G) v = ∑ c, (∑ i, v i * G i c)^2 ≥ 0` (universal for ALL dimensions `n, k : Nat`!).
     - **Additivity Theorem:** `quadForm (matAdd A B) v = quadForm A v + quadForm B v` for all `n`.
  2. `Int64GramPsd/Gershgorin.lean`:
     - Exact integer absolute value `intAbs : Int → Int` with `intAbs x ≥ 0`, `intAbs (-x) = intAbs x`, `2 * x * y ≤ intAbs x * (y^2 + ...)` and the exact **Cauchy–AM–GM Pairwise Square Identity**:
       `intAbs a * (u^2 + v^2) + 2 * a * u * v ≥ 0` (via `(u + v)^2 ≥ 0` when `a ≥ 0` and `(u - v)^2 ≥ 0` when `a < 0`!).
     - Exact off-diagonal absolute row sum `offDiagAbsSum E i = ∑_{j ≠ i} intAbs (E i j)`.
     - **Universal Integer Gershgorin PSD Theorem (all dimensions `n : Nat`!):** For any symmetric integer matrix `E` (`E i j = E j i`), if `∀ i, E i i ≥ offDiagAbsSum E i`, then `∀ v, quadForm E v ≥ 0`!
     - **Universal Integer Gershgorin Strict PD Theorem (all dimensions `n : Nat`!):** If `E` is symmetric and `∀ i, E i i > offDiagAbsSum E i`, then for every vector `v` with `∃ i, v i ≠ 0`, `quadForm E v > 0`!
     - **Main Gram-Residual Lift Theorems (PSD & Strict PD, universal for all `n, k : Nat`):**
       If `M = gramMatrix G + E` (`∀ i j, M i j = gramMatrix G i j + E i j`), `E` is symmetric, and `E` is (weakly / strictly) diagonally dominant, then `M` is (PSD / strictly PD) over `ℤ` (and hence over `ℚ` by clearing positive integer denominators `d > 0`: `quadForm M (d · w) = d^2 · quadForm M w`!).
  3. `Int64GramPsd/ShiftedCholesky.lean`:
     - **Unshifted Necessity Obstruction Theorem:** Prove that if a symmetric residual `E` has a zero diagonal entry `E i i = 0` and ANY nonzero off-diagonal entry `E i j ≠ 0` (`j ≠ i`), then `E i i - offDiagAbsSum E i < 0` — strictly violating Gershgorin! (Explains formally why unshifted float Cholesky with `E_{ii} ≈ 0` passes `0/11`!)
     - **Shift-Margin Theorem:** Shifting `M_δ = M - δ I` (i.e. adding `δ` to `E_{ii}` while holding off-diagonals bounded by `|E_{ij}| ≤ τ`) restores strict diagonal dominance whenever `δ > (n - 1) * τ`, giving quantitative margin `E_{ii} - offDiagAbsSum E i ≥ δ - (n - 1) * τ > 0`.
     - **Denominator-Clearing Homogeneity Theorem:** For any integer `c ≠ 0` and vector `v`, `quadForm M (fun i => c * v i) = c * c * quadForm M v`, lifting integer PD/PSD directly to rational vectors without `ℚ` or classical axioms!
  4. `Int64GramPsd/Int64Bounds.lean`:
     - Define `INT64_MAX : Int := 9223372036854775807` (`2^63 - 1`) and `INT64_MIN : Int := -9223372036854775808` (`-2^63`), and predicate `inInt64 (x : Int) : Prop := INT64_MIN ≤ x ∧ x ≤ INT64_MAX`.
     - **Universal Signed `int64` Overflow-Safety Theorem (all `n, k : Nat`!):** Given `|M i j| ≤ mMax`, `|G i c| ≤ gMax`, and the exact certificate budget `(n + 2) * (mMax + k * gMax * gMax) ≤ INT64_MAX` (with `mMax ≥ 0, gMax ≥ 0`), prove constructibly that:
       1. Every partial sum & final Gram entry `(G Gᵀ)_{ij}` satisfies `|(G Gᵀ)_{ij}| ≤ k * gMax^2` and `inInt64`,
       2. Every residual entry `E_{ij} = M_{ij} - (G Gᵀ)_{ij}` satisfies `|E_{ij}| ≤ mMax + k * gMax^2` and `inInt64`,
       3. Every partial & total off-diagonal absolute sum `offDiagAbsSum E i` satisfies `≤ n * (mMax + k * gMax^2)` and `inInt64`,
       4. Every Gershgorin margin `E_{ii} - offDiagAbsSum E i` satisfies `|margin_i| ≤ (n + 1) * (mMax + k * gMax^2)` and `inInt64`!
     - **Concrete Dimension Benchmarks:** Prove exact numerical `int64` budget safety for `n = 4`, `n = 16`, and `n = 64` at realistic matrix/factor magnitudes!
  5. `Int64GramPsd/Witnesses.lean`:
     - Executable boolean checker `checkGramPsdCert` + **Soundness Bridge Theorem**: `checkGramPsdCert M G = true → IsStrictPD M` (proved cleanly via the universal theorems above — NOT tautological!).
     - Concrete certified positive witnesses (`n = 2, 3, 4` shifted-Cholesky Gram+residual matrices, matching real integer-scaled witnesses from `INT64_GRAM_PSD_CERT.json`) proved strictly PD via the soundness bridge!
     - Concrete adversarial negative witnesses (indefinite matrix with negative Rayleigh quotient `vᵀ M v < 0`, singular rank-deficient PSD matrix with nonzero null vector `vᵀ M v = 0`, unshifted `E_{ii} = 0` off-diagonal failure, and asymmetric residual rejection) proved cleanly with `[]` axioms!
     - Exact `2×2` and `3×3` Bareiss / Sylvester principal-minor equivalence theorems linking leading principal minors `Δ_1 > 0, Δ_2 > 0, Δ_3 > 0` to strict quadratic-form positivity over `ℤ`!
  6. `VerifyAxioms.lean`:
     - Imports `Int64GramPsd`, prints `#print axioms` for EVERY key public theorem, AND verifies via a clean `elab`/meta check or exhaustive `#print axioms` check that NO theorem depends on `propext`, `Classical.choice`, `Quot.sound`, or `sorryAx`! (Zero `sorry`, zero warnings!)

### 3. Verification Gates (MUST ALL PASS BEFORE PUSHING!)
1. **Lean Build & Kernel Replay (ALWAYS wrap under `flock /tmp/lean_build.lock`, NO `-j 1`!):**
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/verge_int64_gram_psd/studies/int64_gram_psd_cert" && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh Int64GramPsd && lake env "$HOME/.local/bin/leanchecker" --fresh VerifyAxioms'`
   - Confirm `lake build` exit `0`, **0 warnings**, `leanchecker --fresh` exit `0`, and **every public theorem has `[]` axioms** (zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`). Count exact public `theorem` declarations!
2. **Python `3× -I` Parity:**
   - Run `verify_int64_gram_psd.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming `104/104` checks (`failures=0`), bit-identical `INT64_GRAM_PSD_CERT.json` SHA-256 across all 3 modes!
3. **Documentation (`apros` / Hygiene) & `SHA256SUMS`:**
   - Write a clear, concise `studies/int64_gram_psd_cert/README.md` (author: Ahraz Arifuddin; direct mathematical prose, zero internal tracking IDs like `Rank 18`/`EXP-*`/`SOP-*`/`LPI-*`, zero AI/vendor/CLI mentions, zero `/home/<user>` paths) summarizing the mathematical theorems, exact `int64` overflow safety bound, unshifted vs shifted contrast, adversarial kills, and reproduction commands.
   - Generate `studies/int64_gram_psd_cert/SHA256SUMS` covering all study files (excluding `.lake/` and `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes `100%`. Add a `.gitignore` inside `studies/int64_gram_psd_cert/` ignoring `.lake/` and `__pycache__/`.
4. **Safety & Hygiene Audit:**
   - Run `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check "$HOME/.cache/aletheia-work/verge_int64_gram_psd/studies/int64_gram_psd_cert"` and verify `PASS` (`0` leaks, `0` bare asserts, `0` pycache).
5. **Commit, Push & Open PR on `Foundation-0/verge`:**
   - Ensure `git status` shows ONLY `studies/int64_gram_psd_cert/` files (zero `.lake/`, zero `__pycache__/`).
   - Commit with clean message (NO AI mentions or `Co-Authored-By` trailers!).
   - Push standalone: `git -C "$HOME/.cache/aletheia-work/verge_int64_gram_psd" push -q -u origin feat/int64-gram-psd-cert`.
   - Open PR standalone with `gh pr create --repo Foundation-0/verge --head feat/int64-gram-psd-cert --base main --title "Add Pure-Init Lean 4 and exact int64 shifted-Cholesky Gram-residual PSD study" --body "..."` (`apros` direct prose, exact theorem counts, axiom-free status, `3× -I` counts, cert SHA-256, zero internal IDs/AI mentions).

### 4. Receipt
Write a crisp 10–15 line key=value receipt to `$HOME/Projects/expedition/scratch/verge_int64_gram_psd_pr_receipt.txt`:
`PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THEOREM_COUNT=...`, `AXIOMS=[]`, `LEAN_BUILD_RC=0`, `LEAN_WARNINGS=0`, `VERIFY_AXIOMS_RC=0`, `LEANCHECKER_RC=0`, `PY_3X_CHECKS=...`, `CERT_SHA256=...`, `AUDIT_CHECK=...`, `SHA256SUMS_STATUS=...`.
