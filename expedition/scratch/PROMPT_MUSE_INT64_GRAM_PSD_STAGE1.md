Build a clean, self-contained, 100% deterministic exact-integer (`int` / `fractions.Fraction`) certification and verification suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/int64_gram_psd_cert/` implementing **Overflow-Guarded `int64` Shifted-Cholesky Gram-Residual Gershgorin PSD Certification** (target repo: `Foundation-0/verge`).

### Strict Requirements
1. Pure Python stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`, `time` — do NOT write wall-clock timings into the deterministic JSON cert!). ZERO third-party imports (`numpy`/`scipy` banned in verifier!), ZERO bare `assert`s (use explicit `check(cond, label)` counting `total` and `failures` so `-I -B`, `-I -O -B`, and `-I -B -W error` execute identically!).
2. Keep floating-point strictly isolated to the **UNTRUSTED** approximate Cholesky factorizer `find_approx_factor(A)` (which proposes an integer lower-triangular factor `G` via float Cholesky + scaling/rounding). The **TRUSTED** certifier `certify_psd_int64(A_int, G_int, scale_f)` MUST use ONLY exact integer arithmetic AND enforce explicit signed `int64` (`[-2^63, 2^63 - 1]`) overflow guards on EVERY intermediate sum and product!
3. ZERO AI/vendor/CLI mentions or internal IDs in any file.

### Mathematical Specification & 4 Verification Pillars

#### Pillar 1 — Exact Shifted-Cholesky Gram-Residual Gershgorin PSD Theorem & `int64` Overflow Safety
- Given an `n x n` symmetric integer matrix `M` (representing `scale_f * A` where `scale_f > 0` is an exact positive integer, e.g. `2^20` or `10^6`, and `M = M^T`), and an untrusted integer matrix `G` (`n x n` lower triangular):
  1. Define exact Gram residual `E = M - G * G^T` (exact integer matrix!).
  2. Prove & verify the exact **Gershgorin strict-PSD margin**:
     `u = min_i (2 * E[i][i] - sum_j |E[i][j]|) = min_i (E[i][i] - sum_{j != i} |E[i][j]|)`.
     If `u > 0`, then `E` is strictly diagonally dominant with positive diagonal, hence `E > 0` strictly PD!
     Since `G * G^T >= 0` for EVERY real matrix `G`, `M = G * G^T + E > 0` strictly PD, hence `A = M / scale_f > 0` strictly PD!
  3. **Exact `int64` Overflow Guard (`INT64_MAX = 2^63 - 1 = 9223372036854775807`)**:
     Let `g_max = max_{i,j} |G[i][j]|`, `m_max = max_{i,j} |M[i][j]|`.
     - Every inner product `(G * G^T)[i][j] = sum_k G[i][k] * G[j][k]` has magnitude `<= n * g_max^2`.
     - Every residual entry `|E[i][j]| <= m_max + n * g_max^2`.
     - Every Gershgorin row sum `sum_j |E[i][j]| <= n * (m_max + n * g_max^2)` (and `2*E[i][i] - sum_j |E[i][j]|` stays bounded by `<= (n + 2) * (m_max + n * g_max^2)`).
     - Enforce BOTH the conservative analytical bound `bound = (n + 2) * (m_max + n * g_max^2) <= INT64_MAX` AND step-by-step exact `int64` range checking on every add/sub/mul during certification (`-2^63 <= val <= 2^63 - 1`)!
     - Compare with the compact sufficient condition `4 * n * (n + 3) * g_max^2 < 2^63 - 1` when `m_max <= n * g_max^2`.

#### Pillar 2 — Multi-Family Benchmark Suite Including Full `n = 64` Stress Matrices (`< 1s` Cert Time!)
- Test and certify ALL of the following deterministic exact-integer symmetric PD families (all generated purely deterministically from exact integer formulas — ZERO random/float RNGs!):
  1. **Tridiagonal / Laplacian + shift** (`n = 4, 8, 16, 32, 64`),
  2. **Ill-conditioned Hilbert-scaled matrices** (`n = 4, 6, 8`: cleared integer Hilbert `lcm * H_n` + tight positive shift, showing exact certification even at high condition number!),
  3. **Dense integer Gram + shift (`B * B^T + s * I`)** for `n = 8, 16, 32, 64` (including dense `n = 64` with non-trivial off-diagonal structure — verify exact `certify_psd_int64` completes on `n = 64` cleanly and fast!),
  4. **Near-singular boundary stress family** (`M = v v^T + eps_num/eps_den * I` cleared to integers, tracking the exact sharpest `scale_f` and margin `u > 0` where certification succeeds vs transitions to abstention when rounding error exceeds `eps`!).
- Cross-check EVERY certified matrix (`n <= 16` full exact `Fraction` Bareiss / LDL^T leading principal minors `Delta_1 .. Delta_n > 0` — zero-shared-code exact oracle!) against `certify_psd_int64` to confirm **100% agreement (0 false positives, 0 missed certified positives)**!

#### Pillar 3 — Shifted-Cholesky Precision & Scaling Analysis
- Compare unshifted float Cholesky (`G = round(chol(M))`) vs **epsilon-shifted Cholesky** (`G = round(chol(M - delta * I))` with explicit shift `delta > 0`) on ill-conditioned and dense `n = 16, 32, 64` matrices!
- Quantify exactly WHY shifting `M -> M - delta * I` BEFORE approximate Cholesky fixes Gershgorin margin failure: unshifted Cholesky puts `E[i][i] ≈ 0` (leaving `E[i][i] - sum_{j != i} |E[i][j]| < 0` even when `M` is strongly PD!), whereas pre-shifting by `delta` guarantees `E[i][i] ≈ delta`, pushing the Gershgorin margin strictly positive (`u ≈ delta - O(n * round_err) > 0`)!
- Verify this exact mechanism quantitatively across `n = 8, 16, 32, 64` (recording exact unshifted `u_unshifted <= 0` FAIL vs shifted `u_shifted > 0` PASS counts!).

#### Pillar 4 — Adversarial Negative Controls & Tamper Rejection (ZERO False Positives!)
- Build at least **8 distinct adversarial negative controls** and confirm `certify_psd_int64` REJECTS **100% (8/8)** of them:
  1. Singular rank-deficient PSD matrix (`det = 0`, `v v^T`),
  2. Indefinite matrix with tiny negative eigenvalue (`lambda_min = -1 / 10^6` cleared),
  3. Asymmetric matrix (`M != M^T`),
  4. `int64` overflow attack (huge entries exceeding `INT64_MAX` where silent wraparound would fake `u > 0` — MUST be caught by overflow guard!),
  5. Forged non-lower-triangular / corrupted factor `G` (`E` loses diagonal dominance),
  6. Invalid `scale_f <= 0`,
  7. Boundary `u = 0` (weakly diagonally dominant, NOT strictly positive `u > 0` — rejected for strict PD!),
  8. Near-miss off-diagonal perturbation flipping `u` from `+1` to `0` and `-1`.

### Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/int64_gram_psd_cert/verify_int64_gram_psd.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/int64_gram_psd_cert/INT64_GRAM_PSD_CERT.json` (deterministic, sorted keys, exact ints/rationals, zero timestamps/timings)
3. Run 3x parity check: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — confirm `failures=0` and identical SHA-256 of `INT64_GRAM_PSD_CERT.json` across all 3 runs!
4. Write a concise receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/int64_gram_psd_receipt.txt` with `CHECKS_3X`, `CERT_SHA256`, `N64_CERTIFIED`, `UNSHIFTED_VS_SHIFTED_PASS_RATE`, `ADVERSARIAL_KILL_RATE`, and `BAREISS_CROSSCHECK_AGREEMENT`.
