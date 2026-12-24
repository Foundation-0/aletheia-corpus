# Anthropic Batch API Instrument #1 — Pilot 3: 6 High-Edge Unsolved Math Frontiers

You are executing **Pilot 3** of our programmatic multi-tier **Anthropic Batch API** mathematical discovery engine (Instrument #1), reusing and improving the proven 3-stage Batch architecture from Pilot 2 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p2/`).

## Strict Guardrails
- **100% PURE MATHEMATICS & EXACT CLASSICAL MECHANICS ONLY (`H4`):** Zero ML, zero RL, zero neural networks, zero quantization, zero model weights anywhere in prompts, code, or reports.
- **Hard Spend Cap:** **`$10.00` USD hard ceiling** (using Anthropic Message Batches API 50% discount; inspect Pilot 2's runner under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p2/` to reuse the exact API key loader path, model IDs, and cost-accounting formula!). Never print, echo, log, or serialize the API key (`KEY_LEAKS=0`).
- **NO `lake build` or Lean compilation** (host `MemAvailable < 8 GiB`; exact `int` / `fractions.Fraction` / SymPy via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` if needed, bounded memory, `PYTHONDONTWRITEBYTECODE=1`).
- **Discovery naming discipline (`LPI-108`):** Put all artifacts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p3/` and write your primary report to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p3/REPORT_API_OPEN_MATH_PILOT3.md`
  Do **NOT** create any `SOP27_WHY_PEEL_*.md` file and do **NOT** call `--mark-peeled` on `breakthrough_autopeel_check.py`, so `LPI-108` automatically triggers an independent post-discovery `SOP-27` Why-Peel on verified `N1` findings!
- **Verification hygiene:** Zero bare `assert` statements; exact arithmetic (`int`, `fractions.Fraction`, exact rational interval/Krawczyk or SymPy); verify the deterministic standalone verifier `verify_pilot3_exact.py` under `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`); emit `PILOT3_EXACT_CERT.json` with SHA-256; run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p3/`; zero `/home/<user>` path leaks; `external_PRs=0` in this pass.

## Architecture (Reuse & Upgrade Pilot 2)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_cascade_p2/` (runner script, key discovery, batch polling, cost tracker) and the latest exact statements from Pilot 2 / Depth-3 (`scratch/pilot2_emergence_d2_receipt.txt`, `scratch/allm_and_tao_asymptotic_d3_receipt.txt`, `scratch/cerny_triff_emergence_d2_receipt.txt`).
2. Run a clean **3-Stage Programmatic Batch Cascade** (hard budget cap `$10.00` USD total):
   - **Stage 1 (Broad Structured Generation — Haiku/Sonnet Batch, 50% discount):** Generate >= 72 structured JSON mathematical candidates (explicit rational coordinates, witness graphs, dual multipliers, algebraic conjectures, or proof blueprints) across the 6 frontier problems **Q1–Q6** below. Enforce strict JSON schemas and auto-fill any truncated items within cap.
   - **Stage 2 (`$0` Exact-Z/Q Adversarial Verifier Filter):** Independently evaluate every Stage-1 candidate with ZERO-shared-code exact arithmetic (`int`, `fractions.Fraction`, exact Sturm/Krawczyk/LP/combinatorial checkers). Classify every candidate honestly (`FAIL`, `PARTIAL`, `PASS_EXACT`).
   - **Stage 3 (Deep Frontier Synthesis — Opus Batch, 50% discount):** Feed ONLY the surviving `PASS_EXACT` / sharpest near-miss diagnostics + exact counterexamples to Opus via Batch API to synthesize rigorous proofs, closed-form theorems, exact sharper witnesses, or obstruction certificates.
   - **Stage 4 (`$0` Independent Exact Re-Verification):** Treat all Opus prose as untrusted (`Law 3`). Re-verify every claimed theorem, witness, bound, and counterexample independently in `verify_pilot3_exact.py` (`3x -I PASS`, `0` bare asserts).

## The 6 High-Edge Unsolved Frontier Targets (Q1–Q6)
1. **Q1 — Riesz Convex Polygon Sharpness & Unit-Charge Multiplicity (building on `math0#137` + `#140`):**
   - Known: `N = 2m - 1` positive weighted sites give >= `m` strict minima for all `alpha > 0`; unit charges (`q_j = 1`) on convex pentagons give >= 3 minima for `alpha in {1/10..10}`; convex 4-gon (`N = 4`) reaches >= 3 minima down to `alpha ~ 11.354`.
   - **Attack:** (a) Push convex 4-gon (`N = 4`, >= 3 minima) strictly below `alpha = 10` (or determine exact infimal threshold / obstruction across convex quadrilaterals with positive weights); (b) Certify **unit-charge (`q_j = 1`)** convex 7-gons (or 6-gons!) with >= **4 strict local minima** via exact rational Krawczyk intervals at `alpha = 1, 2` (or prove sharpness of `N = 2m - 1`).
2. **Q2 — Tao ISP `d = 9` Exact Pin & `d = 10` Bracket (building on `math0#135` + Pilot 2):**
   - Known: `555 <= D*(9) <= 558` (just below `1/2`; `554 <= D*(9) <= 558` strictly inside at `r = 40001/10000`), and exact disk limit `lim_{M->inf} W*(M, eps) * eps^{2M} = 2/(1 - eps^4)`.
   - **Attack:** (a) Narrow the 4-integer gap `{555, 556, 557, 558}` for `D*(9)` (either construct an exact certified `557` or `556` witness, OR lift the exact rational lower bound above `555`); (b) Compute the first exact certified non-trivial bracket for **`d = 10`** and exact second-order asymptotic term of `W*(M, eps) * eps^{2M} - 2/(1 - eps^4)`.
3. **Q3 — Černý Connected-Swap All-n Rank-(n-1) Theorem (building on `math0#139`):**
   - Known: All-`n` idempotent formula `rt(Q) = n - 1 + sigma(u) - d_G(u, w)`; rank-(n-1) connected-swap maxima `8, 13, 19, 26` for `n = 4, 5, 6, 7` (`= n(n+1)/2 - 2`, 4 extremal families at `n = 7`).
   - **Attack:** Prove or falsify the general-`n` rank-(n-1) connected-swap maximum `n(n+1)/2 - 2` (including checking `n = 8` for counterexamples or matching extremal families, and characterizing why non-idempotent singular maps gain/lose exact step counts relative to `n - 1 + sigma(u) - d_G(u, w)`).
4. **Q4 — Trifference Below `5/2` & Exact Triple-LP / Higher-Moment Bounds (building on `math0#139`):**
   - Known: Sharp 4th-moment scalar-row constant `55/18`, asymptotic `<= 5/2 + o(1)`, exact pair-LP values `6, 9, 63/5, 423/23` vs exact sizes `6, 9, 10, 13` (`n = 3..6`).
   - **Attack:** Test exact **3-coordinate / triple-LP** (for `n = 5, 6, 7`) and non-linear / 6th-moment / block-projection duals to beat the pair-LP values (`< 63/5`, `< 423/23`) and test whether the asymptotic constant `5/2` can be strictly broken below `5/2` (exact rational certificate or sharp obstruction!).
5. **Q5 — Fermat-Quotient Carry Wall: All-Prime Classification (`p <= 199`) & Order >= 3 Law (building on `math0#140`):**
   - Known: Exact lift criterion `prefix == 8 q_p(2) (mod p)`; walls at `3, 5, 11, 13, 19, 23`; `p = 7` exceptions `s = 4, 5, 6` (orders `3, 2, 2`); `p = 17` exceptions `s = 9..16` (order `2` except `s = 10` reaching order `min(h+1, 4)`).
   - **Attack:** Exhaustively scan primes `3 <= p <= 199` (exact `int`) to map ALL carry-wall exceptions and order >= 3 lifts, then derive & prove the exact algebraic mechanism (higher Fermat quotients / `p`-adic `Gamma_p` / Bernoulli congruence) governing why `s = 10` at `p = 17` and any newly found primes jump to order >= 3 or >= 4.
6. **Q6 — All-D Cyclic/Regular Polytope Riesz Isotropy Law & Symmetric Kuramoto Swing-Hessian Sign-Flip Cliffs (building on `math0#140` + Vector 4):**
   - Known: 3D equal disphenoid `alpha_crit = max(H, 2/H - 1)`, 4D cyclic polytope `alpha_crit = max(2H, 2/H)`.
   - **Attack:** (a) Derive and prove the exact closed-form `alpha_crit(D, H)` for higher-dimensional cyclic/symmetric polytopes (`D = 5, 6, ...` and general `D`); (b) Derive exact-Q closed-form Schur-complement / Wilkinson-tube sign-flip cliff thresholds (`det(J) = 0`) for symmetric `n`-bus ring/star/complete Kuramoto AC swing-equation Hessians and prove the exact operator correspondence (or obstruction) to the Riesz-Hessian isotropic threshold.

## Ledgers & Receipt
- Append concise factual entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md` (recording exact Pilot 3 USD spend and updated cumulative grant total).
- Write a concise receipt (<= 25 lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_open_math_pilot3_receipt.txt`
  with exact USD breakdown (Stage 1/2/3/Total, Batch IDs, `OUTSTANDING_USD=0`), `Q1..Q6` verdicts (`N0`/`N1`/`OPEN`) + crisp formulas/numbers, `VERIFY_3X_I=PASS`, `CERT_SHA256=...`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS`, `PYCACHE=0`, `KEY_LEAKS=0`, `BARE_ASSERTS=0`, `LAKE_BUILDS=0`, `NO_PEEL_MARKED=YES`.
