# Independent Zero-Shared-Code Audit & SOP-27 Why-Peel: Foundation-0/math0 PR #301 (`e(0) = 75`, slope `23/2`)

## Context
Collaborator `@orda-aska` opened public PR `#301` on `Foundation-0/math0` ("abc-improved v2: certificate-driven constants (inner exponent 75 at n = 0)", head `7f6d4fa2cfc3b821d74cb5600c6070faa2f46bc5`).
All 8 changed head files are already downloaded in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/snapshot/` and the complete diff is in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/pr301.diff`.
DO NOT post anything to GitHub and DO NOT mutate `[REDACTED_SECRET:unix_home_path]/Projects/math0`. ZERO em dashes (U+2014) and ZERO en dashes (U+2013) anywhere!

## Tasks (Zero-Skim + SOP-27 + R4 Parity)
1. **Independent Exact Verification (`verify_math0_pr301_indep.py`, 0-shared-code):**
   - Inspect `snapshot/studies/abc-improved/lean/AbcImproved/Tuned.lean` and `snapshot/studies/abc-improved/scripts/verify_tuned_certificates.py` (plus `CHANGELOG.md`, `README.md`, `VERIFICATION_RECEIPT.md`).
   - Independently re-derive and check ALL 4 side conditions (room inequality for all `A >= 512`, slope inequality `(b*D*j + 48*(D+j) + 2)*(t+2) <= b*D^2`, bound on `64*(r+m+D+j)`, and exact power-of-two threshold inequality) for `n = 0..12` AND asymptotic `n >= 13` (`floor(23*n/2) + 84`).
   - Independently audit the **outside-box floor argument** (`d > 96` or `b > 256` or arbitrary `l, u`): prove or falsify in exact `int`/`Fraction` arithmetic whether ANY tuple `(d, l, b, u)` anywhere in `N^4` can achieve `e(0) <= 74` (or beat any entry in `n = 0..12`!) under the exact side conditions of `Tuned.lean`!
   - Check if `studies/abc-improved` exists locally in `[REDACTED_SECRET:unix_home_path]/Projects/math0` (read-only check only; do NOT modify `[REDACTED_SECRET:unix_home_path]/Projects/math0`!). Note what Lean declarations `Tuned.lean` imports from `AbcImproved.Rational` and verify there are no hidden vacuity traps, unused hypotheses, or custom axioms in the diff.
2. **Mandatory SOP-27 Recursive Why-Peel + T1-T4 False-Bedrock Sieve (`SOP27_WHY_PEEL_MATH0_PR301.md`):**
   - Peel layer by layer WHY `e(0) = 75` and WHY the asymptotic slope is `23/2 = 11.5`:
     - **Layer 1:** Exact additive decomposition of the 75 bits at `n = 0` (how many bits come from the upstream `211815584` range constant, how many from `D = 16*d*(l+3)`, how many from `48*(D+j)+2` vs `96*D`, and how many from restricting `m = 2^l` to powers of 2!).
     - **Layer 2 (T1 Prototype/Capacity Split):** Separate tuning artifacts (fixed `(48, 16, 64, 512)` integer constants, `m = 2^l` dyadic discretization) from structural bottlenecks.
     - **Layer 3 (T2 Basis/Representation Swap):** Test in exact `int`/`Fraction` arithmetic how much `e(0)` and the `23/2` slope drop if you swap `m = 2^l` to general integer `m` (non-dyadic auxiliary amplification) OR relax the `211815584` range constant!
     - **Layer 4 (T3 Dual/Quotient/Inversion Flip):** Connect the `m = 2^l` dyadic tower + `(48(D+j)+2)h/r` height slope back to bare amplification operators (how does tightening the linear error coefficient shift the double-exponential exponent `e(n)` linearly vs logarithmically?).
     - **Layer 5 (T4 Explicit True-Bedrock Certificate or `FALSE_BEDROCK_SUSPECT`):** Certify exact sharp lower bound for the `Tuned.lean` inequality system (`TRUE_BEDROCK` for fixed upstream constants, vs exact unlocked gain if `m = 2^l` or `211815584` is improved) + actionable, high-value mathematical feedback for `@orda-aska` on PR `#301`!
3. **3-Mode R4 Parity:**
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/verify_math0_pr301_indep.py` (ZERO floats in theorem checks, ZERO bare `assert`s, `<=15s/mode`) under `-I -B`, `-I -O -B`, `-I -B -W error` and verify identical stdout SHA-256!

## Deliverables (ALL in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/`, `em=0 en=0`)
1. `SOP27_WHY_PEEL_MATH0_PR301.md`
2. `verify_math0_pr301_indep.py` (3-mode R4 PASS)
3. `RECEIPT_SOP27_MATH0_PR301.md` (`<=25` lines: exact check count, R4 parity SHA-256, whether `e(0) = 75` is sharp or beatable, exact bit budget of `75` & `23/2` slope, top 3 review insights for `@orda-aska`, SHA-256s, `em=0 en=0`).
