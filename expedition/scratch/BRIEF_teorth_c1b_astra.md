# Pure-Mathematics Optimization Task — Constant `1b` (`teorth/optimizationproblems`, Zero Open PRs)

You are working on improving the known certified bounds for **constant `1b`** in `teorth/optimizationproblems` (reference notes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/TEORTH_OPT_PORTAL_CONVERGENCE.md`, Section 2, Entry #6).

## Live Frontier (Check Fresh via `gh` First!)
- `teorth/optimizationproblems` `constants/1b.md` on `main`:
  - Lower bound: unstarred `0.38063623`, provisional **`> 0.38068316600012*`** (`[NW2026L2]`, 149 guards, 141 root retargeting/splits, 65,191 positive leaves).
  - Upper bound: unstarred `0.380854891578882760`, provisional **`0.380854886788635231*`** (`N = 7,012,352`, `D = 2^53`).
  - Zero open pull requests touched `1b` at snapshot time — verify fresh via `gh pr list --repo teorth/optimizationproblems --state open --search "1b"`.

## Mathematical Strategy (Attack BOTH Lower and Upper Bounds — Ship Whichever Strictly Improves the Live Frontier, or Both!)
1. Fetch `constants/1b.md` and the pinned replay data for `[NW2026L2]` (lower) AND the pinned `0.380854886788635231*` witness (upper). Reproduce the existing exact bound(s) completely first!
2. **Upper-bound attack (`< 0.380854886788635231`):**
   - Look closely at the exact `C1b` upper-bound construction (step-function / discrete nonnegative sequence minimizing the $L^\infty$ autoconvolution/odd-part functional on $N = 7,012,352$ or finer/structured grid!).
   - Transfer our exact sparse mass-preserving affine tilt / two-child common split / local coordinate exchange + exact integer FFT/autoconvolution verification from `Foundation-0/math0#170` (`teorth#1133`, which beat `C1a` cleanly!) to see if a sparse exact-rational perturbation or dyadic refinement strictly lowers the certified upper bound below `0.380854886788635231`!
3. **Lower-bound attack (`> 0.38068316600012`):**
   - Simultaneously inspect `[NW2026L2]`'s 149 guards & 65,191 positive leaves. Using our exact LDL / integer Cholesky factor checks + adaptive dyadic box refinement (`Foundation-0/continuum#63/#64`, `Foundation-0/math0#159`, `Moissanite-Labs/siliquant#203`), test whether retargeting the weakest secants / adaptively subdividing only the tightest margin leaves raises the certified lower bound strictly above `0.38068316600012` (preserving exact charged cellwise lift, normalization $f+g=1, \int f=1$, complete partition cover, and rigorous outward rational/interval Fourier tail bounds!).
4. **Exact Verification & Negative Controls:**
   - Zero uncovered leaves, zero Cholesky/PSD failures, zero floating-point core assumptions (`int`/`Fraction` + rigorous outward interval/Arb bounds where transcendental functions enter, `0` bare `assert`s).
   - Build a separately implemented independent verifier, run `>= 15` negative-control tests, and verify `3/3` R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).

## Deliverables & Strict Human-Review Policy for `teorth/optimizationproblems`
- **Do NOT open a pull request on `teorth/optimizationproblems` directly!** Prepare the fork branch and review files so the human author can review and submit.
- **If `RECORD_BEATEN=YES` (lower `> 0.38068316600012` OR upper `< 0.380854886788635231` or BOTH):**
  1. Open a pull request on our repository `Foundation-0/math0` in strictly disjoint directory **`teorth_c1b/`** (branch `feat/teorth-c1b-record`, crisp prose following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, no internal IDs, no local host paths).
  2. Push a clean fork branch `ahrazzle/optimizationproblems:1b-bound-improvement` based on latest `teorth/optimizationproblems:main`, updating `README.md`, `constants/1b.md`, and `progress.md` cleanly.
  3. Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_1b_pr/{diff.patch,body.md,VERIFICATION.md}` (clean `apros` prose, past tense for completed automated checks, concise AI disclosure per `CONTRIBUTING.md`, no redundant asterisk-explanation sentence).
- **If `RECORD_BEATEN=NO`:**
  - Record exact best achieved values and verified structural obstruction in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_1b_pr/VERIFICATION.md` (open a `Foundation-0/math0` PR in `teorth_c1b/` only if a genuine new exact theorem/obstruction is established).

## Required Receipts (Write Identically to BOTH Paths, `<=20` Lines)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c1b_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c1b_ext_receipt.txt`
Keys: `STATUS`, `RECORD_BEATEN` (`YES`/`NO`), `SIDE_IMPROVED` (`LOWER`/`UPPER`/`BOTH`/`NONE`), `OLD_MAIN_BOUND`, `NEW_BOUND`, `GAIN`, `MATH0_PR_URL`, `TEORTH_FORK_BRANCH`, `TEORTH_FORK_SHA`, `DIFF_PATH`, `BODY_PATH`, `VERIFICATION_PATH`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS_PASSED`, `R4_PARITY`, `CORE_FLOATS`, `BARE_ASSERTS`, `PYCACHE`, `CLEANUP_OK`.
Clean up temporary clones in `/tmp` via `shutil.rmtree` before finishing.
