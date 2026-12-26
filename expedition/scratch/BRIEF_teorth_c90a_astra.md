# Pure-Mathematics Optimization Task — Constant `90a` (Minimum Modulus of a Distinct Covering System, Zero Open PRs)

You are working on improving the known certified bounds for **constant `90a`** (Erdős minimum-modulus distinct covering system problem) in `teorth/optimizationproblems` (reference notes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/TEORTH_OPT_PORTAL_CONVERGENCE.md`, Section 2, Entry #10).

## Live Frontier (Check Fresh via `gh` First!)
- `teorth/optimizationproblems` `constants/90a.md` on `main`:
  - Lower bound (explicit covering systems): `42` (unstarred, Owens), provisional **`48*`** (`[ZB2026]`, min modulus 48, 18,849 nodes, 70 outer tables, `p = 491` closes 145 prefixes with 71,195 classes).
  - Upper bound (non-existence): `13999` (unstarred), provisional **`13098*`**.
  - Zero open pull requests touched `90a` at snapshot time — verify fresh via `gh pr list --repo teorth/optimizationproblems --state open --search "90a"`.

## Mathematical Strategy (Attack BOTH Sides — Lower `>= 49` AND Upper `< 13098`!)
1. Fetch `constants/90a.md`, the pinned `[ZB2026]` min-modulus `48` covering system certificate, AND the pinned `13098*` upper-bound proof/replay. Also inspect `Foundation-0/math0#166` (our exact finite-cover / prime-power quotient-tree machinery from Erdős `#203`) and `Foundation-0/math0/projects/covering-min-modulus/tools/` if present!
2. **Lower-bound attack (explicit distinct covering system with minimum modulus `>= 49`!):**
   - Reproduce the pinned `48` certificate completely first with an independent recursive exact-LCM verifier (`0` uncovered residues across the entire LCM!).
   - Attempt to eliminate the single modulus-`48` congruence class (`a mod 48`) and cover its newly exposed residue fibre using strictly distinct unused moduli `>= 49` (leveraging the prime set of the old certificate plus the next several primes beyond `491`, or surgical local replacement of the `2^4 * 3`-level quotient subtree with higher-modulus cylinders using exact bitset/quotient-tree branch-and-cover!).
   - **Strict exactness:** EVERY residue modulo the full LCM MUST be covered (no finite truncation!), EVERY modulus MUST be strictly distinct and `>= 49`, verified by TWO separately written exact-integer verifiers!
3. **Upper-bound attack (unconditional proof lowering `13098*`!):**
   - Simultaneously inspect the exact `13098*` upper-bound proof (Balister–Bollobás–Morris–Sahasrabudhe–Tiba distortion method / prime-power moment inequalities). Check whether tighter exact-$\mathbb{Q}$ prime-stage scheduling, sharper exact rational fourth-moment / second-moment / Lovász Local Lemma parameters, or exact small-prime branching cuts cleanly lower the certified upper bound strictly below `13098` (with 100% rigorous outward rational/interval arithmetic and zero gaps in the analytic tail!).
4. **Exact Verification & Negative Controls:**
   - Independent 0-shared-code verifier (`int`/`Fraction`, `0` core floats, `0` bare `assert`s), `>= 15` negative-control tests (duplicate modulus, uncovered residue leaf, modulus `< 49`, perturbed distortion parameter), `3/3` R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).

## Deliverables & Strict Human-Review Policy for `teorth/optimizationproblems`
- **Do NOT open a pull request on `teorth/optimizationproblems` directly!** Prepare the fork branch and review files so the human author can review and submit.
- **If `RECORD_BEATEN=YES` (lower `>= 49` OR upper `< 13098` or BOTH):**
  1. Open a pull request on our repository `Foundation-0/math0` in strictly disjoint directory **`teorth_c90a/`** (branch `feat/teorth-c90a-record`, crisp prose following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, no internal IDs, no local host paths).
  2. Push a clean fork branch `ahrazzle/optimizationproblems:90a-bound-improvement` based on latest `teorth/optimizationproblems:main`, updating `README.md`, `constants/90a.md`, and `progress.md` cleanly.
  3. Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_90a_pr/{diff.patch,body.md,VERIFICATION.md}` (clean `apros` prose, past tense for completed automated checks, concise AI disclosure per `CONTRIBUTING.md`, no redundant asterisk-explanation sentence).
- **If `RECORD_BEATEN=NO`:**
  - Record exact best verified partial progress / structural obstruction in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_90a_pr/VERIFICATION.md` (open a `Foundation-0/math0` PR in `teorth_c90a/` only if a genuine new exact theorem/obstruction is proved).

## Required Receipts (Write Identically to BOTH Paths, `<=20` Lines)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c90a_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c90a_ext_receipt.txt`
Keys: `STATUS`, `RECORD_BEATEN` (`YES`/`NO`), `SIDE_IMPROVED` (`LOWER`/`UPPER`/`BOTH`/`NONE`), `OLD_MAIN_BOUND`, `NEW_BOUND`, `GAIN`, `MATH0_PR_URL`, `TEORTH_FORK_BRANCH`, `TEORTH_FORK_SHA`, `DIFF_PATH`, `BODY_PATH`, `VERIFICATION_PATH`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS_PASSED`, `R4_PARITY`, `CORE_FLOATS`, `BARE_ASSERTS`, `PYCACHE`, `CLEANUP_OK`.
Clean up temporary clones in `/tmp` via `shutil.rmtree` before finishing.
