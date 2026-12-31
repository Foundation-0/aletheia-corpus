# Surgical Polish — Erdős Problem #36 Minimum Overlap Study (Close ALL 15 P1 + 5 P2 Findings)

## Mission
The independent blinded cross-family audit of your clean-room Erdős Problem #36 study (`AUDIT_OPUS71_VERDICT.md` in this directory) independently confirmed **ALL 7 core theorems hold (`P0: 0`)** via zero-shared-code exact arithmetic, and returned **`PASS_WITH_FIXES | P0: 0 | P1: 15 | P2: 5`**.

Read the COMPLETE file:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap/AUDIT_OPUS71_VERDICT.md`

Close **EVERY SINGLE ONE** of the **15 P1 findings (`P1-01` .. `P1-15`)** AND **ALL 5 P2 findings (`P2-01` .. `P2-05`)** cleanly in this directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap`

## Key Requirements Across All 20 Items
1. **`P1-01` (Theorem 7 Quantifiers):** Tighten the statement and explanation in `MANUSCRIPT.md` and `OPUS71_ERDOS36_REPORT.md` so Theorem 7 states unambiguously that it obstructs any single convex relaxation valid throughout the box $B$ (matching the exact rational/convex-set statement).
2. **`P1-02` (Upward Rounding of Upper Bounds):** NEVER truncate an upper bound downward! Every quoted decimal upper bound (both `MANUSCRIPT.md`, `OPUS71_ERDOS36_REPORT.md`, `verify_erdos36.py`, and `run_r4.py`) must be strictly **rounded UP** (exact ceiling at the quoted precision) and verified against exact `Fraction` inequalities (`exact_max < quoted_decimal`).
3. **`P1-03` .. `P1-15` (All 13 Adversarial Verifier Blind Spots):**
   - Implement clean, exact, zero-float mathematical checks closing EVERY SINGLE ONE of `P1-03` through `P1-15` (vertex test orientation `w < 0` vs `w > 0`, outward rounding `+= 4` checked against independent bounds, `8*size*runs` primitive endpoint allowance checked against independent trigonometric intervals, even witness maximum bound tightness, strict support-list uniqueness with zero duplicate indices, exact certificate count & non-duplication for antisymmetric certs, strict dual row kind validation with zero catch-all branch, strict `>= 0` pivot check including negative/indefinite/singular self-test cases, binding Theorem 3/7 centres & constants independently of printed claims, exact wall weight total & mean maximum check, exact `LOCAL` threshold bound independent of the tested constant, independent child-endpoint / parent-coverage interval continuity check catching tiny gaps like `(hi-mid)/2^25`, and full-domain `[-2, 2]` mass check including asymmetric tail tests catching `[-1, 2]`).
   - Add **explicit targeted mutants** in `mutate_erdos36.py` reproducing ALL 13 adversarial edits (`P1-03`..`P1-15`) AND verify every single one is **killed by its intended check** with **0 survivors, 0 misattributed, 0 exception-only, 0 invalid**!
4. **`P2-01` .. `P2-05` (All 5 P2s):**
   - `P2-01`: Fix exact decimal transcription in `MANUSCRIPT.md:177` via exact integer long division (`0.3807185192272369...`).
   - `P2-02`: Document the exact fixed-point error budgets and magnitude bounds behind `+4`, and add explicit outward corrections to the bath-floor diagnostic and wall proximity check.
   - `P2-03`: Remove tool/system names (cite authors of [7] directly instead of system name), remove task-prompt wording and internal `Axis 3` label from `OPUS71_ERDOS36_REPORT.md` and `MANUSCRIPT.md`.
   - `P2-04`: Use `"provisionally identified results"` instead of `"new content"`, credit `0.380627425` explicitly to Wetch (MathWorld), and verify/source or remove any unauthenticated older exact upper fraction in `verify_erdos36.py:35`.
   - `P2-05`: Harden JSON input validation (unique keys/orbits, exact integer numeric fields, matching lengths with zero silent `zip` truncation, prescribed mode lists, valid positive denominators, separate pair-diagonal validation).
5. **Preserve Clean-Room & Pure Exact-Rational Discipline:**
   - Pure Python stdlib ONLY (`int`, `fractions.Fraction`), ZERO floats/complex/true division/bare `assert`, ZERO `/home/<user>` paths, ZERO internal IDs, ZERO model/vendor/CLI names.
   - Run (CPU-only, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`):
     - `python3 -I -B run_r4.py --write --jobs 2`
     - `python3 -I -B run_r4.py --check --jobs 2`
     - `sha256sum -c SHA256SUMS.txt` (7/7 OK)
     - Confirm `find . -name '__pycache__' -o -name '*.pyc'` is EMPTY (`0`).
   - Also verify in `/tmp` (deleted after) that renaming `OPUS71_ERDOS36_REPORT.md` -> `STUDY_REPORT.md` passes `run_r4.py --write --jobs 2` and `--check --jobs 2` cleanly!
6. **Receipt:** Write a concise item-by-item closure receipt (`P1-01..P1-15` and `P2-01..P2-05`, before/after check & mutant counts, exact commands & output) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap/REPAIR_OPUS71C_RECEIPT.md`
