# Finish Independent Audit & SOP-27 Why-Peel: Foundation-0/math0 PR #301 (`e(0) = 75`, slope `23/2`)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/PROMPT_SOP27_MATH0_PR301.md` and inspect the already-written exploratory scripts `explore.py` and `explore2.py` (plus `snapshot/studies/abc-improved/`) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/`.

Execute fast and cleanly (target <150s total; DO NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/math0` or GitHub; ZERO em dashes U+2014 and ZERO en dashes U+2013 anywhere!):
1. Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/verify_math0_pr301_indep.py` (pure exact `int`/`Fraction`, 0 floats in theorem checks, 0 bare `assert`s, `<=15s/mode`) independently verifying:
   - ALL 4 side conditions for `n = 0..12` and asymptotic `n >= 13` (`floor(23*n/2) + 84`).
   - Exact outside-box floor proof/audit over all `(d, l, b, u) in N^4`: prove whether `e(0) = 75` is sharp (`TRUE_BEDROCK` of the `Tuned.lean` side conditions) or if ANY tuple beats `75`!
   - Exact bit-budget decomposition of `e(0) = 75` and asymptotic slope `23/2 = 11.5`, PLUS T2 counterfactual showing how much `e(0)` drops if `m = 2^l` (dyadic) is relaxed to general integer `m` or if `211815584` / `48(D+j)+2` changes!
2. Run 3-mode R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm identical stdout SHA-256!
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/SOP27_WHY_PEEL_MATH0_PR301.md` (full 5-layer Why-peel + T1-T4 certificate + high-value actionable feedback for `@orda-aska` on PR `#301`, `em=0 en=0`).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/RECEIPT_SOP27_MATH0_PR301.md` (`<=25` lines: exact check count, R4 parity SHA-256, `e(0)=75` sharp/beatable verdict, bit budget & `23/2` slope decomposition, top 3 review notes for `@orda-aska`, SHA-256s, `em=0 en=0`).
