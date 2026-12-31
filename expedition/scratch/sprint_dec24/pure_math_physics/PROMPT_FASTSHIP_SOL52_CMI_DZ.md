# Finish & Fast-Ship Verified Study Directly to `Foundation-0/math0` PR: Sharp CMI Constants, Golden Ratio & Dales-Zelazko

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/sharp_cmi_constants_golden_ratio_and_dales_zelazko`.
7 of 9 files ALREADY pass: `README.md` + `MANUSCRIPT.md` (`apros 0/0`), `verify_cmi_dales_zelazko.py` (`PASS primary checks=4989`), `independent_oracle.py` (`PASS oracle checks=5020`), `CERTIFICATES.json`, `verify_bundle.py`, and `LEAKS=0`.

## Why Previous Pass Hit Deadline
`mutate_cmi_dales_zelazko.py` ran ~134 sequential subprocess mutants taking >300s per run (so `verify_bundle.py` timed out!).

## Exact Fast-Fix & Fast-Ship Steps (V0 mechanical gates — ship straight to PR!)
1. Inspect `mutate_cmi_dales_zelazko.py` and `verify_bundle.py`: speed up `mutate_cmi_dales_zelazko.py` cleanly (e.g., evaluate mutants in-process via `exec`/`importlib` or `concurrent.futures.ProcessPoolExecutor(max_workers=4)` OR keep a representative paired mutant set of 24-36 sharp semantic mutants covering every theorem/certificate with `crash_as_kill=0`, `wrong_scorer=0`, deterministic sorted output, zero floats, zero bare `assert`s) so `mutate_cmi_dales_zelazko.py` finishes in <=30s under both `-I -B` and `-I -O -B`!
2. Run `python3 -I -B verify_bundle.py --root . --write` (to generate `BUNDLE_RECEIPT.json` and `SHA256SUMS.txt` cleanly, `8/8 OK`), then verify `verify_bundle.py --root . --check` produces byte-identical stdout under `-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`, `FILES=9`, `LEAKS=0`, and `apros --dupes --strict README.md MANUSCRIPT.md` -> `0/0`.
3. Clone `Foundation-0/math0` (`main`) into `/dev/shm/ship_math0_sol52_cmi_dz`, create branch `feat/sharp-cmi-constants-golden-ratio-and-dales-zelazko`, copy all 9 files into `studies/sharp_cmi_constants_golden_ratio_and_dales_zelazko/`, confirm `sha256sum -c SHA256SUMS.txt` (`8/8 OK`) and `python3 -I -B verify_bundle.py --root . --check` passes cleanly inside the clone.
4. Draft PR body in `/dev/shm/pr_body_sol52.md` (`apros --dupes --strict 0/0`, British spelling, zero em/en dashes, zero internal IDs/host paths/model names), commit, push, open PR against `Foundation-0/math0` `main`, verify live PR body passes `apros 0/0`, clean up `/dev/shm/ship_math0_sol52_cmi_dz` & `/dev/shm/pr_body_sol52.md`.
5. Write <=8-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SOL52_CMI_DZ_PR_RECEIPT.md`.
