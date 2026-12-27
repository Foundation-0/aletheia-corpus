# NANO SHIP RECEIPT: LPI-391 NEW MATH STUDY

## Outcome

SHIPPED. One clean PR opened against `Foundation-0/math0`.

* PR: #377 https://github.com/Foundation-0/math0/pull/377 (state: OPEN)
* Base: `main`; head branch: `study/cutoffs-line-parity-spectral-lifting`
* Commit: `69cffecb097076a74b656b1b3201264e9dd1c5a2` ("Add cutoff classifications, line-all-even bounds, and spectral sign lifting study")
* Target directory in repo: `studies/cutoffs-line-parity-spectral-lifting/` (21 files, all tracked, zero untracked binaries or caches)

## Hygiene fixes applied inside the clean clone

* Renamed `NewMathWhyPeelBedrock.lean` -> `NewMathBedrock.lean` (including the Lean namespace and all `#print axioms` references) and `verify_why_peel_bedrock.py` -> `verify_bedrock.py`; updated every reference in `replay_lean.sh`, `check.sh`, `README.md`, `NEW_MATH_BEDROCK_REPORT.md`, `FINDINGS.md`, `verify_bedrock.py`, `lean_replay.txt`, `SHA256SUMS`, `receipt.json`.
* `NEW_MATH_BEDROCK_REPORT.md` inputs table (lines 17-20): replaced the four internal sibling filenames (`WHY_PEEL_AND_THEOREMS.md`, `AntiPriorChartObstruction.lean`, `ANTI_PRIOR_SUB34_REPORT.md`, `PAPER2_PAPER8_SEAMS_REPORT.md`) plus the same-class `PHI_KEYSTONE_CONTINUUM_REPORT.md` with clean self-contained study descriptions (Zeckendorf maximal-count bijection study; Problem 5.1 central-symmetry and anti-prior chart study; Walsh/Reed-Muller sign-lifting and Holonomy twist seams study; Golden-ratio keystone continuum study). No mathematical claim or number changed.
* Fixed the two apros A4 action-frame failures: line 46 ("Here is the source of the factorization." -> "The factorization follows from a two-dimensional identity.") and line 214 ("Here is a rank criterion that separates..." -> "A rank criterion separates the group representation from the geometric realization."). No mathematical claim or number changed.
* `rg -ni 'why.?peel|AntiPriorChartObstruction|ANTI_PRIOR_SUB34|PAPER2_PAPER8'` across the study directory: 0 hits.

## Verifiers re-run inside `studies/cutoffs-line-parity-spectral-lifting/`

All with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.

* `timeout 120 bash replay_lean.sh`: exit 0, empty stderr. 42 theorem dependency audits passed; `leanchecker --fresh -v NewMathBedrock` exited 0. Fresh transcript byte-identical to the prior one after the rename; written to `lean_replay.txt`. No `.olean`/`.lake`/temp artifacts left in the study folder (build used a mktemp dir).
* 3-mode Python parity, each `timeout 60`:
  * `python3 -I -B verify_bedrock.py` -> exit 0, empty stderr
  * `python3 -I -O -B verify_bedrock.py` -> exit 0, empty stderr
  * `python3 -I -B -W error verify_bedrock.py` -> exit 0, empty stderr
  * Stdout byte-identical across all three modes (sha256 `db4a9c6cee92750fededda6879fe4784e886f2b0b1987806dad2423d4fccbf6a`); `1,046,902` checks; `22/22` controls rejected; 42 Lean theorems audited. `receipt.json` regenerated (byte-identical to the pre-ship original) and `python_replay.txt` regenerated from a full `bash check.sh` run (exit 0, all three mode digests match).
* `SHA256SUMS` regenerated over all 21 tracked files (excluding itself), `LC_ALL=C` sorted; `sha256sum -c SHA256SUMS` exit 0, all OK.
* Bare `assert` scan (`rg -n '^\s*assert\b' --glob '*.py'`): 0 hits.
* Forbidden strings (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `why_peel`, `WhyPeel`, `WHY_PEEL`, em-dash U+2014): 0 hits across the whole study directory.
* `verify_apros_gate.py --dupes --strict` on `README.md`, `FINDINGS.md`, `NEW_MATH_BEDROCK_REPORT.md`: all exit 0, 0 failures (only A8 paragraph-length warnings, same class as before the fixes).

## PR body gates

* Staged body `/tmp/pr_body_lpi391_new_math.md`: `verify_apros_gate.py --dupes --strict` exit 0, 0 failures (2 A8 warnings on bullet-list blocks). Ends with exactly one line `> Automated posting by agentic team with human oversight.`
* Created via `gh pr create --repo Foundation-0/math0 --base main --head study/cutoffs-line-parity-spectral-lifting`.
* Live read-back: `gh pr view 377 --json body` fetched to `/tmp/live_pr_body_lpi391.md`; gate exit 0, 0 failures; content matches the staged file (GitHub adds one trailing newline).

## CI status

`gh pr checks 377 --watch`: all pass.

* Analyze (actions): pass (40s)
* Analyze (python): pass (58s)
* CodeQL: pass

## Cleanup

* Removed `/tmp/ship_lpi391_new_math`, `/tmp/pr_body_lpi391_new_math.md`, `/tmp/live_pr_body_lpi391.md` and all intermediate temp files.
* No `pkill`/`killall` used; no `leanchecker --help` run; `deliverable/` never edited in place (all fixes applied inside the clean `/tmp` clone).
