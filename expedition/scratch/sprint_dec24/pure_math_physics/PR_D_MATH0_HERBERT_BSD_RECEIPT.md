# PR D receipt: math0 Herbert BSD E_5 Lean benchmark

Date: 2026-12-31. Worker: rote_packaging (Aletheia SOP-11b/14/24).

## PR

- URL: https://github.com/Foundation-0/math0/pull/623
- Number: 623 (state: OPEN)
- Branch: `feat/herbert-bsd-e5-lean-benchmark` off `main`
- Commit SHA: `99e067144936e08d5af4e76eff58549aa8e31809` (single commit, 5 files, 3901 insertions)
- Staged folder (now removed): `/tmp/pr_stage_math0_herbert_bsd`, repo folder `herbert_bsd_e5/`

## Staged file SHA-256 (as committed; verified live via GitHub API)

| File | SHA-256 |
|---|---|
| `herbert_bsd_e5/HerbertBSDBenchmarkE5.lean` | `93b33fbff3b0b570122e8ce0a7bd3a165ce86d66bf23777244e472c865cd81e8` |
| `herbert_bsd_e5/verify_herbert_bsd_e5.py` | `f77a3eb5b0ab50e1ed6ae8d8df80a4a0990610edf95d4cf4efdd344978e02c24` |
| `herbert_bsd_e5/README.md` | `db666be201251c93b560bc2dbbae2c9c457cc6e78df887edeea566bd3f53ebf4` |
| `herbert_bsd_e5/ANALYSIS_AND_ROADMAP.md` | `3d628f14be5d3b28ff5c063c6c7e6e9f70b7ee6b0a47f26d1562a8412d6c7572` |
| `herbert_bsd_e5/SHA256SUMS.txt` | `6f590785c5bfdb3fef44c0d0af0c7ffcaaf8bf05b1e000394c0d39c56e324434` |

Original (unmodified) sources remain at
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/`
with `HerbertBSDBenchmarkE5.lean` SHA-256
`187078f459c0c182c69bc52075d5076bf43bacc5e7bf136c683e16e2d38c549f`.

## Scrubs applied (originals untouched)

- `HerbertBSDBenchmarkE5.lean`: one comment character, line 1678
  `§§7–8` -> `§§7-8` (en dash to ASCII hyphen). No code changed.
- `verify_herbert_bsd_e5.py`: docstring/comment characters only
  (en dashes, U+2212 minus, superscripts ² ³ ⁴ and subscript ₂ to ASCII).
  No code changed. File is now pure ASCII.

## Lean check verdict (post-scrub, host_resource_guard wrapped)

- `lean -o /tmp/pr_d_check/HerbertBSDBenchmarkE5.olean HerbertBSDBenchmarkE5.lean`:
  RC=0, stdout 19015 bytes (dependency inventory, identical byte count to the
  original receipt), stderr 0 bytes, 0 warnings/errors.
- `LEAN_PATH=/tmp/pr_d_check leanchecker --fresh HerbertBSDBenchmarkE5`:
  RC=0, stdout 0 bytes, stderr 0 bytes.
- `/tmp/pr_d_check` deleted after the check. `leanchecker --help` was never run.

## Verifier R4 parity verdict

Baseline captured from the ORIGINAL `verify_herbert_bsd_e5.py` before scrubbing
(RC=0 in all 3 modes, identical 1080-byte output, md5
`ddfe3536f0c6478bc71a9d530133ad75`). The staged scrubbed verifier was then run
from the staged folder in all 3 modes:

- `python3 -I -B verify_herbert_bsd_e5.py`: RC=0
- `python3 -I -O -B verify_herbert_bsd_e5.py`: RC=0
- `python3 -I -B -W error verify_herbert_bsd_e5.py`: RC=0

All three outputs `cmp`-identical to the original baseline: R4 3-mode
byte-identical parity CONFIRMED. The verifier reads no external files
(fully standalone; no `.tex` or archive dependency at runtime).

## Hygiene verdicts

- Zero-leak grep across all staged files (`/home/`, `Strike`, `Scout`, `LPI-`,
  `SOP-`, `CS-`, `K-06/11/12`, `EXP-Q`, `Track S`, `AUDIT-`, `herbert-bsd-peel`,
  `herbert_7a/7b/7c`, all listed model/vendor/CLI names,
  `Continuity_and_the_BSD_Problem`): 0 hits.
- Banned punctuation grep (em dash, en dash, curly quotes) on staged
  `.md`/`.py` and PR body: 0 hits. `.py` is pure ASCII.
- URLs: `https://zenodo.org/records/25838980` appears once (README only);
  `https://doi.org/10.5281/zenodo.25838980` appears once (ANALYSIS only);
  no URL in the PR body. `Foundation-0/f0#74` referenced once (PR body).

## apros gate verdicts (`verify_apros_gate.py --dupes --strict`)

Local staged files:

```text
PASS README.md
PASS ANALYSIS_AND_ROADMAP.md
PASS /tmp/pr_stage_math0_herbert_bsd/PR_BODY.md
summary: 0 failure(s), 0 warning(s)
```

Live read-back PR body (`gh pr view 623 --json url,number,state,body`,
byte-identical to the local PR_BODY.md):

```text
PASS /tmp/pr_live_body.md
summary: 0 failure(s), 0 warning(s)
```

Live gate output: 0 errors, 0 warnings (0/0 PASS).

## Notes

- PR body carries the automated-posting blockquote at the top, per task
  instruction (the apros skill default places it last; the task instruction
  was followed).
- Commit message is a single clean line with no co-author trailer, because the
  task's zero-leak policy bans vendor/CLI names in commit messages; this
  overrides the default commit footer.
- Honest scope stated in README, ANALYSIS_AND_ROADMAP.md and the PR body:
  kernel-verified exact algebra, finite saturation (3 candidate abscissae
  {-4, 25/4, -5/9}, 53-digit M_3 exclusion), rational bounds and conditional
  implications; rank, classical Sha finiteness (Gross-Zagier-Kolyvagin,
  Cassels-Tate) and the strong BSD coefficient identity remain named
  hypotheses; global arithmetic operator and continuity-first derivation open,
  with proved obstructions (prime-diagonal S_1/S_2, two-sided A(t) >= 0 at odd
  rank, E_5 CM by Z[i]).
