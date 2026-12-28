# NANO SHIP RECEIPT: CascadeElites to Moissanite-Labs/weft-loom

## Result
- PR opened: https://github.com/Moissanite-Labs/weft-loom/pull/84 (task referred to it as PR #88; GitHub assigned #84)
- Branch: `feat/cascade-elites-forge` from `origin/main`
- Path in repo: `experiments/cascade-elites-forge/` (48 files: 47 hashed + SHA256SUMS)
- Commit subject: `Add CascadeElites MAP-Elites and 4-stage cascade search engine with Lean proofs`
- Author/committer: shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By trailer

## Verification log (all passed)
- Source baseline before copy: `sha256sum -c SHA256SUMS` 47/47 OK
- `scripts/check_index.py`: exit 0, 37 records and 18 notes indexed (row added with status `pilot`)
- Hygiene grep (sprint_dec|local50|LOCAL50|LPI-|EXP-Q|SOP-|CS-|Track S|/home/|.html|Co-Authored-By): 0 matches
- `verify_apros_gate.py --dupes --strict` on all 4 .md files in the deliverable: 0 failures, 0 warnings each
- No `__pycache__`, `.o`, `.lake/`, or ELF binaries; only `reproduce.sh` carries the exec bit
- `git archive HEAD:experiments/cascade-elites-forge` extracted and `sha256sum -c SHA256SUMS`: exit 0, 47/47 OK
- PR body `/tmp/pr88_body.md`: gate 0 failures, 0 warnings; footer line present exactly once
- Live PR body re-fetched via `gh pr view 84 --json body`: gate 0 failures, 0 warnings
- CI: all 8 checks pass, including `indexes` (the critical check) on first run

## Teardown
- Removed `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr88_weft_loom_cascade_elites` (chmod -R u+w first)
- Removed `/tmp/pr88_body.md`, `/tmp/pr88_live.md`, `/tmp/pr88_check`
- Source tree re-verified after shipping: `sha256sum -c SHA256SUMS` exit 0, 47/47 OK, untouched (read-only honored)

## Notes
- PR body numbers taken from the deliverable's BENCHMARK.md: -10.73%/-29.40% (3-bit vs chain/random),
  -7.09%/-33.88% (4-bit), circuit -1.65%/-1.53%; 177-addition minimum reached 17x vs 2 (chain) and 4 (random);
  Stage-1 saved 6,128,640 coordinate evaluations; 19 zero-axiom Init-only Lean 4.37.1 theorems.
- Scope limits stated in the body: synthetic matrices only; chain was faster per CPU second; minimum covers only the enumerated family.
