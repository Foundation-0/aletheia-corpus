# HR3519 Ship and Upstream Receipt

Date: 30 December 2026. Task: VIBE-FLASH-HR3519-SHIP. Status: **complete**.

## Live URLs

| Item | URL |
|---|---|
| math0 PR | https://github.com/Foundation-0/math0/pull/514 |
| math0 PR branch commit | `0a58096492a5f303c17a8a7a744bff1446c8490f` (`feat/hr3519-all-ranks-gap3`, base `main`) |
| math0 tracker comment (#54) | https://github.com/Foundation-0/math0/issues/54#issuecomment-8235223513 |
| solved-conjectures #3519 comment | https://github.com/1337isnot1337/solved-conjectures/issues/3519#issuecomment-8235231030 |
| solved-conjectures #3519 status | open; comment posted; no PR opened there (policy note below) |

Bundle location in the PR: `studies/hr3519-all-ranks/` (11 files: 9 release files renamed/scrubbed + `README.md` + `SHA256SUMS` covering 10 files).

## Step 1: staged bundle and audit polish

Staged at `$HOME/.cache/pr_stage/hr3519_bundle/`. `ASTRA57_HR3519_REPORT.md` renamed to `HR3519_ALL_RANKS_REPORT.md`; all references updated in `verify_hr3519.py` (PINS), `independent_recheck.py` (expected list), `run_r4.py` (MEMBERS) and `SHA256SUMS`.

Non-blocking audit edits applied (from `hr3519_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md` section 3):

- NB1 (S1): secant reworded to the interval $[\binom{x-1}{w},\binom{x}{w}]$; explicit "$a=0$ implies $|\mathcal F|=1$" edge case added.
- NB2 (S2): the external-material paragraph moved out of Section 2 into a clearly marked "Appendix A. Commentary on external material", retitled "Commentary on the supplied triple argument".
- NB5 (Result, S4, S9): references to the cached gap-two proof and to Huang-Rao contents marked as external citations the proof does not depend on; duplicate `#3494` tokens and the duplicated arXiv URL removed (required for the `--dupes` gate).
- NB6 (S9): sentence added that for $n\ge2k+3$ the main theorem applies directly to strict-majority cores.
- NB8 (S10 + code): `mutate_hr3519.py` and `run_r4.py` now use `tempfile.TemporaryDirectory()` in the system temp directory; report run instructions updated. Zero weakening verified: full mutation suite still kills 59/59 for both verifiers and R4 still passes 9/9, including from a chmod read-only copy of the bundle.
- NB9 (S3): slope monotonicity in $i$ stated explicitly ("nondecreasing in $i$ and at most $l/2$").

Additional gate-driven edits (apros `--dupes --strict` requires 0 failures on every public text): em dashes removed from the $n_0(k)$ table and from `PRIOR_ART_HR3519.md`; "OpenAI Codex" scrubbed from `PRIOR_ART_HR3519.md` (now "Cinna Davis and an automated assistant"); line-initial "Here is/Here are" openers reworded (A4 action-frame rule); two ordinary uses of the word "audit" reworded.

Hash re-pinning (required because both verifiers pin SHA-256 digests of every release file): `verify_hr3519.py` PINS updated for the renamed report, `PRIOR_ART_HR3519.md`, `mutate_hr3519.py`, `run_r4.py`, plus a new `README.md` pin; `independent_recheck.py` expected-file list updated (10 files) and its auxiliary-integrity digest recomputed (`bb714217...`); `SHA256SUMS` regenerated over 10 files in sorted order. `claims.json`, `CLAIMS_SPEC.md` and `R4.json` are byte-unchanged (digests `0c0e8f73...`, `4a0aebc6...`, `86c77eba...`); `run_r4.py --record` in a throwaway copy reproduced `R4.json` byte-identically.

## Step 1 verification receipts (staged bundle)

- `sha256sum -c SHA256SUMS`: 10/10 OK.
- `python3 -I -B verify_hr3519.py`: `PASS HR3519 | thresholds 4 8 11 13 | 594 ranks 5..598 | 6 log bounds | witnesses 3 4 5 7 | sweeps 3964 8532`, exit 0, empty stderr.
- `python3 -I -B independent_recheck.py`: identical PASS line, exit 0, empty stderr.
- `python3 -I -B mutate_hr3519.py`: `verify_hr3519.py killed 59 survivors 0 crashes 0`; `independent_recheck.py killed 59 survivors 0 crashes 0`; exit 0.
- `python3 -I -B run_r4.py`: `R4 PASS | 9/9 paired | 18/18 processes | read-only | identical stdout | no stderr`, exit 0, matches `R4.json`.
- Read-only-directory test (NB8): from a `chmod -R a-w` copy, `run_r4.py` exit 0 and full `mutate_hr3519.py` 59/59 x2 exit 0.
- Leak scan over all 11 files: 0 matches for em dashes, spaced en dashes, spaced double hyphens, internal IDs (ASTRA/OPUS/LPI-/SOP-/CS-/EXP-/KG-/AUDIT-), host paths, vendor/model/CLI names, and @-mentions.
- apros gate `verify_apros_gate.py --dupes --strict` on `README.md`, `HR3519_ALL_RANKS_REPORT.md`, `CLAIMS_SPEC.md`, `PRIOR_ART_HR3519.md`, `claims.json`, `R4.json`: **0 failures** (52 warnings, all A8 paragraph-length, which the gate classes as warnings only; the mathematical report is intentionally dense). `.py` files are outside the gate's supported extensions and were covered by the manual leak scan above.

## Step 2: Ship 1 (Foundation-0/math0)

- Cloned to `$HOME/.cache/pr_stage/hr3519_math0` (default branch `main`), branch `feat/hr3519-all-ranks-gap3`, bundle placed at `studies/hr3519-all-ranks/`, commit `0a58096492a5f303c17a8a7a744bff1446c8490f`, pushed, PR #514 opened.
- PR body staged at `/tmp/hr3519_pr_body.md`: gate 0 failures, 0 warnings; posted via `--body-file`; live re-fetch (`gh pr view 514 --json body`) re-gated: **0 failures, 0 warnings**.
- Fresh-clone verification in `$HOME/.cache/pr_stage/hr3519_math0_fresh` (branch clone of the pushed PR head): manifest 10/10 OK; both verifiers PASS with identical output; `run_r4.py` 9/9 exit 0; `mutate_hr3519.py` 59/59 x2, 0 survivors, 0 crashes, exit 0.
- Tracker comment on math0#54 posted (issuecomment-8235223513); staged gate 0/0; live re-fetch via `gh api` re-gated: **0 failures, 0 warnings**.
- Both clones deleted after verification.

## Step 3: Ship 2 (1337isnot1337/solved-conjectures#3519)

- Prior-art check: issue #3519 open with 0 comments at posting time; open-PR search for Huang-Rao / intersecting-degree / gap work returned 0 hits; no competing all-ranks proof found on the issue or in open PRs.
- Repo policy (from `AGENTS.md`, no CONTRIBUTING.md exists): solutions are claimed in the existing issue thread; `main` accepts only final, independently reviewed, consolidated packages with landing page and index entries; working material belongs on `research` via short-lived `review/<topic>` PRs, at most one open PR per campaign. Issue #3494 followed the pattern: candidate announced by issue comment, then published via PR after review.
- Action taken: solution comment posted on #3519 (issuecomment-8235231030) linking the live math0 PR #514, stating the theorem, proof architecture, the $k\le598$ / $b\ge600$ certificate boundary, the dual zero-float verification, sharpness examples, and the honest N1_provisional / human-referee-pending status. **No PR was opened to solved-conjectures**: their policy routes publication to `main` through their own independent review as a consolidated package, which is their maintainers' call, not ours.
- Staged comment gate: 0 failures, 0 warnings. Live re-fetch via `gh api` re-gated: **0 failures, 0 warnings** (byte-identical apart from GitHub's trailing newline).

## Deviations and notes

- The usual agent co-author trailer was omitted from the git commit message because the task's zero-leak rule bans vendor/CLI names in anything public and commit messages are public on GitHub.
- All GitHub PR body and issue comments end with the required footer line "Posted via an automated research workflow on behalf of ahrazzle."
- Environment for all runs: `WEIGHTS=0`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`; clones only under `$HOME/.cache/pr_stage/`; no clones in `/tmp`.
- Remaining local artifacts: staged bundle at `$HOME/.cache/pr_stage/hr3519_bundle/`; staged/live comment texts and logs in `/tmp/hr3519_*` (local scratch only, not clones).
