# CONTINUUM BOUNCE-4 SHIP RECEIPT

Date: 2026-12-30
Target repo: Foundation-0/continuum
Source dir: $HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra20_continuum_bounce4
Stage dir used: $HOME/.cache/pr_stage/continuum_bounce4_ship (deleted after ship, see Cleanup)

## PR #106 (ship target)

- URL: https://github.com/Foundation-0/continuum/pull/106
- Branch: feat/equilibrium-resolution-obstructions
- Previous head: f60f0f240e41fbadd84b51a3a23ee5ad423c047e
- New commit SHA: 277882825fcd1e134c853247ef7ad8d30717d4ad
- Pushed: f60f0f2..2778828 to origin (standalone `git push`, no chained operators)
- Staged path: studies/equilibrium-resolution-obstructions/kerr_newman_phase2_polar/bounce4/
- Files committed (6): BOUNCE4_RESULTS.json, README.md, REPORT.md, SHA256SUMS, solver_bounce4.py, verify_bounce4.py

## Deliverable integrity

- BOUNCE4_RESULTS.json SHA-256 (unmodified, verified before staging and after fresh clone):
  73afc4a14c640cf7c165272a68f01825076b8ed08cd08538068933a495d3d866
- solver_bounce4.py SHA-256: d0903c34fcb8c76b46708792d1ac5b6f033a8aef486ce0b33bc017b1e668e29b
- verify_bounce4.py SHA-256: 783617a8713944af23c79bc6a9c2ec5d1a1264550f3ae6af4f65fb76df21b9f6
- Script hygiene scan: zero /home/<user> paths, zero /tmp paths, zero internal IDs
  (ASTRA-20, LPI-*, SOP-*, Track S*, EXP-*, KG-*, CS-*, AUDIT-*), zero model/vendor/CLI
  names, zero bare `assert` statements in both solver_bounce4.py and verify_bounce4.py.
  (The only `@` characters in solver_bounce4.py are NumPy matmul operators, not mentions.)
- REPORT.md built from ASTRA20_CONTINUUM_BOUNCE4_REPORT.md with: all em/en dashes replaced
  by ASCII hyphens, all /tmp example paths replaced with out/ paths, duplicate #102/#106
  references consolidated to one mention each, internal-artifact reference removed,
  over-long paragraphs split at sentence boundaries. Word-level diff vs source reviewed:
  all 44 changed regions are intended edits; math delimiters balanced (27 display spans,
  306 inline spans, 14 table separator rows, all preserved); no blank line inside any
  display-math span.

## R4 parity (3x) and mutations

Run in stage AND re-run in a fresh clone of the pushed branch:

- `python3 -I -B verify_bounce4.py`: exit 0, empty stderr
- `python3 -I -O -B verify_bounce4.py`: exit 0, empty stderr
- `python3 -I -B -W error verify_bounce4.py`: exit 0, empty stderr
- All three stdout byte-identical (cmp clean)
- stdout SHA-256 (stage and fresh clone identical):
  0081c363bd6265a7329d0f2ed863e8bb6fc86ef9f57465667c8f33d87d0cff72
  (matches the pre-registered expected digest)
- Negative-control mutations: 228 killed, 0 survivors (228/228)

## Fresh-clone verification

- Fresh clone of branch feat/equilibrium-resolution-obstructions at commit 2778828
  into $HOME/.cache/pr_stage/continuum_bounce4_ship/fresh_verify/
- `sha256sum -c SHA256SUMS`: 5 of 5 files OK (BOUNCE4_RESULTS.json, README.md, REPORT.md,
  solver_bounce4.py, verify_bounce4.py)
- 3x R4 parity re-run in the fresh clone: all exit 0, empty stderr, byte-identical
  stdout, SHA-256 0081c363bd6265a7329d0f2ed863e8bb6fc86ef9f57465667c8f33d87d0cff72,
  mutations 228/228 killed

## apros gate verdicts (verify_apros_gate.py --dupes --strict)

- README.md (staged): PASS, 0 failures, 0 warnings
- REPORT.md (staged): PASS, 0 failures, 0 warnings
- pr102_comment.md (staged, pre-post): PASS, 0 failures, 0 warnings
- live_pr102_comment.md (re-fetched via gh api after posting): PASS, 0 failures, 0 warnings
  (live body identical to staged file except a trailing newline added by the API)

## PR #102 (ping-pong reply)

- Comment URL: https://github.com/Foundation-0/continuum/pull/102#issuecomment-8216939044
- Posted via `gh pr comment 102 -R Foundation-0/continuum --body-file pr102_comment.md`
- Content: bounce-4 package location and commit on #106; independent reproduction of the
  (0.9, 0.1, 30) benchmark across T1-T7 (worst 800-vs-1120 grid discrepancy 0.0341%)
  with the self-normalized vs energy-normalized momentum-denominator nuance confirmed;
  the exact axial-peak identity, the vacuum Kasner reflection involution, and the charged
  spherical infinite-peak radius law; the high-spin E_c=100 investigations
  (2-10^-30 / 2-10^-26 / 2-10^-25 reaches, moving numerical barrier, crossings still
  unresolved due to angular-momentum drift, no interpolation across the gap); the E_c=1
  twist-share spin dependence and the five E_c=0.3 fourth-peak crossings (<0.05% grid
  agreement); invitation to cross-check the E_c=0.3 / E_c=1 high-spin runs and
  angular-momentum-conserving remap strategies for E_c=100.
- Ends with: "Posted via an automated research workflow on behalf of ahrazzle."

## Cleanup

- $HOME/.cache/pr_stage/continuum_bounce4_ship/ deleted completely (rm -rf) after the
  fresh-clone verification and comment posting; deletion verified with test -d
  (directory no longer exists). No /tmp paths were used at any point.
