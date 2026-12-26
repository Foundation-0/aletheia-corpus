# Receipt: PR #2580 (solved-conjectures) & Foundation-0/verge status
Checked 2026-12-20T07:29Z, read-only GitHub inspection, no writes.

## 1337isnot1337/solved-conjectures PR #2580
- State: OPEN, unmerged. Head 98d3d0584e4b59fb6d0368c3cc1cadd44f364a5b (review/shared-lean-20261218); base main d1f6b6026bf600cc730547dfcf244f7b195c28ce.
- mergeable_state: DIRTY (conflicts vs current main 8877b31fd; author says resolved locally 04:13Z, not pushed). updatedAt 2026-12-20T04:13:31Z.
- CI: prebuild-0/1/2 SUCCESS; prebuild-3 IN_PROGRESS; build, markdown, github-math, verification-emojis, source-select all SUCCESS. No separate final Lean-replay check listed; hosted run 50544696959 must pass per PR body.
- Comments since 2026-12-19T22:00Z (2): 03:16Z re #2652 rank withdrawal (keep 343-entry order); 04:13Z six integration conflicts resolved locally vs main 8877b31fd.
- New Fast JL / Johnson-Lindenstrauss PRs or issues: none found (new open PRs #2660-2668 are Erdős et al.).
- Claim Issue #2664 (Steinke-Zakynthinou CMI sharpening): OPEN, Backlog, updated 2026-12-20T07:06:55Z, no closing PRs.

## Foundation-0/verge
- 15 open PRs. #29 (m3 Lake LEAN_PATH/--use-lake-env/--exclude-paths): OPEN, mergeable_state CLEAN, head 73a9d24b50b6bec036c51cad14c8f3c22818ea7e, CI lean-and-exact-q SUCCESS (run 50592298999). Base feat/m3-motif-scanner = PR #28 head 321bf9846ab76243e0546a38fc20b13abde17fb1.
- 8 open issues: #2, #4, #5, #6, #7, #8, #9, #10.
- "K_after must be positive" raise: verge/lean_motif_scanner.py, _post_process, `require(k_after > 0, "K_after must be positive")` at file line 1492 (PR #28 head). Trigger: zero eligible theorems (all excluded) gives K_after=0; PR #29's test_motif_lake_exclusions.py already catches it. Surgical hardening PR target confirmed.

## Next action
WAIT_CI — prebuild-3 still running and #2580 is dirty vs main; hold Fast JL companion PR until #2580 merges green.
