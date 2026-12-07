# Brief: council-halo-w2-r15

Role: Blinded multi-arch external-CLI council router (`SOP-11`) running Round-15 pre-spend verification on `Foundation-0/wc-opti` `feat/orthtriad-qsi-gate-p441 @ ccf54660570e5cbaf766d8e70516edd8ed7ec053` before pushing private `wc-opti` and launching `<= $8.00` H200 HALO Wave-2 runs (`$0.00` spend).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot the 6 modified files + R14->R15 diff (`e15a43e1..ccf54660`) + `$HOME/Projects/expedition/scratch/HALO_WAVE2_R15_CLOSURE_RECEIPT.md` into `$HOME/.cache/aletheia-snaps/halo_w2_r15_audit/` (remove snapshot cleanly after verdict).

## Audit Scope
Verify ALL `1/1 P0 + 4/4 P1 + 10/10 P2` closures from `AUDIT_HALO_W2_R14_DEC05.md` (`88a73298`) plus fresh adversarial pre-spend check:
1. `P0-1`: Missing `to=user` (`""`) NEVER rewritten to `"[EMPTY_COMPLETION]"` -> `fail_closed_unscored` (`any_orth_flagged=True`); `>=90% to_user_coverage` kill gate enforced BOTH in eval runner (`ERR_TO_USER_COVERAGE_BELOW_MIN`) AND in HF uploader raw-count re-derivation (`test_06` + `5` forgery tests!).
2. `P1-1..4`: `--eval-report-path` + conflict guard (`W2-1..W2-6` + `DS-1..2` `8/8 RC=0`); `flagship1-wave2` emits `Dr. GRPO` (0 `DAPO`); `1x` prompt dedup + SHA-256 rescore cache BEFORE `2x` upweight + `wall_check_fn`; non-overridable upward preset/stage caps (`ERR_PRESET_CAP_EXCEEDED`, `<= $8` Modal cap, `0 mlabs`).
3. `P2-1..10`: T2/T3 augment+filter wired, empty `to=user` uncovered, token-ID+`<eom>`/`<eot>` spoof defense, `--repo-type dataset`, `"White Circle Halo Competition"` card compliance, `HF_HUB_OFFLINE="0"`, `0` internal IDs/host paths/secrets/`halo-private` contamination.
4. Independent verification: `3x -I` HALO suite (`56/56` OK), dry-runs, `audit-check --safety-scan --strict-ancestors`.
5. Emit exact `P0 | P1 | P2` counts and explicit verdict: `CLEAR_FOR_LIVE_SPEND` or `FIX_REQUIRED`.

## Deliverable
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_W2_R15_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/halo_w2_r15_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict) + `swarm_wait`.
