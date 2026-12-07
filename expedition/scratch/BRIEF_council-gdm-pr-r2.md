# Brief: council-gdm-pr-r2

Role: Blinded multi-arch external-CLI council router (`SOP-11` / `SOP-23`) running Round-2 verification on our staged `google-deepmind/formal-papers` verifier fix patch (`ac77f20fc275691d`) + `apros` PR (`b67ba7330339d22c`) & hygiene issue (`5d2496b4a176bf14`) drafts (`$0` push/submit).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot `$HOME/Projects/expedition/scratch/upstream_prs_gdm/` + `$HOME/Projects/expedition/scratch/GDM_FORMAL_PR_R2_CLOSURE_RECEIPT.md` into `$HOME/.cache/aletheia-snaps/gdm_pr_r2_audit/` (remove snapshot cleanly after verdict).

## Audit Scope
Verify ALL `3/3 P1 + 11/11 P2` closures from `AUDIT_GDM_FORMAL_PR_R1_DEC05.md` (`16dd2a37`) plus fresh adversarial regression check:
1. `P1-1`: `peelSpecBinders` `isNegationArrow` (`P -> False` + `MyFalse`) cleanly passes `valid_neg_arrow` (`rc=0`) while still rejecting vacuous `1=2`/`MyEq`/`Fin 0`/`Empty`/`True=False`/`True↔False` hypotheses!
2. `P1-2`: `_unmask_guillemets` + `_iter_attr_token_matches` catches `@[«implemented_by»]`, `«extern»`, `«csimp»`, `«tactic»`, `«megatheorem»`, `import «Lean»`, `«skipKernelTC»`, `«maxHeartbeats» 0` cleanly with `0` false positives on legitimate guillemets or `Foo.extern`!
3. `P1-3`: `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md` §3 accurately cites live `toc-v021a010/README.md:27-28` (`bfaa4f13b7`, zero dead `toc-v021a009` ref).
4. `P2-1..11` closures, `git apply --check`, Lean `4.36.0` `lake build` + `leanchecker --fresh 4/4`, `3x -I unittest 103/103 OK`, `pre_commit --fast 4/4`, `0` leaks/paths/internal IDs/AI `Co-Authored-By`, Google CLA note preserved.
5. Emit exact `P0 | P1 | P2` counts and explicit verdict (`CLEAR_FOR_PI_SIGNOFF` or `FIX_REQUIRED`).

## Deliverable
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_GDM_FORMAL_PR_R2_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/gdm_pr_r2_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict) + `swarm_wait`.
