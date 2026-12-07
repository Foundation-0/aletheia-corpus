# Brief: council-gdm-pr

Role: Blinded multi-arch external-CLI council router (`SOP-11` / `SOP-23`) running adversarial pre-submit verification on our staged `google-deepmind/formal-papers` verifier fix patch + `apros` PR & hygiene issue drafts under `$HOME/Projects/expedition/scratch/upstream_prs_gdm/` (`$0` push/submit).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot `$HOME/Projects/expedition/scratch/upstream_prs_gdm/` (`formal-papers-verifier.patch`, `GDM_FORMAL_PAPERS_PR_DRAFT.md`, `GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md`) + `$HOME/Projects/expedition/scratch/GDM_FORMAL_PR_STAGE_RECEIPT.md` into `$HOME/.cache/aletheia-snaps/gdm_pr_audit/` (remove snapshot cleanly after verdict).

## Audit Scope (Adversarial Third-Party Formal-Verifier PR Gate)
Have 2 independent external CLI auditors verify:
1. **Verifier Soundness & Zero False Positives (`formal-papers-verifier.patch`, `8f +720/-73`):**
   - Check `#sr_verify_against` `Nat -> Prop` fix
   - Check `#sr_check_nonvacuous` / `#sr_witness` / `#sr_check_idiomatic` `1=2` & `MyEq` `whnfD`-skip fix
   - Check `cso` multi-attr / `attribute[...]` / nested-bracket fix (`0/1,625` corpus FPs!)
   - Check `pre_commit` `PaperLib/Meta/` parity fix
   - Hunt adversarially for ANY remaining bypasses, false positives on legitimate Lean 4 theorems, or regressions vs their `90/90` existing tests!
2. **Hygiene Issue Accuracy (`GDM_FORMAL_PAPERS_HYGIENE_ISSUE_DRAFT.md`):** Verify all 5 claims (`2407.14091` 404, `BoundedExpansion.jsonl` `84,004` vs `84,003`, `toc-v021a009`, `trustLevel:=1024`/no `leanchecker --fresh`, `30` case-colliding pairs cross-referencing `#1`) are factual and concise.
3. **`CONTRIBUTING.md` / CLA / Etiquette / Hygiene (`SOP-23` / `SOP-24`):** Verify `0` internal IDs (`Track *`/`EXP-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx`), `0` host paths, `0` secrets, `0` AI `Co-Authored-By`, authentic concise `apros` tone, and clear Google CLA note for PI sign-off!
4. **Independent Re-Verification:** Re-verify `git apply --check` on the shallow local checkout + `unittest 101/101` + `lake build -j2` / `leanchecker` if fast/clean.
5. **Verdict:** Emit exact `P0 | P1 | P2` counts and explicit verdict (`CLEAR_FOR_PI_SIGNOFF` or `FIX_REQUIRED`).

## Deliverable
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_GDM_FORMAL_PR_R1_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/gdm_pr_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict) + `swarm_wait`.
