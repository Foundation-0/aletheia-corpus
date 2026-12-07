# Brief: council-upstream-w1

Role: Blinded multi-arch external-CLI council router (`SOP-11` / `SOP-23`) running adversarial pre-submit verification on 4 staged external-repo patches + 5 `apros` PR/issue drafts under `$HOME/Projects/expedition/scratch/upstream_prs_w1/` (`$0` push/submit).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot `$HOME/Projects/expedition/scratch/upstream_prs_w1/` + `$HOME/Projects/expedition/scratch/UPSTREAM_PR_W1_RECEIPT.md` into `$HOME/.cache/aletheia-snaps/upstream_w1_audit/` (remove snapshot cleanly after verdict).

## Audit Scope (Adversarial Third-Party PR/Issue Gate)
Have 2 independent external CLI auditors verify per target:
1. **`HigherOrderCO/HVM2` (`HVM2.patch` + PR draft) & `Kindelia` (`LICENSE` issue draft):** Verify `run.c`/`run.cu` OOB/UAF/`DL_CLOSE` fixes have zero new UB, clean minimal diff, accurate root cause, and authentic `apros` prose (0 internal IDs/host paths/secrets).
2. **`richardsondx/lean-stochastic-thermodynamics` (`lean-stochastic-thermodynamics.patch` + PR draft):** Verify `G8` (`OffDiagFluxData`) & `G1` (`Unicyclic3Rates` TUR) proofs have zero `sorry`/`admit`/custom axioms/vacuous hypotheses, respect repo Lean conventions & MIT license, and match the PR description honestly.
3. **`lamm-mit/ByTheirOwnMaking` (`ByTheirOwnMaking.patch` + PR draft):** Verify `-0:` / `valid_pos==0` empty-guard fix doesn't break valid indexing or downstream callers, clean minimal diff + regression test.
4. **`open-agent-infra/RSInfer` (`RSInfer.patch` + PR draft):** Verify `checks.py` tuple/alias AST bypass fix doesn't cause false positives on legit code, doesn't conflict with open PR `#6`, and has clean regression tests.
5. **Public Hygiene & Etiquette (`SOP-23` / `SOP-24`):** Zero internal IDs (`Track *`/`EXP-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, concise respectful external-contributor tone (`apros`).
6. **Verdict:** Emit per-target `P0 | P1 | P2` counts AND per-target verdict (`CLEAR_FOR_PI_SIGNOFF` or `FIX_REQUIRED`).

## Deliverable
- Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_UPSTREAM_PR_W1_R1_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/upstream_w1_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, per-target `P0|P1|P2` & verdicts) + `swarm_wait`.
