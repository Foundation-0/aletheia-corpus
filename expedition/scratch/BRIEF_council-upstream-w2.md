# Brief: council-upstream-w2

Role: Blinded multi-arch external-CLI council router (`SOP-11` / `SOP-23`) running R2 verification on `HVM2` & `lean-stochastic-thermodynamics` plus R1 verification on Wave-2 patches (`ProbFormer_public` & `nanocast`) before PI sign-off (`$0` push/submit).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot the updated W1 patches/drafts (`HVM2`, `lean-stochastic-thermodynamics`, `RSInfer`, `Kindelia`) + all W2 patches/drafts (`ProbFormer_public`, `nanocast`) + `$HOME/Projects/expedition/scratch/UPSTREAM_PR_W1R2_W2_RECEIPT.md` into `$HOME/.cache/aletheia-snaps/upstream_w2_audit/` (remove snapshot cleanly after verdict).

## Audit Scope
Verify per target:
1. **`HigherOrderCO/HVM2` (`1406e858`):** R1 `P1-1` closed (`io_dl_call NULL` guard prevents `dlsym(NULL)`/`RTLD_DEFAULT`) + `P2-1..5`, clean diff, zero new UB/leaks, `apros` PR draft.
2. **`richardsondx/lean-stochastic-thermodynamics` (`0137a1a7`):** R1 `P1-1` closed (0 stale `TURBound unproved` docs) + `P2-1..4`, `12/12` std axioms, `leanchecker --fresh RC=0`, `apros` PR draft.
3. **`Hleephilip/ProbFormer_public` (`a9e7af3f`):** Verify `Eq.(33)` shift-invariant `Q+K` variance fix (`32.02x -> 0.9975x`), `img_diversify` `self.seed`, `GainCache` leak, lazy init, zero regressions or false math claims, `apros` PR draft.
4. **`udgamlabs/nanocast` (`af682271`):** Verify `5` `assert` -> `ValueError`/`RuntimeError` (`-O` safe), opt-in `sphere_pad_lat`/`diag_bias_init` preserves pretrained checkpoint parity (`default=replicate` untouched!), zero regressions, `apros` PR draft.
5. Hygiene: `0` internal IDs/host paths/secrets across all patches & drafts; emit per-target `P0 | P1 | P2` and `CLEAR_FOR_PI_SIGNOFF` / `FIX_REQUIRED`.

## Deliverable
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_UPSTREAM_PR_W2_R1_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/upstream_w2_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, per-target `P0|P1|P2` & verdicts) + `swarm_wait`.
