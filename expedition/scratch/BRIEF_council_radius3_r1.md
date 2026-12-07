# Blinded Pre-Submit Audit (`SOP-23`) — `79jke/radius-three-parity` Fork PR (`Alternating` + 4th Rule `R3 = J^{21}`)

You are `@council-router` (`$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`).
Follow **SOP-11**, **SOP-23** (pre-submit blinded PASS required before `gh pr create` on 3rd-party repo!), **SOP-24** (`apros` voice + zero internal IDs), and **Zero-Waste Pareto Model Selection** (`scripts/select_pareto_model.py`).

## Scope (Read-Only Pre-Staged Snapshot + Fork Commit)
- Pre-staged RO snapshot: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/radius3_pr_r1_audit/` (`MANIFEST.sha256: e5703ee3`)
- Fork branch: `ahrazzle/radius-three-parity @ fix/kernel-alternating-and-fourth-rule` (`8c2661929b5494a979aa2356872c4c956c1ad80b`)
- PR Draft (`apros`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_DRAFT_RADIUS3_PARITY.md` (`2fe8e84c`)
- Build Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/RADIUS3_PR_BUILD_RECEIPT.md` (`3d7490f4`)
- **Do NOT run `gh pr create`!** Audit only; clean up snapshot (`SNAP_GONE=1`) after verdict!

## Mandatory Execution Steps
1. **Pareto Model Selection (Pure Math / Lean 4 — NON-RL domain!):**
   - Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task audit --domain lean` to select 2 distinct Tier-P1 architectures via `scripts/ext_worker_run.py` (fail-closed `rc=2`):
     - **Auditor 1:** `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     - **Auditor 2:** `claude` (`claude-sonnet-5-5`, RO `-p --effort low --output-format stream-json --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`) OR `vibe` (`mistral-large-4-0`, RO `read_file`-only) if Claude quota is low!
   - Remember **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside auditor prompts!
2. **Independent Host Verification (on clean `/tmp/audit_radius3_verify` clone if needed, deleted on exit!):**
   - Verify the snapshot's `MANIFEST.sha256` + diff against `ahrazzle/radius-three-parity @ 8c266192` (`4` files `+905/-3`, `v4.19.0`, `README.md` & `paper/*` untouched).
   - Independently confirm `#print axioms` on EVERY modified/added theorem (`Alternating` + `FourRuleSwitching` + `Theorem.lean` exports): ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `Classical.choice` (only `[propext, Quot.sound]` or `[]`).
   - Run `aletheia audit-check` (`--lean-audit --safety-scan --include-host-hygiene`) on the diff & `PR_DRAFT_RADIUS3_PARITY.md`.
3. **Adversarial Audit Focus (Hunt P0/P1 Bugs, Vacuity, Misstatements & Tone):**
   - **Vacuity / Statement Fidelity:** Do `scheduledFourRuleSolvesParity` and `fourthRuleSolvesParity` prove the EXACT non-vacuous parity-solving specification matching `79jke/radius-three-parity`'s existing `Theorem.lean` definitions (same ring/rule/evolution semantics, no weakened hypothesis, no mismatched boundary condition on `L`, no tautological premise)?
   - **Kernel Soundness & Scope:** Is `Alternating.lean` genuinely `0` `native_decide` with identical theorem types as upstream `main`? Is `erase21` bitmask `0xd3ffd39023a0c390d300e090d0afc390` genuinely radius-3, parity-preserving, with `e_3 = 0`, matching `J^{21}`?
   - **PR Draft (`PR_DRAFT_RADIUS3_PARITY.md`, SOP-24 `apros`):** Verify ZERO internal IDs (`P454`, `SOP-*`, `AUDIT-*`, `KG-*`, `Track *`, `expedition`, `gem-meridian`, host paths `[REDACTED_SECRET:unix_home_path]`), ZERO overclaims or misrepresentation of the author's paper/repo claims, ZERO `LICENSE` nagging, and crisp, respectful Raz-voice prose!
4. **Cleanup & Report (`SOP-11`, `SOP-17`):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/radius3_pr_r1_audit/` (`chmod -R u+w`, `rm -rf`, verify `SNAP_GONE=1`) and any `/tmp/audit_radius3_*` clone (`WORK_CLONE_GONE=1`).
   - Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_RADIUS3_PR_R1_DEC05.md` and append compact entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Classify strictly as **`PASS`** (iff `0 P0 | 0 P1`, ready for `gh pr create`!) or **`FAIL`** (exact P0/P1 list).
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
