# Mission: `council-spec-r5-r2` — Cross-Architecture Blinded R2 Audit of `Foundation-0/wc-spec` Round 05 (`origin/main@b815d13a05b0`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11` / `SOP-11b`, `H4` ZERO Claude — Cross-Arch vs R1!):**
  - R1 was `hermes` `tencent/hy4` (`P0=0 | P1=2 | P2=7`, `AUDIT_WC_SPEC_R05_R1.md`). Run R2 via **`qwen` (`qwen4-max`, `--max-session-turns 44 --max-wall-time 1000`, `<=500L` slices, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot of `Foundation-0/wc-spec` at `b815d13a05b0` under `$HOME/.cache/aletheia-snaps/wc_spec_r05_r2_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Verify `HEAD == b815d13a05b08fdc072fb9857f12bec6892ba3c5`, `DIFF_R14=0`, `PREREG`/`modal_raw` untouched, `WEIGHTS=0`, `PYCACHE=0`.
   - Run `verify.py --live-lean` (`198/198` Lean + `P385` + `leanchecker --fresh RC=0`, `32/32` R5 controls), `3x -I -B` bit-identical (`verify.py`, `test_round5.py`, `score_round5_stage4.py`), R01–R05 `6/6` + `6/6` suites PASS.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`133/133` `100%` kill rate).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <wc-spec-dir> --safety-scan --include-host-hygiene` (exit 0, `r4=2/2`, `--prereg-check PASS`), `sha256sum -c SHA256SUMS`.
2. **Adversarial R2 Closure Verification (External CLI `qwen4-max`):**
   - Explicitly verify ALL R1 closures (`P1-1` non-vacuous `verify.py` + `score_round5_stage4.py` + `modal_raw` strict parity + `32/32` R5; `P1-2` explicit `preregistration_deviations` + `two_container_provenance` + `1,214` removed/banned; `P2-1..7` 4-way split, `G2` `6/6`, CISPO dips, Riccati `54+19=73`, `submission_ft_lean.yaml`, `HOST_PATH_RE`, `eta<=eta_cap`, `r5_selfchecks_local`), AND hunt for ANY newly introduced P0/P1 issues!
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_WC_SPEC_R05_R2.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - If verdict is **`PASS` (`P0=0 | P1=0`)**, post a crisp `[BLINDED PASS]` signpost on `Foundation-0/wc-spec#1` (standalone `gh issue comment 1 --repo Foundation-0/wc-spec --body-file ...`, zero secrets/host paths/internal IDs)!
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256 + issue comment URL if PASS) + `swarm_wait(since=<head>)` in the same final turn!
