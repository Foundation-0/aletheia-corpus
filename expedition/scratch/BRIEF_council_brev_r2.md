# Mission: `council-brev-r2` — Cross-Architecture Blinded R2 Audit of `EXP-BREV-BLACKWELL-PTX` (`studies/brev_blackwell_ptx/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Receipt Replay ONLY (`$0` Brev, `BREV_INSTANCES=0`, `0` GPU, `K-06`):** Do NOT launch Brev instances or touch local GPU.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude — Cross-Arch vs R1!):**
  - R1 was `qwen/qwen4-max` (`P0=1 | P1=10 | P2=14`, `AUDIT_BREV_BLACKWELL_R1.md`). Run R2 via **`hermes` (`tencent/hy4`, `--safe-mode -t ""`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/brev_blackwell_r2_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Verify `~/.local/bin/brev ls` shows `0` running instances, `0` secrets, `0` host paths, `WEIGHTS=0`, `PYCACHE=0`, `SHA256SUMS 61/61`.
   - `3x -I -B` bit-identical (`--check RC=0`, `10/10` tests, `0` asserts).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`196/196` `100%` def+`--guards require_ok`, `trunc=False`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_blackwell_ptx --safety-scan --include-host-hygiene` (exit 0).
2. **Adversarial R2 Closure Verification (External CLI `hermes` `tencent/hy4`):**
   - Explicitly verify ALL `25/25` R1 closures (`P0-1` stripped unreceipted Triton localization; `P1-1..10` unconditional `G1` + `61/61` SHA + `G3` `ptxas_rc=255` `sm_120a` + `3/3` `quant_benchmarks` + `22B` F32 + `Had16.3`/`Walsh16` + `G7` dead Sinkhorn & `6` B3 regressions + `G2` `3/3` `lean_body_sha256` & ext `holoemit@e0e843e3` + `1024` vs `65k`; `P2-1..14`), AND hunt for any newly introduced P0/P1 issues!
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_BREV_BLACKWELL_R2.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
