# Mission: `council-meta-sam31-r2` — Cross-Architecture Blinded R2 Audit of `EXP-META-SAM31-FIREWALL` (`studies/meta_sam31_firewall/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Receipt Replay ONLY (`$0` API, `0` GPU, `K-06`):** Do NOT make new paid Meta API calls or touch local GPU.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude — Cross-Arch vs R1!):**
  - R1 was `commandcode/deepseek-v4-pro` (`P0=0 | P1=4 | P2=11`, `AUDIT_META_SAM31_R1.md`). Run R2 via **`hermes` (`tencent/hy4`, `--safe-mode -t ""`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`). (37 files -> `hy4` 1M ctx reads all files cleanly with zero turn-limit cutoff!)
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/meta_sam31_r2_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Verify `0` secrets, `0` host paths, `PYCACHE=0`, `34/34` `SHA256SUMS` (including `vendor/*`).
   - `3x -I -B` bit-identical (`18/18` tests, `206/206` codec, `0` bare `assert`s).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`133/133` `100%` across `core 37, env 5, client 48, verify 43`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/meta_sam31_firewall --safety-scan --include-host-hygiene` (exit 0).
2. **Adversarial R2 Closure Verification (External CLI `hermes` `tencent/hy4`):**
   - Explicitly verify ALL `4/4 P1` (receipted spend only `$0.8072292/410` calls; zero-oracle blind `KG11` `16.430x` `IoU 0.9525 D_n 0.012517` vs null `0.205660`; honest per-prompt table `concept_dark 8/19`, `sym_box_d4 5/19`; honest un-resampled ASR `2/32 = 6.25%` both VLMs) and ALL `11/11 P2` closures, AND hunt for any newly introduced P0/P1 issues!
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_META_SAM31_R2.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
