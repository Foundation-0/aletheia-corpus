# Mission: `council-b200-3arch-r2` — Cross-Architecture Blinded R2 Audit of `EXP-B200-FRONTIER-2026-3ARCH` (`studies/nebius_b300_70b/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Receipt Replay ONLY (`$0` GPU, `K-06`):** Do NOT launch Modal/Nebius GPUs or touch local GPU.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude — Cross-Arch vs R1!):**
  - R1 was `hermes` `tencent/hy4` (`P0=0 | P1=5 | P2=9`, `AUDIT_B200_3ARCH_R1.md`). Run R2 via **`commandcode` (`deepseek-v4-pro`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/b200_3arch_r2_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Verify `0` secrets, `0` host paths, `WEIGHTS=0`, `PYCACHE=0`, `ACTIVE_CONTAINERS=0`, `SHA256SUMS 5/5 OK`.
   - `3x -I -B` bit-identical (`9/9` tests, `3/3` `--cpu-selftest`, `0` bare `assert`s).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`122/122` `100%` def/`--guards`, `152/152` w/ `_require_close`).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/nebius_b300_70b --safety-scan --include-host-hygiene` (exit 0).
2. **Adversarial R2 Closure Verification (External CLI `commandcode/deepseek-v4-pro`):**
   - Explicitly verify ALL `5/5 P1` (`0` hardcoded `True` gates, honest `PARTIAL_ARCHITECTURE_DEPENDENT`, `Nemotron` `+0.02823` BF16 drift, `U_64` vs fake-quant & `quantized_subset_bpw`, `Ministral` `r5_shuffled +0.0071`, `33.523 GiB/46C` + `0x4 SwPowerCap` + `L12/L13`) and ALL `9/9 P2` closures, AND hunt for any new P0/P1 issues!
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_B200_3ARCH_R2.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
