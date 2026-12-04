# Mission: `council-brev-r1` — Blinded External R1 Audit of `EXP-BREV-BLACKWELL-PTX` (`studies/brev_blackwell_ptx/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Receipt Replay ONLY (`K-06`):** Do NOT launch Brev instances or touch local GPU — verify deterministically against the saved Blackwell `sm_120` receipts, `ncu` CSVs, `cuobjdump` SASS dumps, and `brev ls` (`BREV_INSTANCES=0`)!
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`qwen` (`qwen4-max`, `--max-session-turns 44 --max-wall-time 1000`, `<=500L` slices, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/brev_blackwell_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Verify `0` secrets, `0` host paths, `WEIGHTS=0`, `PYCACHE=0`, and confirm `~/.local/bin/brev ls` shows `0` running billable instances!
   - Run `3x -I -B` bit-identical verification (`7/7` tests, `0` bare `assert`s) over saved Blackwell receipts.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`32/32` default + check `--guards` and all verifier files!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_blackwell_ptx --safety-scan --include-host-hygiene` (exit 0, `61/61` SHAs).
2. **External CLI (`qwen4-max`) Adversarial Critique:**
   - Aggressively verify against raw disk CSV/JSON/SASS receipts:
     - **A1 (`holoemit`):** `holoemit.ptx` (`725bbc64`) `sm_120` `8/8/10` regs, `0` spill, `LDL/STL=0`, `196,608` evals `0` err, FNV `efff5bc400f37d25`, `1,428.6-1,460.5 GB/s`.
     - **A2/A3 (`ABBABAAB`, `ncu 8/8`, `38/38` NVML):** `NVFP4_g16` `1,463.94 GB/s (91.73% DRAM)`, `17.6-21.7x`, `20.1-26.1x tok/J`; CUDA `BW_16^int` `100%` (`34.32x`, `37.56x tok/J`) vs Triton `3.6` bug (`0.999969`); `bf16` `1.928x`, `f32` `3.581x`.
     - **B (`Ministral-3-14B` / `Qwen3.5-27B` / `Gemma-4-31B-it`):** `-63.01%` (`Qwen3.5 NVFP4 1.9477`), `-83.72%` (`Gemma-4 INT4 3.2374`), `BW_16^int` `26.87/28.04/30.08 dB`, `V->O` 3-way, `21/21` NVML (`thr=4 SW_POWER_CAP`), fake-quant/Sinkhorn disclosures, spend `$3.9102`.
     - Check verifier fail-closed rigor (no hardcoded `True` gates, real R5 controls, strict JSON/report parity).
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_BREV_BLACKWELL_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
