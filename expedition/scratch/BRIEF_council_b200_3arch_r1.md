# Mission: `council-b200-3arch-r1` — Blinded External R1 Audit of `EXP-B200-FRONTIER-2026-3ARCH` (`studies/nebius_b300_70b/` or `studies/b200_72b_siliquant_tomo/` — check `NEBIUS_B300_70B_REPORT.md`!)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Replay ONLY (`K-06`):** Do NOT launch Modal/Nebius GPUs or touch local GPU — verify deterministically against the saved B200 receipts & analysis scripts!
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`hermes` (`tencent/hy4`, `--safe-mode -t ""`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/b200_3arch_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Locate exact study directory referenced in `$HOME/Projects/expedition/verification/reports/NEBIUS_B300_70B_REPORT.md` (`STAGE1_VERDICT.json` `33c2808a...`).
   - Verify `0` secrets, `0` host paths, `WEIGHTS=0`, `PYCACHE=0`, `ACTIVE_CONTAINERS=0`.
   - Run `3x -I -B` bit-identical offline verification over saved B200 JSON receipts (`11/11` R5 controls, `0` bare `assert`s).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` on local verification/oracle scripts (report exact kill rate).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <study_dir> --safety-scan --include-host-hygiene` (exit 0, `SHA256SUMS` match).
2. **External CLI (`hermes` `tencent/hy4`) Adversarial Critique:**
   - Aggressively verify:
     - **A0 Functional Invariance & New Symmetries/Obstructions:** `gpt-oss` `GL(64)` surviving live attention sinks + router Pre-LN (`1.51e-14`) vs clamped+1 SwiGLU obstruction (`1.050`); `Nemotron-3.5` Mamba-2 Pre+Post (`5.55e-16`), **new `ReLU^2` degree-2 gauge (`W_down D^{-2}`, `2.22e-16`)**, Attn `GL(128)` (`4.44e-16`), vs SSM obstruction (`0.876`); `Ministral-3` (`4.44e-16`).
     - **A1/A2 E2E NLL Parity:** Exact recomputation from saved raw B200 receipts of `-54.9%/-71.2%` (`gpt-oss-20b`), `-50.4%/-62.3%` (`Nemotron-3.5-30B`), honest `Ministral-3` regression (`+0.032 vs +0.021`), `SIH-Col +34.62 dB net` (`L2_down`), and `78/78 + 3/3` R5 fail-closed!
     - **A3 NVML & Arm B (`116` layers):** Exact telemetry parity (`32.8k/26.6k/17.6k tok/s`, `44.4/43.4/27.4 tok/J`, `PR`/`BBP`/`eta`/`kurt`) and spend parity (`$0.9313` B200, `~$1.48` total, `$0.00` Nebius).
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_B200_3ARCH_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
