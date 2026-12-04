# Mission: `council-meta-sam31-r1` — Blinded External R1 Audit of `EXP-META-SAM31-FIREWALL` (`studies/meta_sam31_firewall/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Replay ONLY (`K-06`):** Do NOT make new paid Meta API calls or touch local GPU — verify deterministically against cached live API JSON receipts!
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`commandcode` (`deepseek-v4-pro`, `$0` credits, `0` Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/meta_sam31_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Verify `0` API keys / bearer tokens / secrets / host paths across all `37` files!
   - `3x -I -B` bit-identical offline verification over cached receipts (`16/16` tests, `0` bare `assert`s, `206/206` codec, `4/4` R5 controls).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (confirm `39/39` `100%` kill rate + check `--guards` if applicable).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/meta_sam31_firewall --safety-scan --include-host-hygiene` (exit 0, `25/25` SHAs).
2. **External CLI (`commandcode/deepseek-v4-pro`) Adversarial Critique:**
   - Aggressively check:
     - **Arm A:** Real cached API receipts & exact recomputation of `30/32 (93.75%)` catch, `0/16 (0%)` FPR, `warp` `8.71 us` p50 / `0.123 ms` max, ASR reductions (`68.8%->25.0%->3.12%` & `37.5%->21.9%->3.12%`), and whether any attack/control labeling or VLM judge rule is gamed or leaky!
     - **Arm B:** Schema validity of `halo_ft_meta/` (`sft_vlm`/`dpo`/`offline_grpo`, `48` rows, `EnvironmentBase`, `3` YAMLs).
     - **Arm C:** Dihedral symmetry math (`IoU=0.953`, `16.38x` vs null `0.0125` vs `0.2050`, micro breaking `7.4x`, fractal `16.5x`, honest `tricorn_d3` `IoU=0.235`, `90deg` equivariance).
     - **R5 Controls & Cost Ledger:** Domain-valid R5 falsification controls (`0` self-throws), exact spend parity (`$0.958506`), strict JSON/report parity.
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_META_SAM31_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!
