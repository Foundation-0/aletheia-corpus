# Assignment: SiliGoedel-V3 R3 Delta Audit (Pareto Tier-P1 Panel!) & Live `[BLINDED PASS]` Stamp

## Target Live Release
- **HF Repo:** `https://huggingface.co/ahrazzle/SiliGoedel-V3 @ 3f691821ab04d02c3017f7481243cec3e6fec815` (`[PRE-AUDIT / LIVE-PREVIEW]`)
- **Staging Dir:** `$HOME/hf-releases/SiliGoedel-V3`
- **R3 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/SILIGOEDEL_HOTFIX_R3_RECEIPT.md` (`sha256: 159cc346...`)
- **Prior R2 Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_SILIGOEDEL_V3_R2_DEC05.md` (`1/1 P0 + 1/1 P1 + 5/5 P2` to confirm closed!)

## Hard Rules (`SOP-11b`, `SOP-13`, `SOP-24`, `H4`, Pareto Model DB)
1. **Pareto Tier-P1 Panel (`H4` 0-Claude):** Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json` to pick the optimal non-Claude 2-arch Tier-P1 panel (0 Claude `H4`, 0 `opencode-go`, 0 `grok`; clean neutral prompts with ZERO model/vendor/CLI names!).
2. **Single Ephemeral Non-Weight Snapshot:** Stage ONLY non-weight files (NO `.slqw`/`.safetensors`!) from `$HOME/hf-releases/SiliGoedel-V3` into `$HOME/.cache/aletheia-snaps/siligoedel_r3_audit/`. Verify `P0-1` (`lean --json` + 128-bit nonce + `f!"`/`+native`/`trace` bans), `P1-1` (`D4`/`E8`/`MXFP8` `shape`-vs-`nbytes` `851/851` + `528 B` archive rejected), `P2-1..5`, `apros` voice + 0 internal IDs/host paths/secrets. Delete post-verdict (`SNAP_GONE=1`).
3. **Host CPU Checks (`$0`, NO GPU weight load!):** Verify `3x -I` (`verify`, `selftest`, `audit-lean` `4/6->2/6->3/6`), `publish_hf_artifact.sh 9/9 PASS`, `audit-check --safety-scan --include-host-hygiene PASS` (skipping raw `tokenizer.json`/`vocab.json`), and `17/17` live HF parity.
4. **Conditional Live `[BLINDED PASS]` Stamp (`SOP-11b`):**
   - **IF `P0 == 0` AND `P1 == 0` ACROSS BOTH AUDITORS + HOST CHECKS:** Flip status banner in `$HOME/hf-releases/SiliGoedel-V3/README.md` from `[PRE-AUDIT / LIVE-PREVIEW]` to **`[BLINDED PASS]`** (preserving `apros` prose & 0 internal IDs), resync `SHA256SUMS`, push updated `README.md` + `SHA256SUMS` to `ahrazzle/SiliGoedel-V3` via `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, and verify `17/17` live HF parity + new commit SHA!
5. **Report & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_SILIGOEDEL_V3_R3_DEC05.md` (`audit-check PASS`), append verdict to `verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `PASS` or `HOLD`, `P0|P1|P2` per auditor, live HF commit SHA, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
