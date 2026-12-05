# Assignment: SiliGoedel-V3 R4 Final Delta Audit (Pareto Tier-P1) & Live `[BLINDED PASS]` Stamp

## Target Live Release
- **HF Repo:** `https://huggingface.co/ahrazzle/SiliGoedel-V3 @ 2df1ddff2c4f955a7252624cb55b700329824c7b` (`[PRE-AUDIT / LIVE-PREVIEW]`)
- **Staging Dir:** `$HOME/hf-releases/SiliGoedel-V3`
- **R4 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/SILIGOEDEL_HOTFIX_R4_RECEIPT.md` (`sha256: 26803617...`)
- **Prior R3 Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_SILIGOEDEL_V3_R3_DEC05.md` (`2/2 P1 + 5/5 P2` to confirm closed; R3 already `0` P0!).

## Hard Rules (`SOP-11b`, `SOP-13`, `SOP-24`, `H4`, Pareto Model DB)
1. **Pareto Tier-P1 Panel (`H4` 0-Claude):** Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json` (0 Claude `H4`, 0 `opencode-go`, 0 `grok`; clean neutral prompts with ZERO model/vendor/CLI names!).
2. **Single Ephemeral Non-Weight Snapshot:** Stage ONLY non-weight files from `$HOME/hf-releases/SiliGoedel-V3` into `$HOME/.cache/aletheia-snaps/siligoedel_r4_audit/`. Verify `P1-1` (narrow `.cache/huggingface/` allowlist vs `.evil`/`.cache/evil`/symlinks), `P1-2` (`run_audit_lean()` canonical `PURE_INIT_LEAN_PROMPTS` anchoring across all 4 arms), `P2-1..5`, zero regressions. Delete post-verdict (`SNAP_GONE=1`).
3. **Host CPU Checks (`$0`, NO GPU weight load!):** Verify `3x -I` (`verify`, `selftest 49/49`, `audit-lean 4/6->2/6->3/6`), `publish_hf_artifact.sh 9/9 PASS`, `audit-check --safety-scan --include-host-hygiene PASS` (skip raw `tokenizer.json`/`vocab.json`), and `17/17` live HF parity.
4. **Conditional Live `[BLINDED PASS]` Stamp (`SOP-11b`):**
   - **IF `P0 == 0` AND `P1 == 0` ACROSS BOTH AUDITORS + HOST CHECKS:** Flip status banner in `$HOME/hf-releases/SiliGoedel-V3/README.md` from `[PRE-AUDIT / LIVE-PREVIEW]` to **`[BLINDED PASS]`** (preserving `apros` prose & 0 internal IDs), resync `SHA256SUMS`, push updated `README.md` + `SHA256SUMS` to `ahrazzle/SiliGoedel-V3` via `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, and verify `17/17` live HF parity + new commit SHA!
5. **Report & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_SILIGOEDEL_V3_R4_DEC05.md` (`audit-check PASS`), append verdict to `verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `PASS` or `HOLD`, `P0|P1|P2` per auditor, live HF commit SHA, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
