# Assignment: Track 2B v5 R3 Final Delta Pre-Spend Audit (Pareto Tier-P1 Panel!)

## Scope & Target
- **Repo:** `$HOME/Projects/expedition/repos/sili-vertical` branch `feat/track2b-v5-adapters @ b2fbfe398534555c36fdc271ea66c707aaddba2d` (`git archive` ONLY — DO NOT switch `repos/sili-vertical` off `main`!)
- **Packer Suite:** `$HOME/Projects/expedition/scratch/track2b_v2/`
- **R3 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/TRACK2B_V5_HOTFIX_R3_RECEIPT.md` (`sha256: 35c0a17a...`)
- **Prior R2 Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R2_DEC05.md` (`2/2 P0 + 5/5 P1 + 8/8 P2` to confirm closed!)

## Hard Rules (`SOP-11`, `H4`, Pareto Model DB, `$0.00` Audit Only!)
1. **ZERO LIVE SPEND (`$0.00`)** — do NOT launch any HF Job!
2. **Pareto Tier-P1 Panel (`H4` 0-Claude):** Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json` (0 Claude `H4`, 0 `opencode-go`, 0 `grok`; clean neutral prompts with ZERO model/vendor/CLI names!).
3. **Single Ephemeral Snapshot:** Stage `git archive b2fbfe39...` + `scratch/track2b_v2/` cleanly into `$HOME/.cache/aletheia-snaps/track2b_v5_r3_audit/`. Verify `P0-1` (HF cache symlink resolve+evict vs local `O_NOFOLLOW`), `P0-2` (preserve `staging_repo` on S2 abort), `P1-1..5` (real HF-tok NLL/KL+full LoRA, Inkling scales, 20 vision/MM strips, Qwen4 PLE `5.44 GB`, CUDA pre-DL guard + FP32 E8), `P2-1..8`, zero regressions. Delete post-verdict (`SNAP_GONE=1`).
4. **Independent Host CPU Checks (`$0`):** Verify `ASan+UBSan`, `make sass-audit` (`26/26 <=48` regs, `LDL/STL=0`), `3x -I` bare determinism, `hf jobs uv run --dry-run RC=0`, `audit-check --strict-ancestors --safety-scan PASS` (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `0` leaks).
5. **Verdict, Report & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R3_DEC05.md` (`audit-check PASS`), append verdict to `verification/AUDIT_LOG.md`.
   - Verdict: **`CLEAR_FOR_LIVE_SPEND`** ONLY IF `P0 == 0` AND `P1 == 0` across BOTH auditors + host checks; else **`BLOCK_SPEND`**.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `CLEAR_FOR_LIVE_SPEND` or `BLOCK_SPEND`, `P0|P1|P2` per auditor, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
