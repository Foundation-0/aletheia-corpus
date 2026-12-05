# Assignment: R2 Delta Blinded Pre-Spend Audit (Pareto Tier-P1 Panel!) — Track 2B `.slqw v5` + HF Jobs Runner

## Scope & Target
- **Repo:** `$HOME/Projects/expedition/repos/sili-vertical` branch `feat/track2b-v5-adapters @ 9772c2666c159eb4686de00bfd1ab675a07bede6` (export via `git archive` into ephemeral snapshot ONLY — DO NOT switch `repos/sili-vertical` off `main`!)
- **Packer Suite:** `$HOME/Projects/expedition/scratch/track2b_v2/`
- **R2 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/TRACK2B_V5_HOTFIX_R2_RECEIPT.md` (`sha256: 9397ea19...`)
- **Prior R1 Critiques:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_TRACK2B_V5_R1_CRITIQUES.md` (verify ALL `5/5 P0 + 8/8 P1 + 7/7 P2` are truly CLOSED with ZERO regressions!)

## Hard Rules (`SOP-11`, `H4`, Pareto Quota Efficiency, `profiles/council-router.md`)
1. **ZERO LIVE SPEND (`$0.00`)** — do NOT run `--live-pack` / `--live-eval-lora` / `--live-batch`!
2. **PARETO TIER-P1 PANEL (`H4` 0-Claude, 0 `opencode-go`, 0 `grok`):**
   - Check `$HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py` if present; otherwise select Tier-P1 high-Pareto workhorses via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     - Auditor 1: `hermes` or `commandcode` (off-peak) -> **`deepseek-v4.1-flash-1017`** (or `glm-5.3` on `commandcode` if peak)
     - Auditor 2: `$HOME/.local/bin/vibe` -> **`mistral-large-4-0`** (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash) OR `muse` -> **`wonder-1.0`**.
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external auditor prompts!
3. **Single Ephemeral Snapshot:**
   - Stage `git archive 9772c266...` + `scratch/track2b_v2/` cleanly into `$HOME/.cache/aletheia-snaps/track2b_v5_r2_audit/` (strip `.git`/caches/secrets).
   - Verify specifically ALL 5 P0 + 8 P1 + 7 P2 closures: PEP 723 `hf jobs uv run --detach --format json --`, Hub private staging + cleanup, O(1) streaming shard reader, 5/5 bit-exact vectorized PyTorch packer, real job-ID parsing + cancel, timeout-inclusive hard caps (`Core-8F <= $36`, `Full-10 <= $46`), pinned 40-char SHAs, real dtypes (`I64`/`U8`/`F8_E4M3`), 3-D MoE slicing, `consolidated` dedup, `eos_token_id` list, Stage-2 LoRA+NLL, atomic 2-pass Mamba-2, A3 bounds, `Slqw5ArchiveLoader`, exact `uE5M3` LUT, and `apros` model cards!
   - Delete snapshot completely post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, `SNAP_GONE=1`).
4. **Independent Host CPU Verification (`$0`):**
   - Verify `ASan+UBSan`, `make sass-audit` (`26/26 <=48` regs, `LDL/STL=0`), `3x -I` bare determinism, `hf jobs uv run --dry-run` `RC=0`, `audit-check --safety-scan PASS` (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `0` leaks).
5. **Verdict, Reports & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R2_DEC05.md` and critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_TRACK2B_V5_R2_CRITIQUES.md` (`audit-check PASS`), append verdict to `verification/AUDIT_LOG.md`.
   - Verdict: **`CLEAR_FOR_LIVE_SPEND`** ONLY IF `P0 == 0` AND `P1 == 0` across BOTH auditors + host verification; else **`BLOCK_SPEND`** with exact `P0`/`P1` findings.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `CLEAR_FOR_LIVE_SPEND` or `BLOCK_SPEND`, `P0|P1|P2` per auditor, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
