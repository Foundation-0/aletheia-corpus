# Assignment: R2 Delta Blinded Audit (Pareto Tier-P1 Panel!) & Live Stamp — `ahrazzle/SiliGoedel-V3`

## Target Live Release
- **HF Repo:** `https://huggingface.co/ahrazzle/SiliGoedel-V3 @ 055b0f502f71729328b34e51ffe8c8fb21180d6f` (`[PRE-AUDIT / LIVE-PREVIEW]`)
- **Staging Dir:** `$HOME/hf-releases/SiliGoedel-V3`
- **R2 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/SILIGOEDEL_HOTFIX_R2_RECEIPT.md` (`sha256: a620a824...`)
- **Prior R1 Critiques:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIGOEDEL_V3_R1_CRITIQUES.md` (`1/1 P0 + 5/5 P1 + 8/8 P2` to confirm closed!)

## Hard Rules (`SOP-11b`, `SOP-13`, `SOP-24`, `H4`, Pareto Quota Efficiency)
1. **PARETO TIER-P1 PANEL (`H4` 0-Claude, 0 `opencode-go`, 0 `grok`):**
   - Tight R2 delta audit — DO NOT burn heavy Tier-P2 (`deepseek-v4-pro`, `qwen4-max`, `muse-wonder-full-1.0`) unless an ambiguity arises!
   - Use `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (check `scripts/select_pareto_model.py` if already built):
     - Auditor 1: `hermes` or `commandcode` (off-peak) -> **`deepseek-v4.1-flash-1017`** (or `glm-5.3` on `commandcode` if peak)
     - Auditor 2: `$HOME/.local/bin/vibe` -> **`mistral-large-4-0`** (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash) OR `muse` -> **`wonder-1.0`**.
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external auditor prompts!
2. **Single Ephemeral Non-Weight Snapshot:**
   - Copy ONLY non-weight files (NO multi-GB `.slqw`/`.safetensors`!) from `$HOME/hf-releases/SiliGoedel-V3` into `$HOME/.cache/aletheia-snaps/siligoedel_r2_audit/`.
   - Audit specifically ALL `1 P0 + 5 P1 + 8 P2` R1 closures: Lean 4 lexer + decl Prop match + kernel `_aletheia_type_check` + `#print axioms` (`True := trivial` spoof blocked), required/complete `SHA256SUMS`, `../`/symlink/FIFO `O_NOFOLLOW|O_NONBLOCK` + `S_ISREG` + redacted hash, `bench-3pass` non-zero rc on fail, strict JSON/bounds, `README.md:93` accurate attribution + `apros` voice + 0 internal IDs/host paths/secrets!
   - Delete snapshot completely post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, `SNAP_GONE=1`).
3. **Host Verification (`$0` CPU Only — NO GPU weight loads!):**
   - Independently re-verify `3x -I` on `verify_siligoedel_v3.py`, `publish_hf_artifact.sh` `9/9 PASS`, `audit-check --safety-scan --include-host-hygiene` (skipping raw `tokenizer.json`/`vocab.json`), and live HF `17/17` file parity against `055b0f50...`.
4. **Conditional Live `[BLINDED PASS]` Stamp (`SOP-11b`):**
   - **IF `P0 == 0` AND `P1 == 0` ACROSS BOTH AUDITORS + HOST CHECKS:** Flip status banner in `$HOME/hf-releases/SiliGoedel-V3/README.md` from `[PRE-AUDIT / LIVE-PREVIEW]` to **`[BLINDED PASS]`** (preserving `apros` prose & zero internal IDs), resync `SHA256SUMS`, push updated `README.md` + `SHA256SUMS` to `ahrazzle/SiliGoedel-V3` via `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, and verify new live HF commit SHA (`17/17` parity)!
   - **IF `P0 > 0` OR `P1 > 0`:** Keep `[PRE-AUDIT / LIVE-PREVIEW]` and list exact file:line findings!
5. **Report & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_SILIGOEDEL_V3_R2_DEC05.md` and critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIGOEDEL_V3_R2_CRITIQUES.md` (`audit-check PASS`), append verdict to `verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `PASS` or `HOLD`, `P0|P1|P2` per auditor, live HF commit SHA, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
