# Worker Brief: `council-sili-vert-r2` — R2 Delta Blinded Audit & `[BLINDED PASS]` Stamp for `Moissanite-Labs/sili-vertical`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
Follow **The Aletheia Method** (`SOP-11`, `SOP-11b`, `SOP-14`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, `SNAP_GONE=1`).

## Target (R2 Delta vs R1 `534f36e5`)
- Private repo **`Moissanite-Labs/sili-vertical`** (`main @ 4dd53f6ac413b2880140d39513e580219767e35a`, receipt `scratch/SILI_VERTICAL_HOTFIX_R2_RECEIPT.md` `sha256:0c519099`).

## 1. Snapshot & Focused R2 Verification
- Stage clean snapshot under `$HOME/.cache/aletheia-snaps/sili_vertical_r2_audit/` (`PYTHONDONTWRITEBYTECODE=1`, delete + `rmdir` post-verdict `SNAP_GONE=1`).
- Independently verify closures of R1 `P1-1..5` (MXFP8 `0xFF->SV_ERR_NAN_SCALE`, NVFP4 `val/sc` `0 B` diff, `k_nvfp4_pack_dev` `width=16` masks on odd blocks, manifest/MoE bounds, Center-2 live thermal pacing) & `14/14` `P2`s, ASan+UBSan (`stderr == ""`), `18/18` `sm_86` `<=48` regs `0` spill, Lean `17/17 []`, `3x -I` (`30` `R5`), `23/23` `audit-check PASS`.
- Run blinded 2-arch non-Claude panel via `scripts/ext_worker_run.py` (clean prompts, 0 model/vendor/tier/CLI names):
  1. `qwen` CLI (`qwen4-max`) (`--max-session-turns 32 --max-wall-time 900`)
  2. `vibe` CLI (`mistral-large-4-0`) (`--thinking low --enabled-tools read_file --max-turns 30 --time-limit 360`, parallel `read_file`-only)
- Save report `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_VERTICAL_R2_DEC05.md` + critiques `scratch/BLIND_AUDIT_SILI_VERTICAL_R2_CRITIQUES.md` (`aletheia audit-check PASS`).
- **IF `0 P0 | 0 P1` (`PASS`):** Post `[BLINDED PASS]` comment on `Moissanite-Labs/sili-vertical#1` (keep repo **private** until PI approves opening public!).
- Delete snapshot (`SNAP_GONE=1`), update `verification/AUDIT_LOG.md`, and final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `P0|P1|P2`, `#1` comment URL, report SHA) + `swarm_wait`.
