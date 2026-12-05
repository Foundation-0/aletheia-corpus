# Worker Brief: `council-sili-vert-r3` — Final R3 Delta Blinded Audit & `[BLINDED PASS]` Stamp for `Moissanite-Labs/sili-vertical`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
Follow **The Aletheia Method** (`SOP-11`, `SOP-11b`, `SOP-14`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, `SNAP_GONE=1`).

## Target (R3 Delta vs R2 `4dd53f6a`)
- Private repo **`Moissanite-Labs/sili-vertical`** (`main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96`, receipt `scratch/SILI_VERTICAL_HOTFIX_R3_RECEIPT.md` `sha256:457bb25f`).

## 1. Snapshot & Focused R3 Verification
- Stage clean snapshot under `$HOME/.cache/aletheia-snaps/sili_vertical_r3_audit/` (`PYTHONDONTWRITEBYTECODE=1`, delete + `rmdir` post-verdict `SNAP_GONE=1`).
- Independently verify closures of `R2-P1-1..3` (`SV_ERR_NAN_SCALE -17` on all 8 CUDA kernels + `_load_weights`, `SV_ERR_NAN_INPUT -18` Py/C11/CUDA parity, `O_NOFOLLOW` `4 MiB` stream `sha256` archive check) & `R2-P2-1..8`, ASan+UBSan `0 B`, `18/18 sm_86 <=48 regs LDL/STL=0`, Lean `17/17 []` + `leanchecker`, `3x -I` (`40` R5), `23/23 audit-check PASS`.
- Run blinded 2-arch non-Claude panel via `scripts/ext_worker_run.py` (clean prompts, 0 model/vendor/tier/CLI names):
  1. `qwen` CLI (`qwen4-max`) (`--max-session-turns 32 --max-wall-time 900`)
  2. `vibe` CLI (`mistral-large-4-0`) (`--thinking low --enabled-tools read_file --max-turns 30 --time-limit 360`, parallel `read_file`-only)
- Save report `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_VERTICAL_R3_DEC05.md` + critiques `scratch/BLIND_AUDIT_SILI_VERTICAL_R3_CRITIQUES.md` (`aletheia audit-check PASS`).
- **IF `0 P0 | 0 P1` (`PASS`):** Post `[BLINDED PASS]` comment on `Moissanite-Labs/sili-vertical#1` (keep repo **private** until PI approves opening public!).
- Delete snapshot (`SNAP_GONE=1`), update `verification/AUDIT_LOG.md`, and final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `P0|P1|P2`, `#1` comment URL, report SHA) + `swarm_wait`.
