# Worker Brief: `council-track3-specs-r2` — R2 Delta Blinded Audit & `[BLINDED PASS]` Stamp for `Foundation-0/aletheia-frontier-specs`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
Follow **The Aletheia Method** (`SOP-11`, `SOP-11b`, `SOP-14`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, `SNAP_GONE=1`).

## Target (R2 Delta vs R1 `812ab85c`)
- Private repo **`Foundation-0/aletheia-frontier-specs`** (`main @ d0c4fb217ea68598c464f6079d3de76248403af8`, receipt `scratch/TRACK3_HOTFIX_R2_RECEIPT.md` `sha256:e0024940`).

## 1. Snapshot & Focused R2 Verification
- Stage clean snapshot under `$HOME/.cache/aletheia-snaps/track3_specs_r2_audit/` (`PYTHONDONTWRITEBYTECODE=1`, delete + `rmdir` post-verdict `SNAP_GONE=1`).
- Verify `spdx_id == "Apache-2.0"`, `38/38 []` Lean `4.36.0` + `4/4` `leanchecker --fresh RC=0`, `3x -I` bit-exact `verify_specs_exact_q.py` (`8/8` photonic rows, `21/21` `R5`), `12/12` R1 `P2` closures, `15/15` `audit-check PASS`.
- Run blinded 2-arch non-Claude panel via `scripts/ext_worker_run.py` (clean prompts, 0 model/vendor/tier/CLI names):
  1. `qwen` CLI (`qwen4-max`) (`--max-session-turns 32 --max-wall-time 900`)
  2. `vibe` CLI (`mistral-large-4-0`) (`--thinking low --enabled-tools read_file --max-turns 30 --time-limit 360`, parallel `read_file`-only)
- Save report `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK3_SPECS_R2_DEC05.md` + critiques `scratch/BLIND_AUDIT_TRACK3_SPECS_R2_CRITIQUES.md` (`aletheia audit-check PASS`).
- **IF `0 P0 | 0 P1` (`PASS`):** Post `[BLINDED PASS]` comment on `Foundation-0/aletheia-frontier-specs#1` (keep repo **private** until PI approves opening public!).
- Delete snapshot (`SNAP_GONE=1`), update `verification/AUDIT_LOG.md`, and final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `P0|P1|P2`, `#1` comment URL, report SHA) + `swarm_wait`.
