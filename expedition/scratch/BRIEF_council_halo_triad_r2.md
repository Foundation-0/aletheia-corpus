# Worker Brief: `council-halo-triad-r2` — Final R2 Pre-Spend Blinded Audit of `wc-spec` & `wc-opti` (`CLEAR_FOR_LIVE_SPEND` Gate)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
Follow **The Aletheia Method** (`SOP-11`, `SOP-11b`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, `SNAP_GONE=1`, **0 `chabi/*` reads/copies, `wc-showcase#1` untouched**!).

## Targets (R2 Delta vs R1 `9e7342ab` / `14613ef6`)
1. **`Foundation-0/wc-spec`** (`feat/orthtriad-oracle-lock-38thm @ 0b9d790f97299eee3c55d80b008c1c51f23ff5eb`).
2. **`Foundation-0/wc-opti`** (`feat/orthtriad-qsi-gate-p441 @ ea47ba15439fcd0bccf029617ef66e4ce532055d`).
3. Launch card `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`1a212d5e`) & receipt `scratch/HALO_TRIAD_HOTFIX_R2_RECEIPT.md` (`2dfa679b`).

## 1. Snapshot & Focused R2 Verification
- Stage clean read-only snapshot under `$HOME/.cache/aletheia-snaps/halo_orthtriad_r2_audit/` (**0 `chabi/*` files**, `PYTHONDONTWRITEBYTECODE=1`, delete + `rmdir` post-verdict `SNAP_GONE=1`).
- Independently verify closures of `P0-1` (PDF `#XX`/offset/polyglot/NFKC airlock) + `P1-1..9` + `16/16` `P2`s, Lean `38/38 []` + `4/4` `leanchecker RC=0`, `3x -I`, `27/27` & `44/44` `R5`, `6/6` & `13/13` pytest, `13/13` dry-runs `RC=0`, `audit-check PASS`.
- Run blinded 2-arch non-Claude panel via `scripts/ext_worker_run.py` (clean prompts, 0 model/vendor/tier/CLI names):
  1. `qwen` CLI (`qwen4-max`) (`--max-session-turns 32 --max-wall-time 900`)
  2. `vibe` CLI (`mistral-large-4-0`) (`--thinking low --enabled-tools read_file --max-turns 30 --time-limit 360`, parallel `read_file`-only)
- Write report `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R2_DEC05.md` + critiques `scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R2_CRITIQUES.md` (`aletheia audit-check PASS`).
- Delete snapshot (`SNAP_GONE=1`), update `verification/AUDIT_LOG.md`, and final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `CLEAR_FOR_LIVE_SPEND` vs `BLOCK_LIVE_SPEND`, `P0|P1|P2`, report SHA) + `swarm_wait`.
