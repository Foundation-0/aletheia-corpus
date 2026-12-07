# Worker Brief: `council-halo-orthtriad-r1` — Pre-Spend Blinded 2-Arch Non-Claude Audit of `wc-spec` & `wc-opti` (`OrthTriad` + `38/38` Lean + `P440`/`P441`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
Follow **The Aletheia Method** (`SOP-11`, `SOP-11b`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, `SNAP_GONE=1`, **NEVER read/print `chabi/*` secrets or touch `wc-showcase#1`**!).

## Targets (Pre-Spend Audit Before Meta Dec-9 & HALO Dec-13 Live Runs)
1. **`Foundation-0/wc-spec`** (`feat/orthtriad-oracle-lock-38thm @ 9e7342ab1472`, `38/38 []` Pure-`Init` Lean `4.36.0` `Oracle-Lock`, `P435 G1..G6`, `P438 C1/C2/C4`).
2. **`Foundation-0/wc-opti`** (`feat/orthtriad-qsi-gate-p441 @ 14613ef65747`, `orthtriad_qsi_gate.py` + `DyadicTwoWayStoppingGate` + `P441` `<=5 ev/s` cascade + explicit `policy_ids` + Meta/Modal dry-run launchers).
3. Launch card `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`sha256:f21f2c28...`).

## 1. Snapshot & Mechanical Verification
- Stage clean read-only snapshot under `$HOME/.cache/aletheia-snaps/halo_orthtriad_r1_audit/` (ZERO `chabi/*` files in snapshot!, `PYTHONDONTWRITEBYTECODE=1`, delete + `rmdir` post-verdict `SNAP_GONE=1`).
- Independently verify:
  - `wc-spec`: `lake build` + `leanchecker --fresh RC=0` + `38/38 []` axioms + `3x -I` + `17/17 R5` + `aletheia audit-check --lean-audit`.
  - `wc-opti`: `3x -I` bit-exact + `25/25 R5` + `11/11 pytest` + `0` floats/`ast.Div`/asserts in exact-`Q` gates + explicit `policy_ids` & `<=5 ev/s` enforcement + Meta `<= $28` IC cap & Modal budget math + `0` secret leaks!

## 2. Blinded 2-Architecture Non-Claude Panel (`H4`: ZERO Claude!)
- Run BOTH external CLIs via `scripts/ext_worker_run.py` (clean prompts — **0 model/vendor/tier/CLI names!**):
  1. **`qwen` CLI (`qwen4-max`)** (`--max-session-turns 36 --max-wall-time 900`, `<=500L` slices)
  2. **`vibe` CLI (`mistral-large-4-0`)** (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
- Focus strictly on finding ANY `P0`/`P1` correctness, Lean soundness/escape, `DyadicTwoWayStoppingGate` statistical/overflow bugs, `<=5 ev/s` rate-limit leaks, secret-handling bugs, or cost-cap overshoots before live spend!

## 3. Report & Verdict
- Write report `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R1_DEC05.md` + critiques `scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R1_CRITIQUES.md` (`aletheia audit-check PASS`).
- Delete snapshot (`SNAP_GONE=1`), update `verification/AUDIT_LOG.md`, and final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `P0|P1|P2`, any blocking `file:line` findings or `CLEAR_FOR_LIVE_SPEND`, report SHA) + `swarm_wait`.
