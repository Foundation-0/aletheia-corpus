# Vibe Flash Extract + Verify + Critique + math0 PR Shipper: Cloud C17 (Avian Spin-Wave Formation Turns & Deterministic Graph Coprocessor)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c17_avian_sync_graph_coprocessor`
Source Report: `CLOUD_C17_REPORT.md` (32.8 KB)

## Part 1: Local Independent Extraction, Verification & Adversarial Critique
1. Read `CLOUD_C17_REPORT.md` in full and extract ALL verbatim Python verification/benchmark scripts, certificate data, and Lean 4.37.1 source code (8 theorems) into standalone files in the workspace.
2. **Independent Local 3× R4 Verification**: Run the extracted Python verifier locally under `-I -B`, `-I -O -B`, `-I -B -W error` (`PYTHONDONTWRITEBYTECODE=1`) confirming byte-identical SHA-256 outputs and `60/60` mutation rejections!
3. **Independent Local Lean 4.37.1 Verification**: Build and verify the extracted Lean 4.37.1 module via `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe).
4. Write `PINGPONG_CRITIQUE_C17.md` evaluating how the exact avian spin-wave formation-turn law + deterministic graph coprocessor hooks into `META-04` (`576/576` exact graph queries) and `Moissanite-Labs/{kernels,holosphere,weft-loom}`!

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-c17` (NEVER `/tmp`!). Create branch `feat/avian-formation-turns-graph-coprocessor`.
2. Stage ONLY locally verified deliverables into `studies/avian-formation-turns-graph-coprocessor/` (exclude `*.log`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_C17.md`, `__pycache__`, `CLOUD_C17_REPORT.md`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `C17`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `verify_apros_gate.py --dupes --strict` (`0` failures).
4. Re-verify Lean (`--pool lean --min-mem-gib 10`) on exact staged bytes, delete `.lake/` and `lake-manifest.json`, generate `SHA256SUMS`, commit, push, open PR on `Foundation-0/math0`, verify live PR `apros 0/0`, delete `$HOME/.cache/pr_stage/math0-c17`, and write `MATH0_C17_PR_RECEIPT.md`.
