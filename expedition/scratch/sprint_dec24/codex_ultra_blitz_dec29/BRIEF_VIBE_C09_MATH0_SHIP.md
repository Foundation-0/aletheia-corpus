# Vibe Flash Extract + Verify + Critique + math0 PR Shipper: Cloud C09 (FMM Wave-2: 300-Addition Circuit & 4^3 Lean Certificate)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c09_fmm_rank_oblique_wave2`
Source Report: `CLOUD_C09_REPORT.md` (30.4 KB)

## Part 1: Local Independent Extraction, Verification & Adversarial Critique
1. Read `CLOUD_C09_REPORT.md` in full and extract ALL verbatim Python verifier scripts, FMM tensor/circuit witness tables, and Lean 4.37.1 source code into clean standalone files in the workspace.
2. **Independent Local 3× R4 Verification**: Run the extracted Python verifier locally under `-I -B`, `-I -O -B`, `-I -B -W error` (`PYTHONDONTWRITEBYTECODE=1`) and confirm byte-identical SHA-256 outputs, exact bilinear identity (`U, V, W`), exact addition/scale counts (including the 300-addition circuit and every improvement over prior benchmarks), and full mutation rejection! (Flag and exclude any claim lacking a self-contained witness — Law 4 honesty!)
3. **Independent Local Lean 4.37.1 Verification**: Build and verify the extracted `4^3` Lean 4.37.1 module via `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe).
4. Write `PINGPONG_CRITIQUE_C09.md` comparing `C09`'s schemes against `Door 72` and `META-04` (`310` adds for `4×4×4`!) and checking whether any scheme is a clean candidate for `dronperminov/FastMatrixMultiplication` or `heht24-cyber/fmm-oblique-records` (note: do NOT open 3rd-party PRs here — document eligibility cleanly).

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-c09` (NEVER `/tmp`!). Create branch `feat/fmm-wave2-circuit-reductions`.
2. Stage ONLY locally verified deliverables into `studies/fmm-wave2-circuit-reductions/` (exclude `*.log`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_C09.md`, `__pycache__`, and `CLOUD_C09_REPORT.md`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `C09`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `verify_apros_gate.py --dupes --strict` (`0` failures).
4. Re-verify Lean (`--pool lean --min-mem-gib 10`) on exact staged bytes, delete `.lake/` and `lake-manifest.json`, generate `SHA256SUMS`, commit, push, open PR on `Foundation-0/math0`, verify live PR `apros 0/0`, delete `$HOME/.cache/pr_stage/math0-c09`, and write `MATH0_C09_PR_RECEIPT.md`.
