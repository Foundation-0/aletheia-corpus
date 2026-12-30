# Vibe Flash Extract + Verify + Critique + physics0 PR Shipper: Cloud C13 (Nonlinear Fluid PDE Exact-Rational CAPs & Spectral Gaps)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c13_nonlinear_pde_spectral_cap`
Source Report: `CLOUD_C13_REPORT.md` (20.8 KB)

## Part 1: Local Independent Extraction, Verification & Adversarial Critique
1. Read `CLOUD_C13_REPORT.md` in full and extract ALL verbatim Python exact-rational verification scripts, certificate JSON/tables, and Lean 4.37.1 source code into standalone files in the workspace.
2. **Independent Local 3× R4 Verification**: Run the extracted exact-rational verifier locally under `-I -B`, `-I -O -B`, `-I -B -W error` (`PYTHONDONTWRITEBYTECODE=1`) confirming BOTH computer-assisted proofs, byte-identical SHA-256 outputs, and all `179/179` adversarial mutations rejected!
3. **Independent Local Lean 4.37.1 Verification**: Build and verify the extracted Lean 4.37.1 module via `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe).
4. Write `PINGPONG_CRITIQUE_C13.md` evaluating the exact PDE/spectral-gap theorems against `Foundation-0/physics0` and `Foundation-0/continuum` and recommending the exact next Opus 5.6 fluid/spectral CAP strike!

## Part 2: Ship Verified PR to `Foundation-0/physics0`
1. Clone `Foundation-0/physics0` cleanly into `$HOME/.cache/pr_stage/physics0-c13` (NEVER `/tmp`!). Create branch `feat/nonlinear-pde-spectral-cap-exact`.
2. Inspect existing layout in `Foundation-0/physics0` and stage ONLY locally verified deliverables into the matching study path (exclude `*.log`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_C13.md`, `__pycache__`, `CLOUD_C13_REPORT.md`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `C13`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `verify_apros_gate.py --dupes --strict` (`0` failures).
4. Re-verify Lean (`--pool lean --min-mem-gib 10`) on exact staged bytes, delete `.lake/` and `lake-manifest.json`, generate `SHA256SUMS`, commit, push, open PR on `Foundation-0/physics0`, verify live PR `apros 0/0`, delete `$HOME/.cache/pr_stage/physics0-c13`, and write `PHYSICS0_C13_PR_RECEIPT.md`.
