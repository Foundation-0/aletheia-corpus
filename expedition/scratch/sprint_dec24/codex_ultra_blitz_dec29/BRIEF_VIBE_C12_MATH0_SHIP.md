# Vibe Flash Extract + Verify + Critique + math0 PR Shipper: Cloud C12 (`BH(19, 15)` Nonexistence CAP & Max-Det Upper Bound)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c12_hadamard_maxdet_conference`
Source Report: `CLOUD_C12_REPORT.md` (32.0 KB)

## Part 1: Local Independent Extraction, Verification & Adversarial Critique
1. Read `CLOUD_C12_REPORT.md` in full and extract ALL verbatim Python verification scripts, certificate tables, and Lean 4.37.1 source code into standalone files in the workspace.
2. **Independent Local 3× R4 Verification**: Re-run BOTH independent implementations / exact verifiers locally under `-I -B`, `-I -O -B`, `-I -B -W error` (`PYTHONDONTWRITEBYTECODE=1`) to confirm the computer-assisted nonexistence proof of Butson Hadamard matrix $BH(19, 15)$ (`500/500` mutation rejections) AND the strictly improved upper bound! Verify every premise (zero skipped cases, zero floating-point rounding gaps).
3. **Independent Local Lean 4.37.1 Verification**: Build and verify the extracted Lean 4.37.1 module via `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe).
4. Write `PINGPONG_CRITIQUE_C12.md` checking prior art for $BH(19, 15)$ (e.g. Lampio–Östergård–Szöllősi / Egan–Flannery / Butson tables) and naming the next open Butson / max-det target for Opus 5.6!

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-c12` (NEVER `/tmp`!). Create branch `feat/butson-bh19-15-nonexistence-maxdet`.
2. Stage ONLY locally verified deliverables into `studies/butson-bh19-15-nonexistence-maxdet/` (exclude `*.log`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_C12.md`, `__pycache__`, `CLOUD_C12_REPORT.md`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `C12`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `verify_apros_gate.py --dupes --strict` (`0` failures).
4. Re-verify Lean (`--pool lean --min-mem-gib 10`) on exact staged bytes, delete `.lake/` and `lake-manifest.json`, generate `SHA256SUMS`, commit, push, open PR on `Foundation-0/math0`, verify live PR `apros 0/0`, delete `$HOME/.cache/pr_stage/math0-c12`, and write `MATH0_C12_PR_RECEIPT.md`.
