# Vibe Flash Extract + Verify + Critique + quotient-lp-bounds PR Shipper: Cloud U5 (21 Exact Spherical Code Improvements)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u5_sphere_packing`
Source Report: `CLOUD_U5_REPORT.md` (40.3 KB)

## Part 1: Local Independent Extraction, Verification & Adversarial Critique
1. Read `CLOUD_U5_REPORT.md` in full and extract ALL verbatim Python exact/certified verification scripts, spherical code coordinate/Gram witnesses, and Lean 4.37.1 source code into clean standalone files in the workspace.
2. **Independent Local 3× R4 Verification**: Run the extracted verifier locally under `-I -B`, `-I -O -B`, `-I -B -W error` (`PYTHONDONTWRITEBYTECODE=1`), confirming byte-identical SHA-256 outputs, exact unit-sphere norms & minimum separation / cosine bounds for EVERY ONE of the 21 improved spherical code entries, and full mutation rejection! (Law 4: explicitly check and flag any entry lacking a self-contained verifiable witness or already matched in Sloane/Cohn-Jiao-Kumar-Torquato tables!)
3. **Independent Local Lean 4.37.1 Verification**: If Lean code is present (or extract/build it), verify via `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe).
4. Write `PINGPONG_CRITIQUE_U5.md` auditing all 21 spherical code entries and recommending the exact next dimension/cardinality targets for Opus 5.6!

## Part 2: Ship Verified PR to `Foundation-0/quotient-lp-bounds`
1. Clone `Foundation-0/quotient-lp-bounds` cleanly into `$HOME/.cache/pr_stage/qlp-u5` (NEVER `/tmp`!). Create branch `feat/spherical-codes-21-exact-constructions`.
2. Stage ONLY locally verified deliverables into `studies/spherical-codes-21-exact-constructions/` (exclude `*.log`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_U5.md`, `__pycache__`, `CLOUD_U5_REPORT.md`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `U5`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `verify_apros_gate.py --dupes --strict` (`0` failures).
4. Re-verify Lean (`--pool lean --min-mem-gib 10`) on exact staged bytes if Lean exists, delete `.lake/` and `lake-manifest.json`, generate `SHA256SUMS`, commit, push, open PR on `Foundation-0/quotient-lp-bounds`, verify live PR `apros 0/0`, delete `$HOME/.cache/pr_stage/qlp-u5`, and write `QUOTIENT_LP_U5_PR_RECEIPT.md`.
