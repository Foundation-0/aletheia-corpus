# Vibe Flash Extract + Verify + Critique + math0 PR Shipper: Cloud C11 (`SR(13) >= 180` & 14 Ramsey/Sidon/Zarankiewicz Improvements)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c11_ramsey_zarankiewicz_schur`
Source Report: `CLOUD_C11_REPORT.md` (23.4 KB)

## Part 1: Local Independent Extraction, Verification & Adversarial Critique
1. Read `CLOUD_C11_REPORT.md` in full and extract ALL verbatim Python verifier scripts, witness data/certificates, and Lean 4.37.1 source code into clean standalone files in the workspace.
2. **Independent Local 3× R4 Verification**: Run the extracted Python verifier locally under `-I -B`, `-I -O -B`, `-I -B -W error` (`PYTHONDONTWRITEBYTECODE=1`) and confirm byte-identical SHA-256 outputs, `SR(13) >= 180` (13-color Sidon partition of `179` integers, zero collisions, all mutations rejected), and verify EVERY ONE of the 14 claimed improvements independently! (If any improvement lacks a self-contained witness in `CLOUD_C11_REPORT.md`, explicitly flag it and exclude unverified rows from the PR claims — Law 4 honesty!)
3. **Independent Local Lean 4.37.1 Verification**: Create a minimal pure-`Init` `lakefile.toml` / `lean-toolchain` (`leanprover/lean4:v4.37.1`) and verify via `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe).
4. Write `PINGPONG_CRITIQUE_C11.md` auditing prior-art bounds (confirming `SR(13) >= 180` vs published `175`, and auditing each of the 14 rows), plus naming the exact next ping-pong target (e.g., `SR(14)` or next Zarankiewicz/Ramsey cell for Opus 5.6 / post-reset Astra!).

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-c11` (NEVER `/tmp`!). Create branch `feat/sidon-ramsey-sr13-extremal-witnesses`.
2. Stage ONLY locally verified deliverables into `studies/sidon-ramsey-sr13-extremal-witnesses/` (exclude `*.log`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_C11.md`, `__pycache__`, and `CLOUD_C11_REPORT.md`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `C11`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes --strict <files>` (`0` failures).
4. Re-verify Lean (`--pool lean --min-mem-gib 10`) on the exact staged bytes, delete `.lake/` and `lake-manifest.json`, generate `SHA256SUMS` (`sha256sum -c SHA256SUMS`), commit, push, open PR via `gh pr create --repo Foundation-0/math0`, verify live PR title/body with `verify_apros_gate.py --dupes --strict` (`0` failures), delete `$HOME/.cache/pr_stage/math0-c11`, and write `MATH0_C11_PR_RECEIPT.md`.
