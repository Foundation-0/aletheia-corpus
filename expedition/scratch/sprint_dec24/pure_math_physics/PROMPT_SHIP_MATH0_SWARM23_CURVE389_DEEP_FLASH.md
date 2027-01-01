# Fast-Ship PR Task: `Foundation-0/math0` — Arithmetic Tensor Curve Deep Targets (Parts I, V, XII/XIII, XVIII & XX) Exact Finite-Shadow Verification & Falsification Study
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_curve389_deep_targets`
Target repo: `Foundation-0/math0` (public org repo — fast-ship directly!).
Target folder: `studies/curve389-deep-targets-parts-i-v-xii-xviii-xx/`
Branch: `studies/curve389-deep-targets-parts-i-v-xii-xviii-xx`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Read `CURVE389_DEEP_RECEIPT.md` in the source directory to get exact verified check counts, falsified naive hypotheses, stdout SHA-256 digests, and `NO_FORCED_LINK` horizons.
3. Fresh-clone `https://github.com/Foundation-0/math0.git` to `/tmp/ship_math0_curve389_deep` (depth 1). Create branch `studies/curve389-deep-targets-parts-i-v-xii-xviii-xx` from `main`.
4. Copy ALL sealed files from `SHA256SUMS.txt` into `studies/curve389-deep-targets-parts-i-v-xii-xviii-xx/` (renaming `SOP27_` cleanly!):
   - `verify_curve389_xx_xviii.py`
   - `verify_curve389_i_v_xii.py`
   - `verify_curve389_deep_independent.py`
   - `CURVE389_XX_XVIII_EXACT_STUDY.md`
   - `CURVE389_I_V_XII_EXACT_STUDY.md`
   - `SOP27_WHY_PEEL_CURVE389_DEEP.md` -> `RECURSIVE_WHY_PEEL_CURVE389_DEEP.md`
5. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact verified results & independent falsifications across Parts I, V, XII/XIII, XVIII, and XX, exact check counts from the 3 scripts, explicit `NO_FORCED_LINK` boundaries between finite-field/finite-rank shadows and infinite cuspidal L-function / Bloch-Kato / Arakelov claims).
6. Scrub EVERY staged file (`.md` and `.py`) for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths (verify all 3 scripts are 100% standalone portable!)
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names (retain `openai/math` ONLY as upstream provenance for commit `a2bbc6fd`)
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Update internal `.md` references to `SOP27_WHY_PEEL_CURVE389_DEEP.md` -> `RECURSIVE_WHY_PEEL_CURVE389_DEEP.md`.
7. Run 3-mode verification on ALL 3 Python scripts inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm all 9 runs RC=0, byte-identical stdout per script, `0 B` stderr, `PYCACHE=0`).
8. Generate `SHA256SUMS.txt` over all 7 staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
9. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
10. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Foundation-0/math0` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_math0_curve389_deep`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM23_CURVE389_DEEP_PR_RECEIPT.md` with PR URL, commit SHA, all 3 stdout SHA-256 digests, and check counts!
