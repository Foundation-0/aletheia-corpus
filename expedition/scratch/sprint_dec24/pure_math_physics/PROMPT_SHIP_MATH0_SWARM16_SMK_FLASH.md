# Fast-Ship PR Task: `Foundation-0/math0` — Exact Cyclotomic Clearing Denominator, Trace-Class Depth & Shtuka-KdV-Motives Relational Study
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_shtuka_kdv_motives_emb`
Target repo: `Foundation-0/math0` (public org repo — fast-ship directly!).
Target folder: `studies/shtuka-kdv-cyclotomic-clearing-denominator/`
Branch: `studies/shtuka-kdv-cyclotomic-clearing-denominator`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Read `SWARM_SMK_RELATIONAL_RECEIPT.md` and `RELATIONAL_SMK_SPEC.md` in the source directory to get exact theorem statements, verified counts, and `NO_FORCED_LINK` boundaries.
3. Fresh-clone `https://github.com/Foundation-0/math0.git` to `/tmp/ship_math0_swarm16_smk` (depth 1). Create branch `studies/shtuka-kdv-cyclotomic-clearing-denominator` from `main`.
4. Copy ALL sealed code + docs from `SHA256SUMS.txt` into `studies/shtuka-kdv-cyclotomic-clearing-denominator/` with clean public filenames (strip `SWARM_` and `SOP27_` prefixes!):
   - `RELATIONAL_SMK_SPEC.md`
   - `SMK_ADVERSARIAL_AUDIT.md`
   - `SOP27_WHY_PEEL_SMK_BRAID.md` -> `RECURSIVE_WHY_PEEL_SMK_BRAID.md`
   - `SOP27_WHY_PEEL_SMK_RELATIONAL.md` -> `RECURSIVE_WHY_PEEL_SMK_RELATIONAL.md`
   - `SWARM_SMK_RELATIONAL_REPORT.md` -> `SMK_RELATIONAL_REPORT.md`
   - `smk_relational_engine.py`, `trace_class_depth.py`, `verify_cyclotomic_depth.py`, `verify_smk_independent.py`
   - Check `replay_smk.py` and `SWARM_SMK_RELATIONAL_RECEIPT.md`: if `replay_smk.py` references old filenames or source paths, update its filename table cleanly (or verify it passes 100% standalone inside the staged folder!). Omit `SWARM_SMK_RELATIONAL_RECEIPT.md` if redundant with `README.md` (or rename cleanly to `SMK_VERIFICATION_RECEIPT.md` and update any internal references).
5. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact findings: exact cyclotomic clearing denominator `D = min{d >= 1 : m | 24 j d^2}`, exact local denominator ideal exponent `delta = n/2 - 1/(p-1) - [n even or p == 1 (mod 4)]/e`, exact verified interpolant/inverse-Gram/Curve-389 bridge counts, explicit `NO_FORCED_LINK` boundaries where fullness or global analytic inputs are absent).
6. Scrub EVERY staged file (`.md` and `.py`) for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names (retain `openai/math` ONLY as upstream provenance for commit `a2bbc6fd` if cited)
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Ensure internal cross-references match the renamed public filenames!
7. Run 3-mode verification on ALL staged executable Python scripts inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm all runs RC=0, byte-identical stdout per script, `0 B` stderr, `PYCACHE=0`).
8. Generate `SHA256SUMS.txt` over all staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
9. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
10. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Foundation-0/math0` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_math0_swarm16_smk`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM16_SMK_PR_RECEIPT.md` with PR URL, commit SHA, stdout SHA-256 digests, and run count!
