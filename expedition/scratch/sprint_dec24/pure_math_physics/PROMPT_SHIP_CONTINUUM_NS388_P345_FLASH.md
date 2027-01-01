# Fast-Ship PR Task: `Foundation-0/continuum` — Unforced 3D Navier-Stokes Papers III-V Discrete Operators & Resolution-Cascade Convergence
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_ns388_p345_continuum`
Target repo: `Foundation-0/continuum` (public org repo — fast-ship directly!).
Target folder: `studies/ns388-papers345-and-resolution-cascade-convergence/`
Branch: `studies/ns388-papers345-and-resolution-cascade-convergence`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Fresh-clone `https://github.com/Foundation-0/continuum.git` to `/tmp/ship_continuum_ns388_p345` (depth 1). Create branch `studies/ns388-papers345-and-resolution-cascade-convergence` from `main`.
3. Copy ALL 6 core sealed files into `studies/ns388-papers345-and-resolution-cascade-convergence/` (with clean public names — remove `SOP27_`!):
   - `NS388_PAPERS345_OPERATORS.md`
   - `CONTINUUM_NS388_CONVERGENCE.md`
   - `SOP27_WHY_PEEL_NS388_P345.md` -> `RECURSIVE_WHY_PEEL_NS388_P345.md`
   - `verify_ns388_papers345.py`
   - `verify_continuum_ns388_convergence.py`
   - `verify_ns388_p345_independent.py`
4. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact findings, explicit `NO_FORCED_LINK` boundaries).
5. Scrub EVERY staged file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths (check `.py` files too so they are 100% standalone portable!)
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names (retain `openai/math` ONLY as upstream provenance for commit `a2bbc6fd`)
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
   - Update any `.md` references to `SOP27_WHY_PEEL_NS388_P345.md` -> `RECURSIVE_WHY_PEEL_NS388_P345.md`.
6. Run 3-mode verification on ALL 3 Python scripts inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm all 9 runs RC=0, byte-identical stdout per script, `0 B` stderr, `PYCACHE=0`).
7. Generate `SHA256SUMS.txt` over all 7 staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
8. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
9. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Foundation-0/continuum` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_continuum_ns388_p345`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_CONTINUUM_NS388_P345_PR_RECEIPT.md` with PR URL, commit SHA, all 3 stdout SHA-256 digests, and check counts!
