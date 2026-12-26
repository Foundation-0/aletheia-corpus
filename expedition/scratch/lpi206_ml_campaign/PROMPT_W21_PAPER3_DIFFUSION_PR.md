You are opening a clean pull request on `Moissanite-Labs/diffusion` to commit **Paper 3 v1** (*Every Denoiser Is a Scan Cycle: Synchronous Control, Fluid Relaminarisation and Bare-Metal Diffusion*) as a repository v1 preprint (AlphaXiv publication is intentionally held until v2 incorporates ongoing follow-up results).

### Source Files (Read-Only Staging Directory)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/`
Inspect the staged files there (`paper.md`, `paper.tex`, `paper.pdf`, `cover.jpg`, `fig*.svg` or `figures/*.svg`, `ALPHAXIV_PAPER3_META.json`).

### Exact Tasks
1. Clone `https://github.com/Moissanite-Labs/diffusion.git` into `[REDACTED_SECRET:unix_home_path]/Projects/diffusion-paper-v1` (off `main`, zero overlap with open PR #2 or PR #3 — check `gh pr view 2 --json files` and `gh pr view 3 --json files` on `Moissanite-Labs/diffusion` to guarantee 0 overlapping paths!).
2. Create branch `docs/paper-v1-dssc-diffusion` from `origin/main`.
3. Stage Paper 3 v1 cleanly under `paper/v1/`:
   - `paper/v1/paper.md`
   - `paper/v1/paper.tex`
   - `paper/v1/paper.pdf`
   - `paper/v1/cover.jpg` (if present)
   - `paper/v1/figures/` (all referenced SVG figures, ensuring relative paths in `paper.md` and `paper.tex` resolve cleanly inside `paper/v1/`!)
   - `paper/v1/SHA256SUMS` (generated with `sha256sum` over relative paths inside `paper/v1/`, verified with `sha256sum -c SHA256SUMS`)
   - `paper/README.md` explaining clearly that `v1` is the repository preprint of *Every Denoiser Is a Scan Cycle: Synchronous Control, Fluid Relaminarisation and Bare-Metal Diffusion*, linking to the PDF/markdown/TeX and noting that public AlphaXiv publication is held for `v2` as ongoing follow-up experiments complete.
   - Do NOT commit `TITLE_OPTIONS.md`, `ALPHAXIV_PAPER3_META.json`, or any scratch/audit receipts.
4. **Hygiene & `apros` Gate (MANDATORY):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
   - ZERO em dashes (`—`) in `paper/README.md`, PR title, PR body, and tracker comment!
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `W19`/`W20`/`W21`), ZERO `/home/` paths, ZERO secrets, `WEIGHTS=0`.
   - Verify all markdown files and PR body/comment with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <files>` (`rc=0`).
   - Verify `sha256sum -c SHA256SUMS` inside `paper/v1/` exits `0`.
5. **Commit, Push & Open PR:**
   - Set git author/committer:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   - Push `docs/paper-v1-dssc-diffusion` to `origin` (`Moissanite-Labs/diffusion`).
   - Open PR on `Moissanite-Labs/diffusion` against `main` via `gh pr create --repo Moissanite-Labs/diffusion ...` (clean title & body checked with `verify_apros_gate.py --dupes`).
   - Post a concise `apros`-checked note on Breakthrough Tracker `Moissanite-Labs/diffusion#1` linking the new Paper v1 PR.

### Output Report
Write a concise report (`<= 45` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_DIFFUSION_PAPER_V1_PR.md`
containing: PR URL, branch name, commit SHA, exact file inventory & `SHA256SUMS` check result, `verify_apros_gate.py` result, `0`-overlap confirmation vs PR #2/#3, and Issue #1 comment URL.
