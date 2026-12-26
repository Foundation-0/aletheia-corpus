# Diffusion Paper 3 v1 PR report

- PR: https://github.com/Moissanite-Labs/diffusion/pull/4 (open, base `main`)
- Branch: `docs/paper-v1-dssc-diffusion`
- Commit: `3b6086b3dfe29c2a64e813e7b52dbafb6b9320e3`
- Tracker comment: https://github.com/Moissanite-Labs/diffusion/issues/1#issuecomment-7903672590
- AlphaXiv publication held for v2 pending follow-up experiments.

## Exact file inventory (11 additions)

- `paper/README.md`
- `paper/v1/SHA256SUMS`
- `paper/v1/cover.jpg`
- `paper/v1/figures/fig_01_dssc_scan_cycle.svg`
- `paper/v1/figures/fig_02_relaminarization_4ops.svg`
- `paper/v1/figures/fig_03_silicon_mirror_cliff.svg`
- `paper/v1/figures/fig_04_stage2_neural_audit.svg`
- `paper/v1/paper.md`
- `paper/v1/paper.pdf`
- `paper/v1/paper.tex`
- `paper/v1/references.bib` (required by TeX bibliography)

## Verification

- `sha256sum -c SHA256SUMS` in `paper/v1/`: rc=0, 9/9 OK.
- `verify_apros_gate.py --dupes`: rc=0 for all repository Markdown, PR title and body, and tracker comment, including published text. One non-blocking abstract length warning.
- Hygiene sweep passed, including PDF text and cover strings. WEIGHTS=0.
- Zero overlap with PR #2 (17 paths checked) and PR #3 (7 paths checked), confirmed against the published PR.
- All four Markdown and TeX figure references resolve. All 27 TeX citation keys resolve. TeX compilation was unavailable locally.
- The nine staged source artifacts are byte-identical to the read-only originals.
- Git author and committer: Ahraz Arifuddin <ahraz.arifuddin@gmail.com>.
- Remote branch SHA matches the local commit. Working tree is clean.
