# Interp site: three papers, scan-cycle headline (follow-up to PR #37)

## Branch and commit
- PR #37 (`site/value-brake-headline-paper`) was already MERGED into `main` (merge `bf5488c`, 2026-12-21 04:51 UTC). A merged PR cannot take new commits, so the work is on a new branch from `origin/main` and opened as PR #38. PR #37's title and body were left as they are, because they describe what actually merged.
- Branch: `site/three-papers-scan-cycle-headline`, base `main`
- Commit: `c7fa47d85ce85b92db4eb92c473e9a5c7a56d31a`, author and committer Ahraz Arifuddin <ahraz.arifuddin@gmail.com>
- PR: https://github.com/Moissanite-Labs/interp/pull/38 (title: "Site: scan-cycle paper as headline, Radial Blind Spot v3, three-paper index")
- Clone: `[REDACTED_SECRET:unix_home_path]/Projects/interp-site-pr37`

## Homepage (`docs/index.html`)
- Layout is the same as `main`. Section order is identical: hero, paper, ideas, evidence, ledger, proofs, method, reproduce.
- Only the `#paper` band changed. It features Paper 3 v1 "Every Denoiser Is a Scan Cycle", with a "Preprint v1" tag, Read on site, Download PDF and a Diffusion repository button. A muted "alphaXiv: v2 pending" label stands in for the alphaXiv button (no link). An "All papers" line links the other two papers.
- Meta description changed from "two papers" to "three papers". Three CSS rules added (tag, status label, eyebrow wrap).

## Papers subpage (`docs/paper/`)
- Three cards, newest first:
  1. Paper 3 v1 (Featured): reader, PDF and repo, alphaXiv v2 pending.
  2. "The Radial Blind Spot in RMSNorm Transformers" v3: reader, PDF and alphaXiv abs.
  3. Sleep-Derived Consolidation Operators: card unchanged.
- Old `paper/#fragment` links to the former sleep reader redirect to `paper/sleep-consolidation-resolvent/#fragment` (tested with `#references`).
- Readers:
  - `paper/every-denoiser-scan-cycle/` is new: 15 pages, 27 refs, 4 SVG figures.
  - `paper/value-brake-bit-allocation/` is rebuilt from v3: 24 pages, same URL, 6 figures byte-identical to v2.
  - The Paper 1 reader and PDF paths are untouched.
- `scripts/build_value_brake_reader.py` is now `scripts/build_paper_reader.py` and covers both readers. `--check` passes for both.
- New `og.jpg` for both readers, rendered from `docs/social/card.html`. The README paper table and repo tree are updated.

## Checks (local, headless Chromium 1440x900 and 390x844, served under `/interp/`)
- Five pages: 0 broken images, 0 HTTP 4xx, 0 console or page errors, 0 horizontal overflow.
- Internal links: 320 checked, 0 broken. Anchors: 299 checked, 0 missing.
- KaTeX: Paper 3 has 336 nodes and v3 has 317 nodes, with 0 `.katex-error` and 0 raw TeX in both. The Paper 1 reader (unchanged file) has 2852 nodes, 0 errors and 1 raw-TeX text node, which was already there on `main`.
- Both abstracts match the alphaXiv metadata exactly (244 and 191 words).
- Local server stopped; the port was confirmed closed.

## Hygiene and writing gate
- 23 touched text files and the commit message have 0 em dashes, 0 spaced en dashes, 0 internal IDs, 0 `/home/` paths and 0 secrets. The PR title also has 0 em dashes. No weights were added, and no file is over 2 MB.
- `verify_apros_gate.py --dupes`: the PR body (local and live), both `paper.md` files and README.md give rc=0. The only warnings are A8 long-paragraph ones.
- Gate on 5 HTML files, 2 `.tex` files and 4 SVGs: PASS. Both PDFs: PASS under `~/.venvs/aletheia-gpu` (system Python lacks PyMuPDF; `pdftotext` also shows 0 dashes and 0 IDs).
- `make test-hygiene`: PASS, 225 files, 0 failures.
- Not touched: the v3 `generate_figures.py` uses an internal variable name `W19`. The copy already on `main` from PR #37 is identical, so it was left unchanged.

## CI on PR #38 (head `c7fa47d`)
- All 9 checks passed. They cover hygiene and theory (Python 3.11, 3.12, 3.13), paper-assets-verify, empirical-arms-cpu-verify, the Lean 4.36 formal kernel (11m26s), and CodeQL (actions, python).
- Pages deploys only on push to `main`, so nothing is public until PR #38 is merged. Merging publishes the Paper 3 v1 PDF, which still needs PI approval.
