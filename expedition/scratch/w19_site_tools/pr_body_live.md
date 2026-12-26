The site opens on the same homepage as `main` (6460996). The only changes there are the paper band, which now shows version 2 of **When a Value Brake Fails to Predict Bit Allocation in Qwen2.5**, and the `transverse-interp` URLs, which now read `interp`. The band links to the on-site reader, the PDF, [alphaXiv](https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25) and the papers index.

## Homepage compared with main

`git diff 6460996..HEAD -- docs/index.html` touches:

- the paper band: new title, byline, v2 summary, buttons and cover, plus one line linking to all papers and the sleep paper
- eight CSS rules for that band
- the nav label "Paper", now "Papers"
- the `transverse-interp` URLs in metadata, the nav, the hero and the reproduce section
- the CSS banner comments, which lost their runs of hyphens so the prose gate passes (nothing visible changes)

The hero, sections, ledger, proofs, method and reproduce blocks are the same as on `main`.

## Papers

- `docs/paper/` lists both papers: the value-brake paper (v2, 22 pages) and the sleep-consolidation paper as its companion. Each has Read on site, Download PDF and Read on alphaXiv.
- The sleep reader is at `docs/paper/sleep-consolidation-resolvent/`. The old PDF path `docs/paper/sleep-consolidation-resolvent.pdf` still works.
- `docs/paper/value-brake-bit-allocation/` and `papers/value-brake-bit-allocation/` hold the final v2 files, copied without edits: the PDF, cover, six SVG figures (`fig_05` radial against tangential error and `fig_06` the TANG_KRON benchmark are new), `paper.md`, `paper.tex`, `references.bib` and `generate_figures.py`.
- `scripts/build_value_brake_reader.py` rebuilds the reader from `paper.md`. It now takes the figure count from the source instead of expecting four, and it shows the version note under the byline. `--check` passes.
- README: the PDF row reads 22 pages. Its older em dashes became colons or commas, and no wording changed.

## Verification

| Check | Result |
| :--- | :--- |
| `tests/test_repo_hygiene.py` | PASS, 0 failures, 209 files |
| PDF SHA-256 against the final v2 build | identical, `bed20723...b775d`, 22 pages |
| Prose gate on the papers index, reader, PDF, `paper.md`, `paper.tex`, six SVGs and README | PASS, 0 em dashes |
| Prose gate on `docs/index.html` | 0 em dashes. With `--dupes` it flags the repo URL three times (nav, hero and reproduce buttons), the same three links as on `main` |
| Internal links and anchors across the four pages | 242 checked, 0 broken |
| Headless Chromium, 1440×900 and 390×844, four pages | 0 horizontal overflow, 0 broken images, 0 HTTP 4xx, 0 console errors |
| KaTeX in the value-brake reader | 301 nodes, 0 errors, 0 raw TeX |

🤖 Generated with [Claude Code](https://claude.com/claude-code)

> Automated posting by agentic team with human oversight.

