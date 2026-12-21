# W19-SITE receipt: interp#37 updated with value-brake paper v2

- Commit `12a558ef15e558b53d94b122a8e2189956034aa9` on `site/value-brake-headline-paper`, author and committer Ahraz Arifuddin <ahraz.arifuddin@gmail.com>, fast-forward push from 0c93ba5 (no force). PR: https://github.com/Moissanite-Labs/interp/pull/37 (OPEN, body updated, gate rc=0 with --dupes, read back).
- Homepage `git diff 6460996..HEAD -- docs/index.html` (58+/50-): paper band swapped to v2 (title, byline, summary, 22 pages, Read on site / PDF / alphaXiv, All papers line, cover), 8 CSS rules for that band, nav "Paper" to "Papers", transverse-interp to interp URLs, 30 CSS banner comments without hyphen runs. Hero, sections, ledger, proofs, method and reproduce are unchanged. The landing page is still the homepage, not the papers page.
- PDF parity: `bed2072319f6536287616bb479f05197311447856059b4699a55a2a1316b775d` for both interp_headline_paper_v2/paper.pdf and docs/.../value-brake-bit-allocation-qwen25.pdf (22 pages). Cover and all 6 SVGs are byte-identical to v2 (cmp).
- Assets copied verbatim: paper.md, paper.tex, references.bib, generate_figures.py and figures/ (fig_05 and fig_06 new). Reader rebuilt and `--check` ok. The builder now counts figures from the source and adds the version note to the header.
- verify_apros_gate --dupes: PASS on docs/paper/index.html, reader index.html, PDF, paper.md, paper.tex, 6 SVGs, README.md and card.html. Em dashes are 0 everywhere, including docs/index.html.
- Open item: docs/index.html still has 1 A7 failure: the repo URL appears 3 times (nav GitHub, hero Source on GitHub, Reproduce Clone). These are the same 3 links as main 6460996, which fails identically. I left them in place to keep the layout. Fixing it needs a decision on which link to drop or repoint.
- README: 22 em dashes already in main became colons or commas (punctuation only).
- Hygiene: tests/test_repo_hygiene.py PASS, 0 failures, 209 files.
- Links: 242 internal URLs and anchors across 4 pages, 0 broken.
- Chromium 1440x900 and 390x844 on 4 pages: overflow 0, broken images/SVGs 0, HTTP 4xx 0, console errors 0. Reader: 301 KaTeX nodes, 0 errors, 0 raw TeX. The sleep reader's one "raw" hit is the literal "$0 GPU" already on main.
- Previews: lpi206_ml_campaign/site_previews_v2/ (14 PNGs). og.jpg for the value-brake card was re-rendered at 22 pages.
