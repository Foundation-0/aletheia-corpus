# RECEIPT W19-P3A — Paper 3 draft bundle (interp_paper3_tangential_kronecker/)

- Title: RMSNorm as a Tikhonov Resolvent: Tangential–Kronecker 2-Bit Clipping and Geometric Bounds Beyond Value-Brake Diagnostics (Ahraz Arifuddin, Moissanite Labs, Dec 2026)
- paper.md word count: 3,576 (`wc -w`, incl. markdown syntax); PDF: 8 pages, US Letter
- paper.pdf SHA-256: 81f05f18a4c466f2041a1794645af4afc956560b30f70744733c23d08f174612
- cover.jpg SHA-256: 9bee5b966ddcc65900cede88d955df0badc6f4f5d576bb1e71f78d8823a6a03d (720px, page 1 via PyMuPDF)
- 3-flag SVG determinism (python3 -I -B / -I -O -B / -I -B -W error, byte-identical):
  fig1 5fafa20cf2755045324d8453ad6b61131cd20310f32e9ed334978238f419e7cb
  fig2 a6ad3f2a09e6eaa609862811a9e012195837532113b3374410a61d0acfd54dd9
  fig3 671090c47b247a50c69f689d16bb30285fef77ba637c7f7370525aecc46f3da0
- Raw-LaTeX leak check (fitz + pdftotext: \frac, \operatorname, \sum, $$, katex-error): 0
- Internal-ID / host-path leak check (paper.md, paper.tex, references.bib, paper_print.html, figures/*.svg, paper.pdf, both scripts): 0
- All numbers transcribed from verified sources: 345 zero-float rational checks; live probe medians 9.22e-15 / -1.85e-14; radial fractions 0.0025 / 0.0022; KL table RTN 0.617648/0.636181 … TANG_KRON 0.116443/0.118210; arith 140/142, 141/142
- Edge cases for proofread: (1) Instruct H1 median is signed negative (-1.85e-14, float64 noise floor) — fig2 plots magnitude and says so; (2) PDF bytes differ run-to-run (Chromium embeds creation date) — only SVGs are byte-deterministic; (3) Table 2 SHUFFLED row wraps to two lines in print; (4) references.bib Primer entry cites NeurIPS 2021 with no arXiv ID (none verified); (5) .det/ holds determinism logs + page previews, safe to delete
