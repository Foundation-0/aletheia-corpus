# RECEIPT W19-V2A — Paper 2 v2 fold (LOCAL STAGING ONLY; do NOT publish)

Staged at `interp_headline_paper_v2/`; v1 `interp_headline_paper/` untouched; no git push, no AlphaXiv.
- paper.md: 10,285 prose words (11,572 raw tokens incl. markdown); paper.pdf: 21 pages (US Letter).
- paper.pdf SHA-256: 4c81738632c308dcd33331e267d76d657e8d669b98926a7e8e4f6e5c78bb5f6c
- cover.jpg SHA-256: ed144bd7cef3d4095042364dcc3757b444f729c21c9a802c578cdc0805a46906 (720px)
- 3-flag SVG determinism (byte-identical across `-I -B` / `-I -O -B` / `-I -B -W error`), SHA-256:
  fig_01.svg 80db27c6115db6fbd53f0ae9f551e37d3716461ebca31993072f1ee7c0f96d0c
  fig_02.svg 7bbed4b26c1503d5a38509a90430c76757c190b207f643181fc3de4db993e746
  fig_03.svg deec413b7cb4303f23b580138b0c6b80da5f98fc9f310de3e6ef213083877b1f
  fig_04.svg 789092c8731c000087dcf0ec83b44b0f81182c4e6e5926d8f329db2729cf123c
  fig_05_radial_vs_tangential.svg c2668143969d13469b9baeb636561a8c1a26a6223863733555f5dc57064f3208
  fig_06_tang_kron_benchmark.svg 737edf14daff491724a374ff76d4e798242ddea6f5fbedc5a1d26846502010b0
  (figs 1-4 byte-identical to v1).
- Em-dash count: 0 in paper.md, paper.tex, references.bib, paper_print.html, all 6 figures/*.svg, and paper.pdf extracted text (also 0 en dashes, 0 spaced en/double hyphens, 0 `---`).
- Raw-TeX / hygiene leaks: 0 (no \frac/\begin/\cite/$$/\sqrt/\operatorname in PDF text; 0 internal IDs; 0 /home/ paths; 0 katex-error). All 12 table + 6 figure captions present.
- build_pdf.py audit ok=true (pages=21, vector_drawings=963); page-count audit bound widened 10-18 to 10-26 for the longer v2.
