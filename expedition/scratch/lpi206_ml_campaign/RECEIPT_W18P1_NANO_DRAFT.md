# RECEIPT W18-P1 — Stage 1 Nano Paper Draft (2026-12-21)
- Outputs in `scratch/lpi206_ml_campaign/interp_headline_paper/`: `paper.tex`, `references.bib`, `paper.md`, `CITATION_AUDIT_W18P1.md`.
- Counts: 3,530 words (tex) / 3,970 words (md); 7 sections; 2 tables; 1 theorem (affine-segment convexity, with proof); 26 BibTeX entries, all 26 cited in tex and md.
- Portal citations: 26 total = 25 PI-mandated portals + 1 Moissanite Labs companion paper; every title/author/URL verified against local snapshots (see CITATION_AUDIT_W18P1.md); zero fabricated entries.
- Hygiene: internal-ID grep (W#-X, LPI-, SOP-, CS-, EXP-Q, KG-) count = 0 in all three paper files; `/home/` path grep count = 0.
- `[PENDING_W18A5C_REPLICATION]` slots (4): (1) Instruct replication of all quantization conditions; (2) sub-0.65 clipping grid + 2-bit fine grid; (3) 3x R4 full-run parity; (4) final verified 2-bit final-layer W_down clipping rescue and bit-convexity variance-barrier figures.
- Honesty note: the planning prompt's specific figures (2.125x variance barrier, 4:1 sensitivity threshold, 4.05x clipping rescue) appear in NO source receipt; they are excluded as results and covered only by pending slot (4). All printed numbers trace to RECEIPT/SOP27 files for W16-A, W17-A/B/C, W18-A, W18-A5(-B) and the V16 writeup.
- pdflatex test-compile: NOT RUN — pdflatex/bibtex not installed in this environment (exit 127). LaTeX is self-contained (article class, amsmath, booktabs, hyperref) and should compile with pdflatex + bibtex; Stage 2 should compile-test.
- LPI-220 appended to `cartography/PI_INBOX.jsonl` and `cartography/PI_IDEAS_LEDGER.md`.
