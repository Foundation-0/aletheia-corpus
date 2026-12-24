# Receipt: Paper 3 draft staged for PI review (not published)

- Lead title: Every Denoiser Is a Scan Cycle: Synchronous Control, Fluid Relaminarisation, and Silicon-Mirrored Inference
- Title options (5 candidates): [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/TITLE_OPTIONS.md
- paper.md: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.md sha256 eb5becb39f26d31a14e51f302127b782a6251e1bc8abe0a91a61034649694026
- paper.pdf: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.pdf sha256 516a5fe5ce846b9407e21beebee17663a7b185412b72b40188e08c31083badfb
- paper.tex: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.tex sha256 a3bcc25a19213d18ba63e2493fb506b21353db0b8f14416709d10d87d8602a16
- ALPHAXIV_PAPER3_META.json: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/ALPHAXIV_PAPER3_META.json sha256 4ba4255fb77d17c6b364007720021cb26f67b3a872c411f5a3e9f707e0ef9018
- PDF: 16 pages, 8,262 words (extracted text; 7,650 in paper.md), 4 figures, 11 tables, cover.jpg rendered
- PyMuPDF: em-dash (U+2014) count 0, spaced en-dash 0, internal-ID hits 0, /home/ path hits 0, empty pages 0, overflow blocks 0, LaTeX noise 0
- Internal-ID grep across all deliverable files (md, tex, html, json, svg, bib): 0 hits (3 hits exist only inside build_pdf.py detection patterns)
- verify_apros_gate.py --dupes across all 10 staged files (paper.md, paper.tex, paper_print.html, paper.pdf, ALPHAXIV_PAPER3_META.json, TITLE_OPTIONS.md, 4 SVGs): exit code 0, 0 failures
- Advisory A8 warnings: 27 total, none on prose artifacts. paper.md, paper_print.html, paper.pdf, TITLE_OPTIONS.md and all 4 SVGs carry 0 warnings; 26 are on generated paper.tex (the gate paragraph accumulator spans whole LaTeX table/theorem environments emitted without blank lines) and 1 on the single-string JSON abstract field
- Abstract hook: iterative diffusion runs as an uncontrolled program with no scan semantics, chattering commits, one of four relaminarisation operators, and blindness to memory tiers; the paper closes each gap with exact verified operators
- Honest failure coverage: Gate N1-2 FAIL (15,775 vs 3,009 committed flips, partitioned 5,916 repair / 4,068 neutral / 5,791 regress, anti-chatter kept open) and Gate N2-2 smoothness FAIL (equal-arc turn 0.003124 to 0.012242 rose while normalized skew fraction fell 0.038047 to 0.028857, general neural laminarisation kept open)
- Scenario Gains table (Table 11): five rows separating verified measured results from explicitly tagged modeled hypotheses with arithmetic and falsifiable tests (structured dLLM decoding, low-NFE flow matching, bare-metal SRAM inference, external codecs K >= 2, RMSNorm duality)
- HARD STOP respected: nothing uploaded to AlphaXiv, nothing pushed to GitHub, Moissanite-Labs/interp#37 untouched
