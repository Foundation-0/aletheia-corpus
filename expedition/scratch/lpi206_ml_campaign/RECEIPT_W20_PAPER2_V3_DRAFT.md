# Receipt: Paper 2 v3 Draft (staged for author review, NOT published)

- Lead title: "The Radial Blind Spot: What RMSNorm Readout Geometry Teaches Us About Value Brakes and Bit Allocation" (0 occurrences of "Qwen" in the title; PyMuPDF-confirmed). 5 candidates in `interp_headline_paper_v3/TITLE_OPTIONS.md`.
- `interp_headline_paper_v3/paper.md` sha256 `510c37ab7de418bfacd353bcb686834833e0d635f029330d974db242125cae61`
- `interp_headline_paper_v3/paper.pdf` sha256 `e0d429661edcd20a5a609e12177e2af055e965e298771289f9d1db07f3d9c6fb`
- `interp_headline_paper_v3/paper.tex` sha256 `35b125c2f4c141978676e0971451d17cc484a689857d28c579c123a87e136617`
- `interp_headline_paper_v3/ALPHAXIV_V3_META.json` sha256 `f93e9c5a5bf8f5a52407630562b498847a58dfb5148b794cf045b3d1e1b9c9f7`
- PDF: 25 pages, 14,096 words, PyMuPDF em-dash (U+2014) count 0, internal-ID grep count 0, non-empty text on every page, 0 "Qwen" in title line.
- `verify_apros_gate.py --dupes` exit code 0 across paper.md, paper.tex, paper_print.html, paper.pdf, ALPHAXIV_V3_META.json, TITLE_OPTIONS.md and all 6 figures/*.svg (0 failures; A8 paragraph-length warnings only).
- Abstract angle: interpretability interventions (steering, patching) measure activation response while quantisation needs weight-perturbation response; the final RMSNorm Jacobian is an exact rank-1 Woodbury–Tikhonov resolvent with a blind radial channel and tangential Hellinger curvature 1/4; TANG_KRON replaces the broken heuristics (5.30x/5.38x vs RTN, 5.58%/5.71% vs ACT_DIAG, 140/142 and 141/142 FP32 recovery, zero loader overhead); readers targeted across Transformers, NanoGPT, interpretability and low-bit quantisation, with full scope caveats (345 checks, single-tensor CPU, 766 positions, 142 prompts).
- New Section 10 "Practical Utility, Concrete Unlocks, and Estimated Scenario Gains": four workflows (edge quantisation, interpretability/fingerprinting, modded-nanogpt pretraining, audit protocol) plus Table 12 separating verified measurements (column 3) from explicitly tagged [Modeled estimate] projections with assumptions and promotion tests (column 4).
- All v2 verified numbers retained unchanged; `interp_headline_paper_v2/` untouched; nothing uploaded to AlphaXiv, GitHub or `Moissanite-Labs/interp#37`.
