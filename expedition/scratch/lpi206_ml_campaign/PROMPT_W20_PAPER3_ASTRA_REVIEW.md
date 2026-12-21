# W20-PAPER3-ASTRA-REVIEW: Frontier Technical, Mathematical & Editorial Audit of Paper 3

You are performing a ruthless, replay-backed technical, mathematical, claim-boundary, citation, and editorial verification of **Paper 3** staged at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/`

## 0. Mandatory Files to Read
Style guides:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

Staged Paper 3 artifacts:
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/ALPHAXIV_PAPER3_META.json`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/TITLE_OPTIONS.md`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/references.bib`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/generate_figures.py`

Primary ground-truth reports & receipts (cross-check EVERY number verbatim; do NOT trust summaries blindly!):
8. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/ARCHITECTURE_SPEC_W19_LAMINAR_PLC_DSSC.md`
9. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_CPP20_DSSC_STAGE1.md`
10. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_CPP20_DSSC_STAGE2_NEURAL.md`
11. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W19_STAGE2_NEURAL_SURPRISE.md`
12. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_CREATE_DIFFUSION_REPO.md`
13. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_DIFFUSION_PR3.md`
14. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/ALPHAXIV_V3_META.json`

## 1. Six Adversarial Audit Checks (Fix Every Real Defect Directly in `paper3_diffusion_dssc/`)

1. **Exact Stage-2 Gate & Metric Precision (Known Defect Already Flagged!):**
   - Look closely at the abstract & Stage-2 sections: the draft abstract currently says `"while two preregistered gates fail"`, which is INACCURATE! In fact, **6 of 7 preregistered gates PASS** (`N1: 3/4 PASS`, `N2: 3/3 PASS`); ONLY **1** preregistered gate failed (**Gate N1-2 on committed-token churn**), whereas in N2 all 3 preregistered endpoint gates PASSED (`KG-N2-2 PASS on endpoints`), while the diagnostic geometric smoothness metrics (equal-arc discrete turning `0.003124 -> 0.012242` and raw midpoint skew `0.5598 -> 0.8793`) worsened even as the dimensionless midpoint skew fraction fell (`0.038047 -> 0.028857`)! Fix this accurately everywhere in the abstract, body, tables, and figure captions!
2. **Zero Number Drift & Full Theorem/Verifier Fidelity:**
   - Cross-check EVERY single number, exact fraction, check count (`420` exact-rational diffusion/control/relaminarisation/loop/silicon-mirror checks across 6 suites + `537,983` surprise-peel integer/rational checks; `435` pairwise ordering audit = `210` unequal witnesses + `225` agreements; Stage-1 `100/100` gates, `66/66` mutants, `89.58%` skip, exact speedups from both original Stage-1 run `676.12x / 757.31x / 447.45x` & repo reproduction `709.35x / 779.61x / 481.24x` clearly attributed without conflating runs!; Stage-2 `12.13s`, `73,312` / `61,392` params, `1.19 MiB` / `1.21 MiB` L2 hot bytes, `-51.80%` / `-63.39%` violations, `40.94%` skip, `15,775` vs `3,009` flips, `5,916 / 4,068 / 5,791`, `7,345` above endpoint Hamming, `2,560/2,560` exploratory row-only replay at `5,561` flips and `1` hidden target; N2 `-29.84%` NFE=8 MSE, `sliced W2 0.0957 -> 0.0805` vs overdamped `0.4694`, `s'(1/2) = 15/8`, skew fraction `0.038047 -> 0.028857`, equal-arc turn `0.003124 -> 0.012242`).
   - Check EVERY theorem statement (anti-Zeno `Delta > 2*delta`, cyclic interlock livelock `24/48 -> 6`, KKT vs sequential CBF `h1 = -1/4`, shared-map verifier `J1 - J2 = 0`, Reynolds-Orr `13/2 -> 7/8` vs naive symmetrisation `7/4`, Helmholtz-Hodge curl energy `+c^T W c > 0`, Honeycomb transverse damper `I - beta(I - v_hat v_hat^T)` dual to RMSNorm radial projector `I - x_hat x_hat^T`, `p = 2` hyperviscosity `86x` vs `6x` and collapse at `nu = 1`, Thomson/CMOS/Benamou-Brenier unification, `128x` SRAM cliff, `K* = 3/2` external codec crossover + `eps_codec` rate-distortion floor!) for 100% mathematical precision and explicit preconditions.
3. **Law-4 Claim Boundary Audit on Section 8 ("Practical Utility, Concrete Unlocks, and Estimated Scenario Gains"):**
   - Ruthlessly audit every scenario row and prose claim.
   - Verify EVERY measured figure matches primary reports verbatim and EVERY unmeasured/modeled scenario hypothesis is explicitly tagged as an unmeasured hypothesis or explicit calculation with transparent assumptions, scope limits, and a concrete falsifiable test. Cut any overstated transfer claims (e.g., synthetic CPU benchmarks do NOT yet prove GPU LLM/dLLM production latency or natural-language accuracy gains!).
4. **Abstract, Title, British Spelling & Citations Polish:**
   - Remove raw BibTeX key `[paper2radial]` from the plain-text abstract (`paper.md` and `ALPHAXIV_PAPER3_META.json`).
   - Tighten the abstract so it is crisp, scannable, and matches `ALPHAXIV_PAPER3_META.json` verbatim.
   - Enforce consistent British spelling (`normalised`, `relaminarisation`, `minimising`, `generalisation`, `behaviour`, `modelling`, `quantisation`) across `paper.md`, `ALPHAXIV_PAPER3_META.json`, `TITLE_OPTIONS.md`, and SVG figures.
   - Verify EVERY in-text citation resolves cleanly in `references.bib` and the References section, and that ZERO fabricated references exist! Confirm Paper 2 is cited by its exact updated v3 title (`The Radial Blind Spot in RMSNorm Transformers: From Value Brakes to Bit Allocation`) and the public repo is `https://github.com/Moissanite-Labs/diffusion`.
5. **Figure Verification (`figures/fig_01..fig_04.svg`):**
   - Inspect `generate_figures.py` and the 4 SVG outputs: verify exact numbers, correct Stage-2 gate status (`6/7 PASS`, N1-2 FAIL, N2 endpoints PASS / smoothness diagnostics worsened), clean layout, zero clipped/overlapping labels, zero em dashes, zero internal IDs. Regenerate if any fix is needed.
6. **Rebuild & Fail-Closed Gate Verification:**
   - Rebuild `paper.tex` (`md_to_tex.py`), `paper_print.html`, `paper.pdf`, and `cover.jpg` (`build_pdf.py`) inside `paper3_diffusion_dssc/`.
   - Run fail-closed `verify_apros_gate.py --dupes` across ALL 10 staged files:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.md" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.tex" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper_print.html" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/paper.pdf" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/ALPHAXIV_PAPER3_META.json" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/TITLE_OPTIONS.md" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/figures/"*.svg
     ```
     MUST exit `0`!
   - Run PyMuPDF (`fitz`) verification confirming non-empty pages, `0` em dashes (`\u2014`), `0` internal IDs (`LPI-`, `W19`, `W20`, `Track S`, `SOP-`, `CS-`, `KG-`, `EXP-Q`, `AUDIT-`), `0` `/home/` paths, `0` KaTeX/LaTeX errors.

## 2. HARD STOP — DO NOT PUBLISH!
Do NOT upload to AlphaXiv or push to GitHub.

## 3. Deliverable Receipt (`<=18 lines`)
Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_PAPER3_ASTRA_REVIEW.md`:
- Verdict (`PASS` / `PASS_WITH_FIXES`) + concise bullet summary of every technical/math/Law-4/citation/figure fix applied
- Updated SHA-256 of `paper.md`, `paper.pdf`, `paper.tex`, `ALPHAXIV_PAPER3_META.json`
- PDF pages, figure count (`4`), PyMuPDF em-dash count (`0`), internal-ID grep count (`0`)
- Exact exit code (`0`) of `verify_apros_gate.py --dupes` across all staged files.
