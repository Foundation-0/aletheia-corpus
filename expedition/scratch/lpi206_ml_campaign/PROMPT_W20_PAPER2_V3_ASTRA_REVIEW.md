# W20-PAPER2-V3-ASTRA-REVIEW: Frontier Technical, Mathematical & Editorial Audit of Paper 2 v3

You are performing a rigorous technical, mathematical, claim-boundary, and editorial verification of Paper 2 v3 staged at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/`

## 0. Mandatory Files to Read
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/paper.md` (ground-truth baseline for all verified empirical measurements and theorems)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/ALPHAXIV_V3_META.json`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/TITLE_OPTIONS.md`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/references.bib`

## 1. Five Adversarial Audit Checks (Fix Every Real Defect Directly in `interp_headline_paper_v3/`)
1. **Zero Number Drift & Theorem Fidelity:**
   - Cross-check EVERY empirical number, exact fraction, equation, and rational-check count (`345`) in `interp_headline_paper_v3/paper.md` against `interp_headline_paper_v2/paper.md`. Confirm zero accidental rounding, transposition, or hallucinated numbers.
2. **Law-4 Claim Boundary Audit on the New "Practical Utility, Concrete Unlocks, and Estimated Scenario Gains" Section:**
   - Audit EVERY row of the Scenario Gains table and EVERY paragraph in the new unlocks section.
   - Verify that EVERY measured figure matches v2 verbatim and EVERY modeled/projected scenario estimate is unambiguously tagged as modeled, states its exact arithmetic/assumptions, states its scope boundary, and names the concrete falsifiable test required to verify it empirically.
   - Cut or tighten ANY claim that overstates transfer (e.g., single-tensor CPU clipping extrapolated without caveat to full multi-layer models, or Plato's Key / Platonic representation claims overstated beyond what the radial-annihilation theorem actually proves).
3. **Title & Abstract Punchiness + Model-Agnostic Check:**
   - Verify ZERO occurrences of `Qwen` or `Qwen2.5` in the lead title and in ALL 5 options of `TITLE_OPTIONS.md`.
   - Check the abstract opening: make sure the first 1-2 sentences hit fast and clear (avoid a 50-word run-on opening sentence!), tell the reader immediately what problem is solved, what the geometric discovery is, what concrete gains are achieved, and why Transformer / NanoGPT / interpretability / quantisation practitioners should read it.
   - Check `ALPHAXIV_V3_META.json` matches `paper.md`'s title and abstract verbatim (and avoid stray Unicode en dashes where ASCII hyphens fit clean prose; zero em dashes anywhere!).
4. **Citations & References Audit:**
   - Verify EVERY in-text citation resolves cleanly in `references.bib` and the References section, and that no fabricated or inaccurate reference exists (especially `modded-nanogpt`, Platonic Representation / Plato's Key, and interpretability portals).
5. **Rebuild & Fail-Closed Gate Verification:**
   - If you made ANY edit to `paper.md`, `ALPHAXIV_V3_META.json`, `TITLE_OPTIONS.md`, `references.bib`, or figures, rebuild `paper.tex` (`md_to_tex.py`), `paper_print.html`, and `paper.pdf` (`build_pdf.py`) inside `interp_headline_paper_v3/`!
   - Run fail-closed `verify_apros_gate.py --dupes` across ALL outputs:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.md" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.tex" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper_print.html" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/paper.pdf" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/ALPHAXIV_V3_META.json" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/TITLE_OPTIONS.md" \
       "$HOME/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/figures/"*.svg
     ```
     MUST exit `0`!
   - Verify via PyMuPDF (`fitz`) that `paper.pdf` has `0` em dashes (`\u2014`), `0` internal IDs, `0` `/home/` paths, and clean non-empty text across every page.

## 2. HARD STOP — DO NOT PUBLISH!
Do NOT upload to AlphaXiv or push to GitHub.

## 3. Deliverable Receipt
Write a concise `<=18 lines` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_PAPER2_V3_ASTRA_REVIEW.md`
Include:
- Verdict (`PASS` / `PASS_WITH_FIXES`) and bullet summary of every fix applied (math, Law-4 claim boundaries, citations, abstract/title polish)
- Updated SHA-256 of `paper.md`, `paper.pdf`, `ALPHAXIV_V3_META.json`
- PDF page count, PyMuPDF em-dash count (`0`), `verify_apros_gate.py --dupes` exit code (`0`)
- Confirmation of zero drift vs v2 measurements and zero "Qwen" in titles.
