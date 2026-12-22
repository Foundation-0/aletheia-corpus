You are an independent, adversarial mathematical referee conducting a final blinded V2 sign-off audit of a preprint package in read-only directory `$HOME/.cache/aletheia-snaps/b3_erdos23_v2_final/`:
- `paper.tex` (primary LaTeX manuscript)
- `paper.md` (markdown twin)
- `references.bib` (bibliography)
- `METADATA.json` (metadata)
- `ERDOS23_NEIGHBORS_CERT.json` (certificate summary)

DO NOT modify any file. Output your complete audit report directly as your final message.

CHECK EVERY ITEM RIGOROUSLY (aim for <= 120 seconds):
1. **Theorems 1-4, Corollary 1 (Equality Classification), Corollary 2 (Qualitative Edit-Distance Stability), §7 Signed Trade-off Inequality (`Phi_Sigma(g) - 960 * 49 * alpha * ell_0 * n_122(g) / 30 <= 0`, `E[n_122] = 30 S`), and Order-6 Obstruction Scope:**
   - Check EVERY equation, constant, sign, normalization (`Z(G)`, 120 orderings, target-centered mean square vs variance, `N = 0` separation, ordered-homomorphism `#C_5`), and logical step in Corollaries 1 and 2 (verify Corollary 2's proof has NO gap or unstated finiteness/compactness assumption!).
   - Verify EVERY numeric claim matches `ERDOS23_NEIGHBORS_CERT.json` (`k=3` 1/49, `k=4` 1/81, `650`, `2942`, `1/50500`, `2/5`, `12/245`, `12/49`, `59,417` labelled patterns, `777` orbits, `73` tight orbits, `79` cuts, `14` PSD blocks, `3728561333/80150983996 > 93/2000`).
2. **Citation & Scope Honesty:**
   - Confirm Erdos Problem #23 (`k = 2`), `k >= 5`, and quantitative edit-distance stability are clearly marked OPEN.
   - Verify all `references.bib` entries are cited and accurate (no unused entries, no overclaiming of EGS 1992 or Ferudun 2606.28041 v2).
   - Confirm Table 1 cleanly separates Lean 4 kernel-checked vs exact rational Python-verified vs written paper proofs vs open.
3. **Publication Hygiene & Parity:**
   - Check `paper.tex`, `paper.md`, `references.bib`, `METADATA.json` for ZERO em/en dashes (`U+2014`/`U+2013`), ZERO `/home/` paths, ZERO internal workflow/ticket IDs, ZERO premature referee wording, and parity between `paper.tex` and `paper.md` (title, abstract, theorems, tables).

START YOUR RESPONSE WITH A 10-LINE EXECUTIVE VERDICT BLOCK:
- `VERDICT`: `PASS` / `PASS_WITH_MINOR_EDITS` / `FAIL`
- `P0_COUNT`: integer
- `P1_COUNT`: integer
- `P2_COUNT`: integer
- Numbered list of any remaining P0/P1/P2 findings with `file:line` references (or `NONE` if clean).
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013).
