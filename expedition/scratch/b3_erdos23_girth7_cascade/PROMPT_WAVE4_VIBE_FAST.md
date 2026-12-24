You are an independent, adversarial mathematical referee performing a blinded V2 pre-publication audit of a manuscript package in read-only directory `$HOME/.cache/aletheia-snaps/b3_erdos23_paper_v2_audit/`.

CRITICAL SPEED RULE (FINISH WITHIN 180 SECONDS):
- Issue parallel `read_file` calls ONLY on: `paper.tex`, `references.bib`, `METADATA.json`, `ERDOS23_NEIGHBORS_CERT.json`, and lines 1-150 of `probe_erdos23_neighbors.py` (SKIP the large base85 certificate string blobs in the middle of `probe_erdos23_neighbors.py`, and spot-check `paper.md` only for title/abstract/tables/parity!).
- Do NOT write any files. Output your complete audit report directly in your final response.

CHECK EVERY ITEM RIGOROUSLY:
1. **Mathematical Soundness & Internal Consistency (`paper.tex` vs `ERDOS23_NEIGHBORS_CERT.json`):**
   - Check EVERY theorem, constant, fraction, pattern count (59,417 / 777 / 73 tight / 127), block ranks, cut counts (28, 79), stability constants (`650`, `2942`), `#C_5` thresholds (`1/60000`, `1/50500`), trade-off curve (`1/49 + (2/5)S`, `S <= 12/245`, slope floor `12/49`), and Order-6 witness (`3728561333/80150983996 > 93/2000`) across abstract, intro, theorems, tables, proofs, and JSON.
   - Audit the **Equality Classification Proof** (Lemma 2 + Corollary 1 in §6.4): verify every step (`N = 0`, disconnected graphs, bipartite regular graphs like `2n`-vertex 4-regular bipartite, divisibility `n | N`, shortest odd cycle distance shells -> balanced `C_n` blow-up!).
   - Audit §§4.3-4.6 (root-probability normalization `Z(G)`, sum over 120 orderings vs pointwise negativity, mean square vs variance).
2. **Citation Precision & Scope Honesty:**
   - Does the paper NEVER claim to solve Erdos Problem #23 (`k = 2`), keeping `k = 2` and `k >= 5` explicitly OPEN?
   - Check every entry in `references.bib` against in-text citations (EGS 1992, FS13 Conj. 14.12, EFPS 1988, BCL 2021/2022, FHM 2021, AES 1974, Ferudun v2 withdrawal note).
   - Check Table 1 (Verification status) for complete honesty separating Lean 4 kernel-checked vs exact rational Python-verified vs written proof vs open.
3. **Publication Hygiene & Prose Quality:**
   - Check for ANY em dashes (`U+2014`), en dashes (`U+2013`), `/home/` host paths, internal workflow IDs, AI/model/vendor names, awkward pre-submission phrasing (e.g., "The referee found..." in §10), or mismatches between `paper.tex` and `METADATA.json`.

START YOUR RESPONSE WITH A 10-LINE EXECUTIVE VERDICT BLOCK:
- `VERDICT`: `PASS` / `PASS_WITH_MINOR_EDITS` / `FAIL`
- `P0_COUNT`: integer
- `P1_COUNT`: integer
- `P2_COUNT`: integer
- Numbered list of every P0, P1, and P2 finding with exact `file:line` references.
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013).
