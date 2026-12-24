You are an independent mathematical referee conducting a blinded pre-publication sign-off audit of a standalone combinatorics manuscript package.

Audit ONLY the read-only files in the current working directory:
- `paper.tex`
- `paper.md`
- `references.bib`
- `METADATA.json`
- `ERDOS23_NEIGHBORS_CERT.json`

Perform a thorough, adversarial verification covering five areas:
1. **Mathematical soundness & proof completeness:**
   - Theorem 1 (`k=3`: odd girth >= 7 => D_2(G) <= N^2/49) and Theorem 2 (`k=4`: odd girth >= 9 => D_2(G) <= N^2/81), plus sharpness on balanced C_7/C_9 blow-ups.
   - Theorem 3 (mean-square degree stability with constants C_7 = 650, C_9 = 2942).
   - Corollary 1 (equality classification: uniqueness of balanced C_7/C_9 blow-ups for all N >= 1 with D_2(G) = N^2/n^2 > 0).
   - Corollary 2 (quantitative polynomial edit-distance stability `ed(G) <= K_n eps^{1/3} N^2`, including `eps = 0` handling, explicit definitions and bounds for exceptional sets `B`, `E`, `T`, and whether every inequality holds without hidden gaps).
   - Theorem 4 (`#C_5 <= N^5/50500 => D_2 <= N^2/25`, Lean-checked `1/60000` predecessor, and trade-off `D_2/N^2 <= 1/49 + (2/5) S` for `S <= 12/245`, slope floor `12/49`).
   - Order-6 obstruction description (38 positive graph weights in `samples`, `audit()` constructing tables passed to `checkcuts`, implemented row-family scope) and 19-graph screening (`C_13(1,5)` at `150/169`).
2. **Exact certificate consistency:**
   - Cross-check all numerical parameters, dimensions, counts (patterns, orbits, tight orbits, cuts, PSD blocks, rational bounds, stability constants, pentagon thresholds, trade-off constants, screening ratios) in `paper.tex` against `ERDOS23_NEIGHBORS_CERT.json`.
3. **Provenance & verification-category honesty:**
   - Verify crisp separation between `Foundation-0/math0` PR #309 (commit `1b0c483`, Lean 4 kernel-checked `k=3`, `C_7` sharpness, `1/60000`, `verify_erdos23.py`) and PR #310 (commit `3d77f612`, exact rational certificates `k=4`, `1/50500`, `2/5` trade-off, `650`/`2942` stability, 19-graph screening, `probe_erdos23_neighbors.py` and `ERDOS23_NEIGHBORS_CERT.json` hashes).
   - Verify Table 1 categories, Table 7 hashes/attributions, `references.bib`, and `METADATA.json` are mutually consistent and contain zero overclaims.
4. **Scope & prior-art honesty:**
   - Confirm Erdos Problem 23 (`k=2`) is explicitly marked OPEN, `k >= 5` is marked OPEN, and linear edit-distance rate `O(eps N^2)` / optimal exponent are marked OPEN.
5. **Markdown parity & cleanliness:**
   - Verify `paper.md` matches `paper.tex` on all theorems, numbers, attributions, and has zero unresolved LaTeX/pandoc cross-references (e.g., `??`, `[sec:...]`, `\ref{...}`).

Classify any issues strictly by severity:
- **P0 (Blocker):** Mathematical error, false proof step, numerical contradiction with the certificate, or false provenance/overclaim.
- **P1 (Major):** Material ambiguity, unstated side condition, or mismatch across tables/abstract/bib/markdown.
- **P2 (Minor):** Small stylistic, typographical, or clarity polish items.

End your report with these exact summary lines:
P0 COUNT: <integer>
P1 COUNT: <integer>
P2 COUNT: <integer>
VERDICT: <PASS or FAIL>

PASS requires P0 COUNT: 0 and P1 COUNT: 0.
