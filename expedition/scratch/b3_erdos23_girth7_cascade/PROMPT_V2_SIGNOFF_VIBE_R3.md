You are an independent mathematical referee conducting a blinded pre-publication sign-off audit of a standalone combinatorics manuscript package.

Use ONLY `read_file` in parallel on the read-only files in the current working directory (do NOT call bash/shell tools, and do NOT read the base85 payload section of `probe_erdos23_neighbors.py`):
- `paper.tex`
- `references.bib`
- `METADATA.json`
- `ERDOS23_NEIGHBORS_CERT.json`
- `paper.md` (read the abstract, Sections 1, 5.3, 6.4-6.5, 7.2-7.3, 8.2, 8.4, 9, 10 and Table 7)

Verify rigorously:
1. **Mathematical soundness:** Theorems 1-4 (`k=3` `1/49`, `k=4` `1/81`, degree-mean-square stability `650`/`2942`, pentagon `#C_5 <= N^5/50500` with explicit `\nu = 3672335/1 > 0`, trade-off `2/5` dedicated certificate), Corollary 1 (equality classification `N >= 1`), Corollary 2 (`ed(G) <= K_n eps^{1/3} N^2`), Section 8.2 sharp 3-point colour barrier `c_min(k) = ceil((2k-1)/3)` (`k=4` requires 4 colours; `k=5` `C_9` `(3,3,3)` and `k=6` `C_11` `(3,4,4)` already detected at `k-2` positive colours), and Section 8.4 exploratory targets (`1/81`, `1/121` labelled weaker than conjectured `1/121`, `1/169`).
2. **Exact certificate consistency:** Cross-check numbers and hashes in `paper.tex` against `ERDOS23_NEIGHBORS_CERT.json`, `references.bib`, and `METADATA.json`.
3. **Provenance precision:** Confirm PR #310 (`92341fd1`) embeds the 4 rational inputs (`R, P`, cut rules/multipliers, `\nu`) in `probe_erdos23_neighbors.py` and computes stability vectors (`w`, `P^{-1}w`) and trade-off weights (`L_t/a_t`, `\ell_0 = 3,400,719`) dynamically in exact rational arithmetic; `ERDOS23_NEIGHBORS_CERT.json` is strictly the summary and digest manifest; PR #309 (`1b0c483`) separately holds the Lean 4 proofs and `verify_erdos23.py`.
4. **Scope honesty:** Confirm Erdos Problem 23 (`k=2`), `k >= 5` (including 4 vs 5 colours at `k=5`), and linear edit-distance rate `O(eps N^2)` / optimal exponent are explicitly marked OPEN.
5. **Cleanliness & parity:** Confirm `paper.md` matches `paper.tex` on all updated sections/tables with clean formatting (caption below Table 7, clean display math, `\frac{\mathrm{ed}(G)}{\varepsilon N^2}`, `+1` acceptance control in §5.3).

Classify findings strictly as P0 (Blocker), P1 (Major), or P2 (Minor).
End with these exact lines:
P0 COUNT: <integer>
P1 COUNT: <integer>
P2 COUNT: <integer>
VERDICT: <PASS or FAIL>

PASS requires P0 COUNT: 0 and P1 COUNT: 0.
