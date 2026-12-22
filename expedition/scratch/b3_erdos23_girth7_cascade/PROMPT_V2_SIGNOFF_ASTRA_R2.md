You are an independent mathematical referee conducting a blinded pre-publication sign-off audit of a standalone combinatorics manuscript package AND its self-contained rational verifier.

Audit ONLY the read-only files in the current working directory:
- `paper.tex`
- `paper.md`
- `references.bib`
- `METADATA.json`
- `ERDOS23_NEIGHBORS_CERT.json` (certificate summary and digest manifest)
- `probe_erdos23_neighbors.py` (self-contained exact rational verifier containing the embedded rational certificate payloads)

Note: You may run `python3 -I -B probe_erdos23_neighbors.py --check-only` if your environment permits execution, OR inspect the verifier/manifest directly (in strictly read-only mode without creating files or bytecode).

Perform a thorough, adversarial verification covering five areas:
1. **Mathematical soundness & proof completeness:**
   - Theorem 1 (`k=3`: odd girth >= 7 => D_2(G) <= N^2/49) and Theorem 2 (`k=4`: odd girth >= 9 => D_2(G) <= N^2/81), plus sharpness on balanced C_7/C_9 blow-ups.
   - Theorem 3 (mean-square degree stability with constants C_7 = 650, C_9 = 2942).
   - Corollary 1 (equality classification: uniqueness of balanced C_7/C_9 blow-ups for all N >= 1 with D_2(G) = N^2/n^2 > 0).
   - Corollary 2 (quantitative polynomial edit-distance stability `ed(G) <= K_n eps^{1/3} N^2`, including `eps = 0` handling, explicit definitions and bounds for exceptional sets `B`, `E`, `T`, and every inequality step).
   - Theorem 4 (`#C_5 <= N^5/50500 => D_2 <= N^2/25`, explicit nonnegative pentagon multiplier `\nu = 3672335 > 0` and verifier sign enforcement, Lean-checked `1/60000` predecessor, and trade-off `D_2/N^2 <= 1/49 + (2/5) S` for `S <= 12/245`, slope floor `12/49`, distinct dedicated 96-row / 9-block / 8-root-type certificate checked on all 279 orbits).
   - Section 8.2 & Table 4 (sharp 3-point colour barrier `c_min(k) = ceil((2k-1)/3)`: verify `k=4` genuinely requires at least 4 colours while `k=5` `C_9` `(3,3,3)` and `k=6` `C_11` `(3,4,4)` are already forbidden at `k-2` positive colours), order-6 obstruction description (38 positive graph weights in `samples`, `audit()` -> `checkcuts`), and 19-graph screening (`C_13(1,5)` at `150/169`).
2. **Exact certificate & verifier consistency:**
   - Cross-check numerical parameters in `paper.tex` against `ERDOS23_NEIGHBORS_CERT.json` AND confirm the embedded payloads/hashes in `probe_erdos23_neighbors.py` match Table 7 and the manifest.
3. **Provenance & verification-category honesty:**
   - Verify crisp separation between `Foundation-0/math0` PR #309 (`1b0c483`, Lean 4 kernel-checked `k=3`, `C_7` sharpness, `1/60000`, `verify_erdos23.py`) and PR #310 (`92341fd1`, exact rational certificates in `probe_erdos23_neighbors.py` + summary/digest manifest `ERDOS23_NEIGHBORS_CERT.json`), consistent commit prefixes, Table 1 categories, Table 7 hashes, `references.bib`, and `METADATA.json`.
4. **Scope & prior-art honesty:**
   - Confirm Erdos Problem 23 (`k=2`), `k >= 5` (including whether 4 or 5 colours suffice at `k=5`), and linear edit-distance rate `O(eps N^2)` / optimal exponent are explicitly marked OPEN.
5. **Markdown parity & cleanliness:**
   - Verify `paper.md` matches `paper.tex` on all theorems, numbers, attributions, has zero unresolved LaTeX/pandoc cross-references, and has clean renderer-safe math formatting (no raw `\begin{equation}`/`\label` inside fenced math blocks).

Classify any issues strictly by severity:
- **P0 (Blocker):** Mathematical error, false proof step, certificate/verifier contradiction, or false provenance/overclaim.
- **P1 (Major):** Material ambiguity, unstated side condition, or cross-file mismatch.
- **P2 (Minor):** Small stylistic, typographical, or clarity polish items.

End your report with these exact summary lines:
P0 COUNT: <integer>
P1 COUNT: <integer>
P2 COUNT: <integer>
VERDICT: <PASS or FAIL>

PASS requires P0 COUNT: 0 and P1 COUNT: 0.
