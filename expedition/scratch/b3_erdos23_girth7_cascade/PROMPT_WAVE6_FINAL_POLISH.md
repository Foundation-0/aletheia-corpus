You are executing Wave 6 (Final Prose-Provenance Polish) on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/` (`paper.tex`, `paper.md`, `METADATA.json` ONLY — do NOT modify `probe_erdos23_neighbors.py`, `ERDOS23_NEIGHBORS_CERT.json`, or PR #310!).

Read the exact items to fix from:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/V2_SIGNOFF_R2_ASTRA.md` (lines 1-75)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/V2_SIGNOFF_R2_QWEN4MAX.md` (lines 42-60)

Apply ALL six surgical polish items cleanly in `paper.tex`, `paper.md`, and `METADATA.json`:

1. **Astra P1.1 (CRITICAL — Provenance precision on embedded inputs vs verifier-computed exact solves vs PR #309 Lean files):**
   - Inspect `paper.tex` §§1.2, 6.1, 7.3, and 10, the matching passages in `paper.md`, and `METADATA.json` (`artifact_note` and any similar fields).
   - Make ALL THREE files 100% accurate and mutually consistent:
     - **PR #310 (`probe_erdos23_neighbors.py`)** embeds the four rational certificate **inputs** (`R, P`, cut rules and multipliers, and the explicit pentagon multiplier `\nu = 3672335/1`). From those embedded inputs, `probe_erdos23_neighbors.py` **computes** the stability vectors (`w` and `P^{-1}w` via `solve_exact`) and the eight normalized trade-off weights `L_t/a_t` and their minimum `\ell_0 = 3,400,719` (via `tradeoff()`) dynamically in exact rational arithmetic. Do NOT say that `w`, `P^{-1}w`, or `L_t/a_t` are stored verbatim as fields inside the compressed certificate payloads!
     - **PR #309** separately carries its own Lean 4 proof files (the `k=3` bound, `C_7` sharpness, and `N^5/60000` pentagon theorem) and the separate verifier `verify_erdos23.py` (order-6 obstruction); do NOT conflate PR #309's Lean artifacts with PR #310's four embedded rational payloads.
     - **`ERDOS23_NEIGHBORS_CERT.json`** (PR #310) is strictly the certificate summary and digest manifest.

2. **Astra P2.1 (Section 8.4 exploratory four-point targets):**
   - Clarify explicitly in Section 8.4 (`paper.tex` and `paper.md`) that the four-point search targets `1/81` (at `k=5`) and `1/121` (at `k=6`) were weaker exploratory search targets (above the conjectured sharp targets `1/121` and `1/169`, respectively, i.e., testing weaker bounds first).

3. **Astra P2.2 (Section 9 Open Problem 3 fraction formatting):**
   - Replace `\mathrm{ed}(G)/\varepsilon N^2\to\infty` with `\frac{\mathrm{ed}(G)}{\varepsilon N^2}\to\infty` in BOTH `paper.tex` and `paper.md`.

4. **Qwen P2.1 (Section 5.3 diagonal tamper control alignment):**
   - Inspect `probe_erdos23_neighbors.py` around `self_test` (lines ~995-1010) to verify the exact diagonal acceptance control (`+1` vs `+10^9` rejection) and update §5.3 (`paper.tex` and `paper.md`) so the description matches the shipped `self_test` controls accurately (noting the shipped `+1` acceptance control alongside the `+10^9` rejection case, and removing any unshipped `+10^6` test claim if not in `self_test`).

5. **Qwen P2.3 (`paper.md` Table 7 formatting consistency):**
   - Place Table 7's caption *below* the table (matching Tables 1-6) and format the PR #309 and PR #310 rows cleanly as proper pipe-table rows.

6. **Rebuild & Full Gate Verification:**
   - Recompile `paper.pdf` via the working mise TeX `pdflatex` + `bibtex` (`0` Overfull boxes, `0` undefined refs/cites, `0` BibTeX warnings).
   - Update `METADATA.json` with the exact new SHA-256 hashes of `paper.pdf`, `paper.tex`, `paper.md`, `references.bib` (keeping `probe_erdos23_neighbors.py` and `ERDOS23_NEIGHBORS_CERT.json` unchanged!).
   - Run `pdf_layout_audit.py` 3x bit-identical (`PASS`, `EDGE_BLEED 0`, `0.0pt` overfull).
   - Re-render all 150 dpi `preview_pngs/page-*.png` cleanly.
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on `paper.md` (`0 FAIL / 0 WARN`).
   - Run `aletheia audit-check --safety-scan --include-host-hygiene` on `paper.tex`, `paper.md`, `references.bib`, `METADATA.json` (`PASS`, `0` findings).
   - Verify 0 em/en dashes, 0 `/home/` paths, 0 internal ticket IDs, 0 model/vendor names across all package files.
   - Update `ALPHAXIV_PACKAGE_SUMMARY.md` (`<= 26L`) with the final SHA-256s and Wave 6 checklist.
