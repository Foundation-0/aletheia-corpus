You are applying the final surgical fixes from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/V2_FINAL_AUDIT_ASTRA.md` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/` so that EVERY SINGLE finding (`P0.1`, `P1.1`, `P1.2`, `P2.1`, `P2.2`, `P2.3`) is resolved cleanly.

CRITICAL NEW PUBLIC PROVENANCE (RESOLVES P0.1 100%):
We just pushed and opened **Foundation-0/math0 PR #310** (`https://github.com/Foundation-0/math0/pull/310`, branch `study/erdos23-girth9-and-why-peels`, commit **`3d77f612e5812e7621a3790a53234f0ef7e55f75`**) containing the complete, self-contained exact verifier and certificate payloads:
- `studies/erdos23-odd-girth-9-and-stability/probe_erdos23_neighbors.py` (`sha256:57a2a3248fde1badacff264c737bc87629f71e1047ab5812ba54eba9c4cc26cb`, 3-mode R4 PASS, 56/56 tamper rejection, contains all four exact integer/rational certificate payloads: `k=3`, `k=4`, `1/50500` pentagon threshold, `2/5` trade-off, plus stability linear solves `650`/`2942` and 19-graph screening!)
- `studies/erdos23-odd-girth-9-and-stability/ERDOS23_NEIGHBORS_CERT.json` (`sha256:d7747cd7af2bbb2198a492fc02cbab7af8b53675c21b28e880f3c62658b27ed1`)
Meanwhile **Foundation-0/math0 PR #309** (commit **`1b0c483d36901ba8de97d1b3a0913701347383f0`**) contains `studies/erdos23-odd-girth-7-sharp/` (Lean 4 kernel-checked `k=3` `1/49`, sharpness, `1/60000` pentagon threshold, and `verify_erdos23.py`).

STEP 1: Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/V2_FINAL_AUDIT_ASTRA.md` thoroughly (especially `P0.1`, `P1.1`, `P1.2`, `P2.1`, `P2.2`, `P2.3`)!

STEP 2: Apply ALL SIX fixes cleanly to `paper.tex`, `paper.md`, `references.bib`, and `METADATA.json`:
1. **P0.1 (Certificate Provenance):** Attribute `k=3` Lean proof & `1/60000` Lean proof strictly to PR #309 (`1b0c483...`) and attribute the `k=4` (`1/81`), `1/50500`, `2/5` trade-off, `650`/`2942` stability solves, and 19-graph screening certificates strictly to PR #310 (`3d77f612e5812e7621a3790a53234f0ef7e55f75`, `studies/erdos23-odd-girth-9-and-stability/probe_erdos23_neighbors.py` and `ERDOS23_NEIGHBORS_CERT.json`), listing BOTH PR #309 and PR #310 in `references.bib` and Table 7 with exact SHA-256s!
2. **P1.1 (Polynomial `O(eps^{1/3} N^2)` Edit-Distance Stability):** Upgrade Corollary 2 (and abstract/Table 1/§9 Open Problems) exactly per `V2_FINAL_AUDIT_ASTRA.md`: the supplied Chebyshev + shortest-odd-cycle proof proves **quantitative polynomial edit-distance stability `ed(G) = O(eps^{1/3} N^2)`** (make every step rigorous, explicit, and clean, including the `eps = 0` case and exceptional set wording for **P2.2**!), leaving ONLY the **linear rate `O(eps N^2)`** (and optimal exponent) OPEN!
3. **P1.2 (Order-6 Obstruction Witness Input):** Fix `paper.tex:486-492` so the witness input attribution matches the actual code/evidence in PR #309 (`verify_erdos23.py` / exact witness structure diagnosed in `V2_FINAL_AUDIT_ASTRA.md`) with 100% accuracy!
4. **P2.1 (Table 1 Verification Categories):** Cleanly separate verification levels in Table 1 (`Lean 4 kernel-checked (PR #309)`, `Exact rational certificate (PR #310)`, `Written proof from certified bounds`, `Exact computation (not kernel-checked)`, `Open`).
5. **P2.2 (Corollary 2 Zero-Gap & Exceptional-Set Clarity):** Explicitly handle `eps = 0` (by Corollary 1) and define the exceptional set / degree-drop accounting with zero ambiguity.
6. **P2.3 (`paper.md` Reference Parity):** Fix EVERY unresolved LaTeX equation/section/table reference in `paper.md` (especially around lines 444-451, 459, 586, and grep `paper.md` for `\[@`, `\ref`, `\eqref`, `??`, `Section []`, `Table []` -> ZERO unresolved refs!).

STEP 3: Also write a concise, `apros`-compliant Breakthrough Tracker update comment (`<= 25` lines) for `Foundation-0/math0#54` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/MATH0_TRACKER_COMMENT.md` summarizing PRs `#307`, `#308`, `#309`, and `#310` with honest verification statuses (`verify_apros_gate.py --dupes` `0F/0W`!).

STEP 4: Rebuild & Pass ALL Gates (`export PATH="$HOME/.TinyTeX/bin/x86_64-linux:$PATH"`):
1. `pdflatex` + `bibtex` + `pdflatex` x2 -> 0 Overfull boxes, 0 undefined refs/cites, 0 BibTeX warnings.
2. `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/pdf_layout_audit.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/paper.pdf` **3x bit-identical `PASS`** (`EDGE_BLEED 0`, margins `>= 55pt`, span `>= 0.72`, `0.0pt` overfull)!
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on BOTH `alphaxiv_package/paper.md` AND `MATH0_TRACKER_COMMENT.md` -> **0 FAIL / 0 WARN**!
4. `$HOME/.local/bin/aletheia audit-check --safety-scan --include-host-hygiene` on `paper.tex`, `paper.md`, `references.bib`, `METADATA.json`, `MATH0_TRACKER_COMMENT.md` -> **PASS (0 findings)**!
5. Re-render 150 dpi PNGs into `alphaxiv_package/preview_pngs/` (`rm -f preview_pngs/page-*.png && pdftoppm -png -r 150 paper.pdf preview_pngs/page`).
6. Update `alphaxiv_package/ALPHAXIV_PACKAGE_SUMMARY.md` (`<= 25` lines) with new SHA-256s, page count, checklist of P0.1 + P1.1..P1.2 + P2.1..P2.3 resolved, and all gate verdicts.

STYLE: ZERO em dashes (U+2014), ZERO en dashes (U+2013), ZERO `/home/` paths, ZERO internal SOP/LPI/EXP/CS IDs, ZERO model/vendor names!
