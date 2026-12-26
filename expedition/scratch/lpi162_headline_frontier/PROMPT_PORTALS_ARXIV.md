Perform a full-text, zero-skim (`K-11`) excavation & Turn-0 domain-stripped interposition (`SOP-19`) of two new arXiv math portals for `LPI-162`:
1. `https://arxiv.org/html/2612.25674v1`
2. `https://arxiv.org/html/2612.25651v1`

Save all outputs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/portals/`. Complete in <= 280 seconds.

Steps:
1. Fetch full HTML of BOTH papers (`curl -fsSL`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/portals/` (if HTML fails or lacks appendices, also check `https://arxiv.org/abs/2612.25674` / `2612.25651` or TeX source `https://arxiv.org/src/...`). Never skim — read every theorem, main proposition, proof architecture, and open problem!
2. Extract for EACH paper:
   - Exact title, authors, submission date, arXiv categories, license, code/Lean/GitHub links (`SOP-18` nested links + `SOP-10` author public repos via `gh`/web if any).
   - Verbatim main theorems, exact constants/inequalities/operators, core proof mechanism (strip domain jargon -> Stage A->B bare operator!).
   - Explicit open problems / conjectures / bottlenecks left open by the authors.
3. Run Turn-0 domain-stripped interposition (`SOP-19`) on BOTH papers:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json > portals/interpose_25674.json
   python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json > portals/interpose_25651.json
   ```
4. Cross-pollinate BOTH papers directly against our active math frontier arsenal (inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/` file names & summaries + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/SUMMARY_SOP27_AUDIT_LPI161.md`):
   - How do `2612.25674v1` and `2612.25651v1` interact with `abc-lean` / our Universal Curvature-Rigidity Master Theorems / `HasFullNorm` / Strassen duality + Cantor diagonalization / `SelbergZerosFull.lean` / `Foundation-0/math0` / `incentre-lattices` / `continuum`?
   - **Crucial question:** Does EITHER paper unlock a **headline open problem** when braided (`SOP-22b`) with our `abc` / Master Theorem machinery? Identify concrete, falsifiable exact-operator bridges (Law 5 — ZERO vocabulary smuggling; mark honest `NO_TRANSFER` if none).
5. Write BOTH files:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/portals/SUMMARY_PORTALS_ARXIV_LPI162.md` (**STRICTLY <= 30 lines**: titles, authors, exact main theorems/operators, code/Lean links, SOP-19 pillar hits, and concrete headline-problem unlocks when braided with our `abc`/Master Theorems).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/portals/REPORT_PORTALS_ARXIV_LPI162.md` (full theorem-by-theorem excavation, nested links, author graph, interposition analysis, and concrete Wave-2 strike proposals).
   - Write a 5-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi162_headline_frontier/portals/receipt.txt`.
