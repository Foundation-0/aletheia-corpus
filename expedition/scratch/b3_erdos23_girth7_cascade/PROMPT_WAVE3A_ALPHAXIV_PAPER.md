You are building the complete, publication-grade **Standalone AlphaXiv Manuscript Package** for the `SOP-29 B3` Breakthrough Cascade on **Odd-Girth Bipartization (`k = 3` and `k = 4` cases of Furedi-Simonovits Conjecture 14.12, attributed to Erdos)**!

Target directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/`

STEP 1 — MANDATORY READS (READ THESE FIRST BEFORE WRITING ANY PROSE):
1. Writing style & mandatory gate (`SOP-24`):
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`
   (Follow Raz's voice, directness, causal density, zero stock AI phrasing, ZERO em dashes U+2014, ZERO en dashes U+2013, zero fluff!)
2. LaTeX template & layout requirements:
   - `[REDACTED_SECRET:unix_home_path]/Projects/math0/templates/paper.tex`
3. Verified source records in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/`:
   - `PRIOR_ART_LOCK_EGS92.md` & `PRIOR_ART_LOCK_K4_AND_GENERAL_K.md`
   - `ERDOS23_WHY_PEEL_AND_NEIGHBORS.md` & `ERDOS23_NEIGHBORS_CERT.json`
   - `BLINDED_AUDIT_K4_ASTRA.md` (CRITICAL: incorporate EVERY SINGLE P1 & P2 finding `P1.1..P1.8`, `P2.1..P2.3`, especially the exact Equality Classification Proof for `C_7`/`C_9` blow-ups, `P1.1` root-probability normalization of raw cut multipliers, `P1.2` sum over 120 orderings vs pointwise negativity, `P1.3` regularity + non-bipartite `D_2 > 0`, `P1.4` `N = 0` separation, `P2.1` target-centered mean square vs variance!)
   - `ERDOS23_DEPENDENCY_MAP.md` & `ERDOS23_PALOMAR_SPEC.md`
   - `ASTRA_META_SUMMARY.md` & `OPUS56_META_SUMMARY.md`

STEP 2 — MANDATORY SCIENTIFIC & CITATION DISCIPLINE:
- **Author of record:** `Ahraz Arifuddin` (use clean affiliation/contact matching `math0/templates/paper.tex` or `Foundation-0 / Independent Researcher`; ZERO internal ticket/SOP/CS/LPI/EXP IDs, ZERO `/home/` absolute paths, ZERO model/vendor/CLI names in the manuscript!).
- **Title & Abstract (high bar):** Catchy, clear mathematical title and self-contained abstract answering immediately: what open problem is solved, what exact sharp bounds & stability theorems are proved, why the closed-walk parity lifted flag-algebra method breaks through, what concrete problems it unlocks, and what remains open!
- **Exact Novelty & Boundary Wording (`Law 4`):**
  - Solve the **`k = 3` (`D_2(G) <= N^2/49` for odd girth `>= 7`)** and **`k = 4` (`D_2(G) <= N^2/81` for odd girth `>= 9`)** cases of the odd-girth bipartization conjecture attributed to Erdos (**Furedi and Simonovits 2013, arXiv:1306.5167, Conjecture 14.12**), sharp on balanced `C_7` and `C_9` blow-ups.
  - **NEVER** claim this solves **Erdos Problem #23 (`k = 2`, triangle-free graphs)**! Explicitly highlight that `k = 2` (`N^2/25`) and `k >= 5` (`N^2/121`, ...) remain **OPEN**.
  - **Prior art accuracy:** Cite EGS 1992 accurately (full text checked: Theorems 1 to 7 treat `k = 2` and 3-chromatic `L` in dense range, pentagonlike graphs only; Theorem 7 is the canonical edge-deletion theorem for blow-ups, NOT a monotonicity statement). **DO NOT** cite Ferudun (`arXiv:2606.28041`) as a finite-range `n <= 40` proof (v2 withdraws that claim!). Cite EFPS 1988, BCL 2021 (`arXiv:2103.14179`), BCL 2022 (`arXiv:2203.15764`), FHM 2021, AES 1974 accurately.
- **Exact Theorems to Present Clearly with Verification Status Table:**
  1. **Theorem 1 (`k = 3`, Lean 4 kernel-checked in `Foundation-0/math0` PR #309, commit `1b0c483`, 0 `sorry`, `leanchecker --fresh`):** Every finite graph `G` on `N` vertices of odd girth `>= 7` satisfies `D_2(G) <= N^2/49`, sharp on balanced `C_7` blow-ups (`N = 7m`).
  2. **Theorem 2 (`k = 4`, exact integer/rational certificate, independently refereed with 0 P0 defects; Lean 4 port pending):** Every finite graph `G` on `N` vertices of odd girth `>= 9` satisfies `D_2(G) <= N^2/81`, sharp on balanced `C_9` blow-ups (`N = 9m`), via a 4-colour 5-point lift (59,417 labelled patterns, 777 isomorphism orbits, 73 tight `C_9` orbits, 79 cuts with proper root-probability normalization per `P1.1`, 14 exact rational PSD blocks, sum over all 120 orderings per `P1.2`).
  3. **Theorem 3 (Quantitative Degree Stability & Balanced Blow-Up Uniqueness, independently refereed):** For `n in {7, 9}` and `N >= 1` (`N = 0` handled separately per `P1.4`), any `N`-vertex graph of odd girth `>= n` satisfies the target-centered mean-square degree bound `1/N * sum_v (d(v)/N - 2/n)^2 <= C_n * (1/n^2 - D_2(G)/N^2)` with `C_7 = 650` and `C_9 = 2942` (distinguishing target-centered mean square vs variance per `P2.1`). **Corollary (Equality Classification, per `P1.3`/`P1.7`):** For `N >= 1` and odd girth `>= n` (`n in {7, 9}`), `D_2(G) = N^2/n^2` holds if and only if `N` is divisible by `n` and `G` is a balanced blow-up of `C_n` (present the full rigorous short proof from `BLINDED_AUDIT_K4_ASTRA.md`, explicitly noting why `2N/n`-regularity alone admits bipartite graphs such as `K_{m,m}` while `D_2(G) = N^2/n^2 > 0` excludes them!).
  4. **Theorem 4 (Conditional Low-Pentagon Bound for Triangle-Free Graphs):** Every triangle-free `N`-vertex graph with ordered 5-cycle homomorphism count `#C_5 <= N^5/60000` (Lean 4 kernel-checked) or `#C_5 <= N^5/50500` (exact rational certificate, independently refereed) satisfies `D_2(G) <= N^2/25`, alongside the linear trade-off `D_2(G)/N^2 <= 1/49 + (2/5) S` (`S <= 12/245` gives `1/25`, slope floor `12/49`, explicitly noting `S` is not `#C_5` and stating the exact ordered-homomorphism normalization!).
  5. **Obstructions & Barriers:** Order-6 LP obstruction (`3728561333/80150983996 > 93/2000` at `k = 2` for the implemented order-6 row family, exact Python-verified), 3-colour barrier at `k = 4` (`C_7` satisfies all 3-colour rules), screening of 19 high-odd-girth graphs (closest competitor `C_13(1,5)` at `150/169`), and honest statement of open problems (`k = 2`, `k = 5`, general `k`).
  6. **Clear Verification-Status Summary Table** separating Lean 4 kernel-checked vs exact-rational independently refereed vs open!

STEP 3 — DELIVERABLES IN `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/`:
1. `paper.tex` (strictly following `[REDACTED_SECRET:unix_home_path]/Projects/math0/templates/paper.tex`: explicit `geometry` margins `1in`, `\title[Short Running Head]{Full Title}`, `\usepackage{microtype}`, `\usepackage{xurl}`, crisp tables that fit cleanly within `\textwidth` with zero overflow, zero `\sloppy`).
2. `references.bib` (complete BibTeX entries for all cited works).
3. `paper.md` (clean markdown twin matching `paper.tex`, zero em/en dashes).
4. `METADATA.json` (title, short_title, authors `["Ahraz Arifuddin"]`, categories `["math.CO"]`, abstract, keywords, artifacts/SHAs, commit `1b0c483`, status `"pre_pi_signoff_hold"`).
5. `paper.pdf` (compiled cleanly with `pdflatex` + `bibtex` + `pdflatex` x2; check `.log` for 0 undefined references/citations and 0 Overfull `\hbox`!).
6. `preview_pngs/page-*.png` rendered at 150 dpi via `pdftoppm -png -r 150 paper.pdf preview_pngs/page`.

STEP 4 — MANDATORY VERIFICATION GATES (FIX ALL ISSUES UNTIL 100% PASS!):
1. Check `paper.tex`, `paper.md`, `references.bib`, `METADATA.json` for ZERO U+2014 em dashes, ZERO U+2013 en dashes, ZERO `/home/` paths, ZERO internal ticket/SOP/CS/LPI/EXP IDs, ZERO model/vendor names!
2. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/paper.md` -> must be **0 FAIL / 0 WARN**! (Also run it on extracted prose from `paper.tex` if useful!)
3. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/pdf_layout_audit.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/paper.pdf` THREE TIMES with `python3 -I -B` -> must return bit-identical **`PASS`** (`0` `EDGE_BLEED`, `0` `OVERFULL`, `0.0pt` max overfull, margins `>= 55pt`, span `>= 0.72`, `0` undef refs/cites)! If ANY layout warning/failure occurs, adjust `paper.tex` and recompile until `pdf_layout_audit.py` passes cleanly 3x!
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/ALPHAXIV_PACKAGE_SUMMARY.md` (`<= 25` lines) recording: exact title, page count, SHA-256 of `paper.pdf`/`paper.tex`/`paper.md`/`METADATA.json`, `verify_apros_gate.py --dupes` result, `pdf_layout_audit.py` 3x verdict + key metrics, list of `preview_pngs/page-*.png`, and confirmation of zero dashes/paths/IDs/model names.
