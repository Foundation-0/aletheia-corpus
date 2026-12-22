# Law-4 Full-Text Prior-Art & Novelty Audit: Erdos #23 Odd-Girth >= 7 Sharp Bound (N^2/49) & C_5-Density Regime

Conduct a rigorous Law-4 full-text prior-art audit (web + arXiv + literature — ZERO title-memory guessing!) on the exact theorems proved in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/REPORT_ERDOS23.md` and `PINGPONG_R1_PEER1.md`:

Read lines 1-120 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/REPORT_ERDOS23.md` first to get exact theorem statements, definitions (`D_2(G)`, `N`, `#C_5`), and constants.

Then check the literature thoroughly (including Erdős-Faudree-Pach-Spencer 1988, Sudakov 2007, Hatami-Hladký-Král'-Norine-Razborov 2013, Norin-Yepremyan, Balogh-Clemen-Lidický 2021 `arXiv:2103.14179`, Lidický-Pfender, and ALL 2024-2026 arXiv preprints such as `arXiv:2606.28041` and any papers on making odd-girth >= 7 / C_5-free / triangle-free graphs bipartite!) for EVERY claim:
1. **Theorem A:** Every graph with odd girth >= 7 (no $K_3$ and no $C_5$) on $N$ vertices can be made bipartite by deleting at most $N^2 / 49$ edges ($D_2(G) \le N^2 / 49$, sharp for balanced $C_7$ blowups).
   - Has $D_2(G) \le N^2/49$ for ALL odd-girth >= 7 graphs ALREADY been proved (e.g., for all graphs vs dense graphs vs bounded density, or in Sudakov / Erdos-Faudree-Pach-Spencer / Balogh-Clemen-Lidicky / 2024-2026 arXiv)? If proved before, cite the EXACT paper, theorem number, and method (compare with our 7-cut + 6-block exact rational flag-algebra + zero-import Lean 4 certificate!). If NOT proved before (or only proved for dense/asymptotic/larger constant), tag honestly (`N0`, `N1`, or `N2`).
2. **Theorem B:** Every triangle-free graph on $N$ vertices with at most $N^5 / 60{,}000$ five-cycles satisfies $D_2(G) \le N^2 / 25$ at EVERY density.
   - Check whether any explicit $C_5$-count / $\operatorname{tr}(A^5)$ regime theorem proving $D_2(G) \le N^2/25$ exists in the literature (and compare thresholds!).
3. **Order-6 Unconditional Flag-SDP Obstruction:** Explicit 38-weight positive-integer pseudo-distribution proving no combination of unconditional order-5/6 flag-SDP rows reaches `93/2000`.
4. **Sharp Density Regime (`x >= 2/7` -> `F <= 1/49`) & `F <= 1/44` elementary proof.**

## Deliverables (in CWD `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong`)
- `PRIOR_ART_ERDOS23_SUMMARY.md` (STRICTLY `<=30` lines, exact N0/N1/N2 table + closest prior art + exact Lean/formalization novelty status)
- `PRIOR_ART_ERDOS23_FULL.md` (full citations, URLs, arXiv IDs, exact theorem comparisons, caveats)
- Zero em dashes (`U+2014`) and zero en dashes (`U+2013`).
