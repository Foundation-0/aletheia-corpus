# Focused Law-4 Prior-Art Audit (Fast 180s Budget): Erdos #23 Odd-Girth >= 7 (`N^2/49`) & `C_5`-Density (`N^5/60000`)

TIME BUDGET: 240s max. Limit yourself to at most 10-12 focused web/arXiv searches and WRITE BOTH files by 180s!

Audit ONLY these 4 concrete theorems from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/REPORT_ERDOS23.md` (read lines 1-45 ONLY):
1. **Theorem A:** Every graph with odd girth >= 7 (no $K_3$ and no $C_5$) on $N$ vertices satisfies $D_2(G) \le N^2 / 49$ at EVERY density (sharp at balanced $C_7$ blowup).
   - Check specifically: Erdős-Faudree-Pach-Spencer (1988), Sudakov (2007), Hatami-Hladký-Král'-Norine-Razborov (2013), Norin-Yepremyan, Balogh-Clemen-Lidický (2021, `arXiv:2103.14179`), `arXiv:2606.28041`, and any paper on making $C_5$-free triangle-free (or odd-girth $\ge 7$) graphs bipartite!
   - Did ANY prior paper prove $D_2(G) \le N^2/49$ for ALL odd-girth $\ge 7$ graphs (all densities), or only for dense/asymptotic graphs or weaker constants?
2. **Theorem B:** Every triangle-free graph on $N$ vertices with at most $N^5 / 60{,}000$ five-cycles ($T = 10\#C_5/N^5 \le 1/6000$) satisfies $D_2(G) \le N^2 / 25$ at EVERY density.
   - Check whether any explicit $\#C_5$-threshold theorem implying $D_2(G) \le N^2/25$ exists in the literature!
3. **Order-6 Unconditional Flag-SDP Obstruction:** Explicit 38-weight positive-integer pseudo-distribution blocking order-5/6 unconditional flag-SDP rows at `93/2000`.
4. **Zero-import Lean 4 formalization** of a 7-cut + 6-PSD-block exact rational flag-algebra proof of Theorem A + Theorem B (`Erdos23Bounds.lean`).

## Required Deliverables (WRITE BOTH IN CWD `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong`)
- `PRIOR_ART_ERDOS23_SUMMARY.md` (STRICTLY `<=30` lines, exact `N0`/`N1`/`N2` table + closest prior art + exact Lean novelty status)
- `PRIOR_ART_ERDOS23_FULL.md` (exact citations, URLs, arXiv IDs, theorem comparisons, caveats)
- Zero em dashes (`U+2014`) and zero en dashes (`U+2013`).
