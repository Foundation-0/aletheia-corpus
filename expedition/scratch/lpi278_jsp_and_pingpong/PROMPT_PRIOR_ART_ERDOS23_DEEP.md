# Targeted Deep Prior-Art Verification: Erdos #23 (Remaining 6 Unchecked Sources)

Context: An initial search (`PRIOR_ART_ERDOS23_SUMMARY.md`) found no prior art (`N2`) for:
- **Theorem A:** Every graph with odd girth >= 7 (no K_3 and no C_5) satisfies `D_2(G) <= N^2 / 49` at every edge density (sharp when `7 | N` via balanced C_7 blow-up).
- **Theorem B:** Every triangle-free graph with at most `N^5 / 60000` five-cycles (`T = 10 #C_5 / N^5 <= 1/6000`) satisfies `D_2(G) <= N^2 / 25` at every edge density.
- **Order-6 Obstruction:** An explicit 38-weight order-6 flag-algebra pseudo-distribution with `F >= 93/2000 > 1/25`.

The initial audit explicitly flagged 6 unchecked items. Verify ONLY those 6 specific targets (strictly <= 10 web/gh/arXiv lookups total, finish well under 180s):
1. **EFPS 1988** (Erdos-Faudree-Pach-Spencer, "How to make a graph bipartite", JCTB 1988): check whether EFPS proves any `N^2/49` or odd-girth-7 / `C_5`-free `D_2(G)` bound, or only `N^2/18` for triangle-free and general `C_{2k+1}`-free bounds (e.g. `O(N^2 / (2k+1)^2)` or specific `k=3` constants!).
2. **Sudakov 2007** ("Making a K_4-free graph bipartite", Combinatorica 2007) and **Norin-Yepremyan** ("Making a triangle-free graph bipartite" / "Turán numbers of generalized triangles" / odd-girth max-cut or bipartiteness bounds): check exact statements for `C_5`-free / odd-girth >= 7 / small `#C_5` triangle-free graphs!
3. **`erdosproblems.com/23`** (and recent comments/updates on Erdos #23 through Dec 2026) and **`google-deepmind/formal-conjectures`** (`ErdosProblems/23.lean` or related PRs): check if anyone proved odd-girth >= 7 (`N^2/49`), a `#C_5` threshold implying `N^2/25`, or formalized them in Lean 4!
4. **`arXiv:2507.17492`** (or any 2025-2026 arXiv paper on Erdos #23 / making `C_5`-free or triangle-free graphs bipartite, e.g., by Balogh, Clemen, Lidicky, Grzesik, Janzer, Pikhurko, Sudakov, etc.).
5. **Known `{C_3, C_5}`-free / odd-girth >= 7 `D_2(G)` literature**: specifically search `"odd girth" "bipartite" "49"` or `"C_5-free" "triangle-free" "bipartite"` or `"make a" "C_5-free" "bipartite"` or `"girth" "bipartite" "n^2/49"` or `"5-cycle" "bipartite" "n^2/25"`.

## Deliverables (write both to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/`):
1. `PRIOR_ART_ERDOS23_DEEP_CHECK.md` (<= 30 lines): crisp verdict table confirming or revising `N0`/`N1`/`N2` for Theorem A, Theorem B, Order-6 Obstruction, and Lean formalization, citing exact theorem numbers/constants found in EFPS 1988, Sudakov 2007, Norin-Yepremyan, `erdosproblems.com/23`, `formal-conjectures`, and `2507.17492`.
2. Append full citations and quotes to `PRIOR_ART_ERDOS23_FULL.md` (or write `PRIOR_ART_ERDOS23_DEEP_NOTES.md` if cleaner).

Use plain ASCII punctuation (no em dashes or en dashes).
