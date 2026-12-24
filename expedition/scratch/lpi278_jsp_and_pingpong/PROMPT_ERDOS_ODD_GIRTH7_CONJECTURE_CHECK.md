# Full-Text Verification of Erdos's Odd-Girth >= 7 Bipartization Conjecture (`D_2(G) <= N^2 / 49`)

Context: Our prior-art check (`PRIOR_ART_ERDOS23_DEEP_CHECK.md`) surfaced a snippet from `arXiv:1306.5167` stating that Erdos conjectured that every graph on `(2k+1)n` vertices with odd girth `>= 2k+1` (or `>= 2k+3`? VERIFY THE EXACT INDEXING!) can be made bipartite by deleting at most `n^2` edges (i.e. `D_2(G) <= N^2 / (2k+1)^2`, where `2k+1 = 5` is Erdos #23 `N^2/25` for triangle-free graphs, and `2k+1 = 7` is `N^2/49` for `{C_3, C_5}`-free / odd-girth `>= 7` graphs!).

Your job (strictly <= 120s, fetch actual PDFs / full texts / arXiv HTML where available, NO guessing from snippets):
1. **Fetch & read `arXiv:1306.5167`** (the survey!) to quote the EXACT statement, indexing (`2k+1` vs `2k+3`), attribution (which Erdos paper?), and status (open vs proved!) of the odd-girth bipartization conjecture!
2. **Fetch & read EFPS 1988** (`https://static.renyi.hu/~p_erdos/1988-12.pdf`, Erdos-Faudree-Pach-Spencer, JCTB 1988) and **Balogh-Clemen-Lidicky 2021** (`https://arxiv.org/pdf/2103.14179` or HTML/arXiv source) to check whether EITHER paper mentions the `N^2/49` / odd-girth `>= 7` conjecture or any proven bound for `{C_3, C_5}`-free graphs!
3. **Search specifically for any proof or partial progress on `{C_3, C_5}`-free / odd girth `>= 7` bipartization (`D_2(G) <= N^2/49`)** through Dec 2026:
   - Check Erdos-Gyori-Simonovits (1992) "How many edges should be deleted to make a triangle-free graph bipartite?"
   - Check Fox-Himwich-Mani (`arXiv:2102.10220`), Norin-Yepremyan, Lidicky-Pfender, Grzesik-Janzer-Nagy, Pikhurko, Sudakov, Keevash-Sudakov, and any 2021-2026 arXiv papers matching `"49"` or `"odd girth"` or `"C_5-free"` + `"bipartite"` / `"bipartization"` / `"max-cut"`!
   - Also check `https://github.com/google-deepmind/formal-conjectures` (`ErdosProblems/23.lean`) or `erdosproblems` mirrors on GitHub for any mention of odd girth 7 or `n^2/49`!

Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/ODD_GIRTH7_STATUS_CHECK.md` (<= 35 lines) with:
- Exact quote + citation of Erdos's odd-girth bipartization conjecture (exact indexing: is `N^2/49` for odd girth `>= 7` literally a stated open conjecture of Erdos?).
- Exact best known bound in the literature for odd girth `>= 7` (`{C_3, C_5}`-free) `D_2(G)`.
- Final Law-4 verdict (`OPEN_CONJECTURE_SOLVED_N2` vs `ALREADY_PROVED_N0` vs `PARTIAL_N1`) with exact full-text receipts!

Use plain ASCII punctuation (no em dashes or en dashes).
