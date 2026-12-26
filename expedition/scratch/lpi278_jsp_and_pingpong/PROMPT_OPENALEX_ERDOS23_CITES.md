# Forward-Citation Sweep (OpenAlex + arXiv): EFPS 1988, EGS 1992, Erdos 1986, BCL 2021

Close the remaining Law-4 prior-art gap on Theorem A (`odd girth >= 7 => D_2(G) <= N^2 / 49`, the `k = 3` case of Erdos 1986 Conjecture 14.12) and Theorem B (`#C_5 <= N^5/60000 => D_2(G) <= N^2/25`).

Run a fast, systematic API sweep (<= 120s) using Python (`urllib` against `api.openalex.org`, `export.arxiv.org`, `api.semanticscholar.org` if accessible) + targeted web searches:
1. Find the OpenAlex work IDs for:
   - Erdos-Faudree-Pach-Spencer (1988) "How to make a graph bipartite"
   - Erdos-Gyori-Simonovits (1992) "How many edges should be deleted to make a triangle-free graph bipartite?"
   - Balogh-Clemen-Lidicky (2021) "Max cuts in triangle-free graphs" (`2103.14179`)
   - Erdos (1986) "Two problems in extremal graph theory"
2. Fetch ALL citing works (titles + abstracts where available) of those 4 papers from OpenAlex (`https://api.openalex.org/works?filter=cites:<ID>&per-page=200`), and filter/inspect EVERY citing paper whose title or abstract mentions `girth`, `odd cycle`, `C_5`, `C5`, `pentagon`, `49`, `2k+1`, `bipart`, `max cut`, `max-cut`, or `flag`!
3. Also check if **Erdos-Gyori-Simonovits (1992)** (or **Furedi**, **Gyori**, **Simonovits**, **Grzesik**, **Janzer**, **Lidicky**, **Pikhurko**, **Norin**, **Sudakov**, **Balla**, **Wu**, **Yepremyan**, **Hu**, **Ma**, **Hou**, **Zeng**) has ANY paper proving or partially improving `D_2(G) <= N^2/49` for odd girth `>= 7` (`{C_3, C_5}`-free) or any `C_5`-count threshold for `N^2/25`.

Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/ODD_GIRTH7_CITATION_SWEEP.md` (<= 35 lines) summarizing:
- Exact counts of citing papers scanned for each of the 4 seed papers.
- Every matching paper found (title, year, authors, exact theorem/bound).
- Final airtight Law-4 verdict on Theorem A (`N2_OPEN_CONJECTURE_SOLVED` vs `N1` vs `N0`) and Theorem B!

Use plain ASCII punctuation (no em dashes or en dashes).
