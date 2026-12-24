# Full log (2026-12-21)
## Queries run
WebSearch: (1) Erdos odd girth 7 make bipartite delete n^2/49 edges conjecture; (2) erdosproblems.com/23 triangle-free bipartite n^2/25 odd girth;
(3) C_5-free max-cut bipartite subgraph odd girth 7 Balogh Clemen Lidicky; (4) arXiv 2606.28041 ... odd girth; (5) odd girth bipartite (2k+1) Erdos conjecture (2k+1)n vertices.
arXiv API: odd girth AND max cut; Erdos AND bipartite AND odd girth (0 results); pentagon AND bipartite AND triangle-free; C_5 AND bipartite AND triangle-free AND edges.
Fetches: erdosproblems.com/23, arXiv 1306.5167 (pdftotext), arXiv 2203.15764 (pdftotext), arXiv abs 1609.05712.
## Key quotes
- erdosproblems.com/23: "The best known bound is due to Balogh, Clemen, and Lidicky [BCL21], who proved that deleting at most 1.064n^2 edges suffices. In [Er92b] Erdos asks, more generally, if a graph on (2k+1)n vertices in which every odd cycle has size >= 2k+1 can be made bipartite by deleting at most n^2 edges."
- 1306.5167, Conj 14.12: "Suppose that G is a graph on (2k+1)n vertices and of odd girth at least 2k+1. Then G can be made bipartite by omitting at most n^2 edges. For the best known results here, for k=1, see Erdos, Faudree, Pach, Spencer [77] and Erdos, Gyori, Simonovits [81]." (Note: statement says "for k=1" for the triangle-free case; the file's indexing differs from the task's k=3 convention. N=7n gives n^2 = N^2/49.)
- 2203.15764: grep for "odd girth", "1/49", "pentagon" found nothing; only C_5 blow-up extremality remarks.
## Observations
- Task convention check: the task says "k=3" and 7 vertices per part, consistent with odd girth >= 2k+1 = 7 in the 1306.5167 statement.
- Search tool output was summarized by a model; claims from snippets (2103.14179, 2102.10220, 2104.06971, 2606.28041) were not verified against full text.
- Theorem B: no search or arXiv hit mentioning a C_5-count hypothesis with n^2/25.
## Unchecked
Full texts of EFPS 1988, Erdos 1986, EGS 1992; Google Scholar/Semantic Scholar citation lists; Lidicky-Pfender, Grzesik-Janzer-Nagy, Pikhurko, Norin, Sudakov, Balla-Janzer-Sudakov, Raty-Sudakov-Tomon, Wu-Yepremyan, Glock-Janzer-Joos, Kral-Volec, Liu-Ma-Wu, Zeng-Hou individual publication lists; erdosproblems forum threads; 2607.04323 (surfaced, unopened).
Also the 200s time budget and the 15-20 search target were not fully met (about 9 searches).
