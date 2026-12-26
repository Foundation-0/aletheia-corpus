# Odd-girth >= 7 bipartization (D_2(G) <= N^2/49): status check, 2026-12-21

## 1. Exact statement (arXiv:1306.5167, Simonovits et al. survey, full PDF read)
- Conjecture 14.12 (Erdos [75]): "Suppose that G is a graph on (2k+1)n vertices and of odd girth at least 2k+1.
  Then G can be made bipartite by omitting at most n^2 edges." Text says "very famous", motivated by blown-up C5 (k=2).
- Indexing is 2k+1, NOT 2k+3: N=(2k+1)n, bound N^2/(2k+1)^2. k=2 -> N^2/25 (triangle-free, odd girth >= 5).
  k=3 -> N=7n, odd girth >= 7 ({C3,C5}-free), bound N^2/49. So N^2/49 is a stated open case (as the k=3 instance).
- Survey ref [75] = P. Erdos, "Two problems in extremal graph theory", Graphs Combin. 2 (1986) 189-190.
  erdosproblems.com/23 cites it as [Er92b] and says: "asks, more generally, if a graph on (2k+1)n vertices in which every
  odd cycle has size >= 2k+1 can be made bipartite by deleting at most n^2 edges" (graph-problem-collection #58).
- Survey status line: "For the best known results here, for k = 1 [sic, i.e. triangle-free], see EFPS [77] and EGS [81]."
  Nothing is said about k>=3. Open.
- Sharpness example (my own inference, not from a source): balanced C7 blow-up, parts N/7, needs (N/7)^2 deletions.

## 2. EFPS 1988 and Balogh-Clemen-Lidicky 2021 (full texts fetched, grepped)
- EFPS (static.renyi.hu 1988-12.pdf): no occurrence of "odd girth", "49", C7 or the general (2k+1) conjecture in the text.
- BCL (arXiv:2103.14179): only the triangle-free N^2/25 conjecture (Conj. 1, 2); proves up to 1.064 n^2 style bound
  (n^2/25 for edge density ranges); no mention of 49, odd girth >= 7, or {C3,C5}-free.

## 3. Search for proofs/partial progress on odd girth >= 7
- Fox-Himwich-Mani (arXiv:2102.10220, full text grepped): only h(G,k) <= O_r(n^2/k^(r+1)) for odd girth > 2r+1 (k-colorability,
  unspecified constant); no 1/49 constant for k=2. Trivial bound only: delete <= m/2 <= N^2/8.
- Not verified: Erdos-Gyori-Simonovits 1992 (no full text fetched; survey cites it only for the triangle-free case),
  arXiv:2203.15764 (fetch returned HTML, not read), arXiv:2606.28041 (n^2/25 only, per title; fetch failed),
  formal-conjectures 23.lean (raw fetch returned no girth/49/C7 lines). One WebSearch found no source for N^2/49.
- Limits: ~1 search, no exhaustive Dec 2026 sweep; "no proof found" is not "no proof exists".

## Law-4 verdict
- Prior art: the odd-girth >= 7 case is literally a stated open Erdos conjecture (Conj. 14.12, k=3), no proof or sharp
  partial bound found in the fetched texts. Best known provable bound located: trivial N^2/8 (plus unspecified-constant
  O(N^2) type results from FHM). Verdict: no ALREADY_PROVED_N0 evidence found; status = OPEN, with no N^2/49 progress seen.
- Label: OPEN_CONJECTURE_SOLVED_N2 applies ONLY if we hold a verified proof; otherwise this stays an open problem (PARTIAL_N1 at best).
  Residual risk: EGS 1992 and 2021-26 papers not fully checked.
