# Prior-art audit (full): Erdos #23, odd girth >= 7 and C5 density

Date: 2026-12-21. Method: web searches (WebSearch, standard mode), one arXiv API fetch for abstracts of 2606.28041, 2606.20397, 2203.15764. Search snippets and abstracts only; no paper was read in full. Source report: REPORT_ERDOS23.md lines 1-45 (Theorems A, B; Round 1 Theorems 1-3; obstruction at f=93/2000).
Scale: N0 already known, N1 partial/weaker prior art, N2 no prior art found.

## Citations found
- Erdos, Faudree, Pach, Spencer, "How to make a graph bipartite", J. Combin. Theory Ser. B 45 (1988). https://static.renyi.hu/~p_erdos/1988-12.pdf . Proves D_2 <= (1/18 - eps) N^2 for triangle-free graphs. Source of the N^2/25 conjecture (open).
- Sudakov, "Making a K_4-free graph bipartite", Combinatorica 27 (2007). arXiv 0706.4101. K_4-free: N^2/9, tight. Different problem (K_4-free, not odd girth).
- Hatami, Hladky, Kral', Norine, Razborov, "On the number of pentagons in triangle-free graphs", J. Combin. Theory Ser. A 120 (2013). Upper bound on #C5 (max (N/5)^5 * 5!/10 type blow-up count). It limits C5 from above; it does not give a D_2 bound. Not fetched here, known by title via search snippets.
- Balogh, Clemen, Lidicky, "Max Cuts in Triangle-free Graphs", arXiv 2103.14179. https://arxiv.org/pdf/2103.14179 . D_2 <= N^2/23.5 for all triangle-free; conjecture N^2/25 proved for edge density <= 0.2486 and >= 0.3197 (flag algebras). Open in the middle band.
- "The Erdos n^2/25 max-cut conjecture for small multiples of five...", arXiv 2606.28041. https://arxiv.org/abs/2606.28041 . v1 claimed a(5n)=n^2 for 1<=n<=40 via an order-10 flag certificate; abstract says the certificate is invalid and the claim is withdrawn (5<=n<=40 unproved, not refuted). No odd-girth-7 or C5-density content in the abstract.
- Bipartite cuts in Ramsey-Turan style, arXiv 2606.20397: K_5-free with sublinear independence number, 1/18. Unrelated.
- 10 Problems for Partitions of Triangle-free Graphs, arXiv 2203.15764: sparse-half variants (n^2/16). Unrelated.
- On the sum of the largest and smallest eigenvalues of odd-cycle free graphs, arXiv 2507.17492: surfaced by search, spectral; no D_2 content seen in snippet. Not read.
- Formalizing Flag Algebras in Lean, arXiv 2607.23500 (https://arxiv.org/pdf/2607.23500): Lean formalization of Razborov's method for graphs; seven Turan-type bounds incl. Mantel and the Erdos pentagon theorem; compiler checks external SDP certificates. Closest Lean prior art for the method.
- Local flag algebras, arXiv 2607.12461: Lean 4 verification of its flag-algebra implementation for a pentagon bound.
- Not found (searched): Norin-Yepremyan paper; no relevant hit surfaced, so not assessed.

## Comparison per item
1. Theorem A (odd girth >= 7, D_2 <= N^2/49, every density, sharp at balanced C_7 blowup). Status N2 under this search. No retrieved source states a bipartiteness-by-edge-deletion theorem for odd girth >= 7 or C5-free triangle-free graphs, dense or otherwise. The heuristic extremal graph (C_7 blowup, (N/7)^2 = N^2/49) is natural, so a conjectural statement may exist in the EFPS/Erdos problem literature without being proved; this was not checked in full text. Weaker known: only the triangle-free 1/18 (EFPS) and 1/23.5 (BCL) bounds, which apply to odd girth 7 trivially. Caveat: I did not read EFPS or Sudakov full text; either could contain an odd-girth remark.
2. Theorem B (#C5 <= N^5/60000 => D_2 <= N^2/25). Status N2. No explicit C5-count threshold theorem found. HHKNR gives the max C5 count only. Note the BCL density tails already prove N^2/25 for density <=0.2486 or >=0.3197, so B is new only in the middle band for low-C5 graphs.
3. Order-6 flag-SDP obstruction (38-weight positive-integer pseudo-distribution, 93/2000). Status N2. Nothing found. Related warning: 2606.28041 withdrew an order-10 certificate claim.
4. Lean 4 formalization (zero-import, 7 cuts + 6 PSD blocks, Erdos23Bounds.lean). Status: N2 for these theorems (no Lean proof of any Erdos #23 bound found; the formal-conjectures repo and erdosproblems.com were not searched). Method is N1: 2607.23500 and 2607.12461 already check flag-algebra certificates in Lean. Zero-import (no Mathlib) feature was not compared against those works.

## Caveats
- About 9 searches. Search tool is US-only and snippet-based. Absence of hits is weak evidence.
- Not verified: contents of the Norin-Yepremyan work, 2507.17492, full texts of EFPS, Sudakov, HHKNR.
- The source report itself says no literature search was done and priority is not claimed; this audit does not change that beyond "no prior art found".
- Next steps: read EFPS 1988 and Sudakov 2007 for odd-girth statements; search erdosproblems.com/23 and the formal-conjectures repository; search "odd girth" + "bipartite" + "Kneser/blowup" variants.
