# LPI-274A / A2 | Law-4 prior-art audit | 2026-12-21

**Overall: retire the ordinary Brouwer inequality as a novelty target.** Kothari and Tudose (June 2026), [On Brouwer's Laplacian conjecture](https://arxiv.org/abs/2606.12197), arXiv:2606.12197v1, Theorem 3.1, prove it for ALL simple graphs and all k, using Grone-Merris-Bai for split graphs. The full proof and subsequent equality papers were located in arXiv HTML. These are preprint results.

## A. Hub peeling / k hubs

- **N0 for the inequality**, including universal vertices, arbitrary high-degree hubs and vertex covers, by Kothari-Tudose. Universal-vertex peeling itself is explicit prior art in Cooper (2021), §1, cited below.
- For k universal vertices and n > k, write G = K_k join H. The top k Laplacian eigenvalues are n, hence S_k = kn and gap_k = m(H) exactly. For k = n, gap_n = binom(n+1,2) - m >= n.
- A universal vertex alone reduces the level by one (see B). Before June 2026, this reduction was conditional on Brouwer at the residual level, except when that level was already settled.
- **N1 for the specific quantitative frame/energy estimate** in local `hub_peeling` and its high-degree corollaries: no identical degree condition or certificate inequality located in the checked texts. This limited novelty concerns proof structure or a stronger numerical estimate. The local theorem `brouwer_k_hubs` assumes at least (k+1)(k+2D) external neighbors per hub, with D bounding residual degrees. Its Brouwer conclusion is N0. Independent formalization may be worthwhile as N1.
- Near-hub / cover literature: Ganie, Alghamdi and Pirzada (2016), [On the sum of the Laplacian eigenvalues of a graph and Brouwer's conjecture](https://doi.org/10.1016/j.laa.2016.03.034), bounds via clique number, vertex-cover number and diameter.
- Ganie, Pirzada, Rather and Trevisan (2020), [Further developments on Brouwer's conjecture for the sum of Laplacian eigenvalues of graphs](https://doi.org/10.1016/j.laa.2019.11.020), further structural classes and bounds. Lu and Yang (2026), [Proofs of two conjectures on generalizations of Brouwer's Laplacian conjecture](https://arxiv.org/abs/2607.08452), proves Lew's matching and vertex-cover conjectures using the full theorem.

## B. Exact join-gap invariance

- **N0, with a necessary endpoint correction.** Cooper (2021), [Constraints on Brouwer's Laplacian Spectrum Conjecture](https://arxiv.org/abs/2003.03447), §1, arXiv:2003.03447, DOI:10.1016/j.laa.2020.12.028, explicitly gives the cone spectrum and S_k(G + K_1) = n + k + S_{k-1}(G) (where G has n vertices). His displayed identity is exactly gap preservation after rearrangement.
- Proof: write h = |V(H)| >= 1. The spectrum of K_1 join H is h+1, lambda_1(H)+1, ..., lambda_{h-1}(H)+1, 0. Since m increases by h, gap_k(K_1 join H) = gap_{k-1}(H) for 1 <= k <= h, extending gap_0(H) = m(H).
- At k = h+1 the last eigenvalue is zero: gap_{h+1}(K_1 join H) = gap_h(H)+1. Thus the literal assertion for every k >= 2 is false at this valid endpoint (e.g., H=K_1, k=2).
- Iterate for K_t join H: gap_k = gap_{k-t}(H) for t <= k <= h+t-1, t >= 1. General join spectra also appear in Chen and Zi (2025/2026), Lemma 2.1, below. Threshold graphs are built through isolating and dominating vertex operations.
- Related operation closure: Helmberg and Trevisan (2016), [Spectral threshold dominance, Brouwer's conjecture and maximality of Laplacian energy](https://arxiv.org/abs/1604.07867), DOI:10.1016/j.laa.2016.09.029, proves closure under disjoint unions and complements, hence joins; all split graphs and cographs are spectrally threshold dominated.

## C. Non-split gap 2 - sqrt(2)

- **N0 for strict positivity at each graph. N1 for the proposed asymptotic upper bound/family. N2 (candidate) for a sharp universal lower bound**, within this audit's coverage. Equality papers prove gap_k=0 iff the graph is threshold with clique number k+1 (1 <= k <= n-1). At k=n the gap is >= n. Non-split graphs therefore have gap_k>0. This gives no size-independent positive lower bound by itself.
- Critical prior family: Yirong Zheng, An Chang and Jianxi Li (2015), [On the sum of the two largest Laplacian eigenvalues of unicyclic graphs](https://doi.org/10.1186/s13660-015-0794-1), Lemma 3.3, explicitly studies Q_{a,b} = C4 with a,b pendants at opposite vertices, including Q_{p,0}. They give its characteristic polynomial and strict S_2 < m+3; Theorem 3.4 characterizes unicyclic equality (triangle with all pendants at one vertex).
- Their polynomial, specialized to Q_{p,0} with n=p+4, p>=1, is x(x-1)^(n-5)(x-2)[x^3-(n+3)x^2+(4n-2)x-2n].
- Direct consequence: cubic roots satisfy r_1>4>r_2>2>1>r_3>0 by the signs at 0,1,2,4 and infinity for n>=5. The roots sum to n+3 = m+3, so gap_2 = r_3. Dividing the cubic by n and taking n to infinity gives the two bounded roots 2 +/- sqrt(2), hence gap_2 -> 2 - sqrt(2). The exact limit was derived here from their published polynomial.
- By B, for every fixed k>=2, the induced C4 persists and gap_k(K_{k-2} join Q_{p,0}) = gap_2(Q_{p,0}). Consequently the non-split infimum is <= 2 - sqrt(2) at each such k. The combined cone construction and limit warrant at most N1.
- No explicit ordinary-Laplacian universal constant c>0, exact sharp lower bound 2-sqrt(2), or non-split family with smaller limiting gap (including 0) was located in the checked sources. This is a bounded search finding, not a proof of novelty or of the lower bound.
- A closely related result in a different spectrum: Yuan and Zhang (2026), [On the Brouwer-type Conjecture for Signless Laplacian Eigenvalues of Graphs](https://arxiv.org/abs/2609.31355), reports a positive absolute non-split gap for the signless problem (Remark 4.9). It does not establish the ordinary Laplacian constant.

## Equality, threshold and earlier Brouwer results

- Haemers, Mohammadian and Tayfeh-Rezaie (2010), [On the sum of Laplacian eigenvalues of graphs](https://doi.org/10.1016/j.laa.2009.03.038), proves k=2 and the tree bound S_k<=m+2k-1.
- Mayank (2010), [On variants of the Grone-Merris conjecture](https://pure.tue.nl/ws/files/46996128/693554-1.pdf), TU Eindhoven master's thesis, no DOI/arXiv located; split graphs, cographs and regular graphs (also cited in Cooper/Chen-Zi).
- Du and Zhou (2012), [Upper bounds for the sum of Laplacian eigenvalues of graphs](https://doi.org/10.1016/j.laa.2012.01.007), unicyclic and bicyclic cases.
- Rocha and Trevisan (2014), [Bounding the sum of the largest Laplacian eigenvalues of graphs](https://doi.org/10.1016/j.dam.2014.01.023), girth, maximum degree, matching bounds; k<=floor(girth/5).
- Helmberg and Trevisan (2015), [Threshold graphs of maximal Laplacian energy](https://doi.org/10.1016/j.disc.2015.01.025), threshold Laplacian/degree-conjugate equality and energy extrema; their 2015 preprint on spectral threshold dominance appeared in 2016 (see B).
- Chen (2018), [Improved results on Brouwer's conjecture for sum of the Laplacian eigenvalues of a graph](https://doi.org/10.1016/j.laa.2018.08.003), stronger split graph bounds, girth bound k<=floor(girth/4). Chen (2019), [On Brouwer's conjecture for the sum of k largest Laplacian eigenvalues of graphs](https://doi.org/10.1016/j.laa.2019.05.029), complement preservation and structural cases.
- Rocha (2020), [Brouwer's conjecture holds asymptotically almost surely](https://doi.org/10.1016/j.laa.2020.03.019), random graphs; Cooper (2021), cited above, further arboricity, variance, splittance and near-split results.
- Li and Guo (2022), [On the full Brouwer's Laplacian spectrum conjecture](https://doi.org/10.1016/j.disc.2022.113078), proposed equality characterization and established k=2 equality.
- Chen and Zi (2025/2026), [More on the full Brouwer Laplacian spectrum conjecture](https://arxiv.org/abs/2503.11165), published as On the full Brouwer's conjecture on Laplacian eigenvalues, DOI:10.1016/j.dam.2026.04.036. Theorems 3.2-3.5 include threshold equality, specified joins and c-cyclic equality (c=0,1,2).
- Torres and Trevisan (2024), [Brouwer's conjecture for the cartesian product of graphs](https://doi.org/10.1016/j.laa.2023.12.019); Torres and Trevisan (2026), [The Critical Index of Brouwer's conjecture](https://doi.org/10.1016/j.ejc.2025.104287), reduce to one graph-specific index and prove corona preservation.
- Lin and Wang (2025), [The preservation property of Brouwer's conjecture](https://doi.org/10.47443/dml.2024.164), edge addition preservation; Lew (2026), [An approximate version of Brouwer's Laplacian conjecture](https://arxiv.org/abs/2601.17575), universal approximate bounds.
- Cai, Chen, Yang and Zhang (2026), [The Equality Cases For the Laplacian Conjecture of Brouwer / On Full Brouwer's Laplacian Conjecture](https://arxiv.org/abs/2607.03388), arXiv:2607.03388v2; Cui and Chen (2026), [Characterizing the equality case in Brouwer's inequality for Laplacian eigenvalues](https://arxiv.org/abs/2607.17293), independent proof of full equality characterization.

## Coverage and decision

- Direct Python urllib queries: 5 arXiv and 15 OpenAlex searches (max 25 each), 306 returned records including duplicates. All arXiv queries succeeded; 5 OpenAlex queries returned HTTP 429 (threshold, S_k, Du-Zhou, Ganie-Pirzada, Helmberg-Trevisan). Targeted web lookups and references recovered important missing citations.
- HTML checked: arXiv:2003.03447, 1604.07867, 2503.11165, 2606.12197, 2607.03388, 2607.17293; Zheng et al. Lemma 3.3 directly checked. Other works mainly checked via abstracts, metadata and cited references. Berikkyzy name query returned unrelated results; no relevant paper identified. No comprehensive full-text or citation-network exhaustion.
- **Genuine N2 for LPI-274A2:** prove a sharp size-independent non-split gap lower bound (ideally strict gap_k>2-sqrt(2) for every non-split graph and valid k), or construct and prove a strictly smaller limiting non-split gap, subject to deeper priority checking.
