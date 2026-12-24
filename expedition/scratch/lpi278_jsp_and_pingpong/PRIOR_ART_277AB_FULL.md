# Prior-Art and Novelty Audit: LPI-277A (Brouwer, non-split gap) and LPI-277B (square energies)

Audit date: 2026-12-21. Targets: `REPORT_BROUWER_K3.md`, `REPORT_SQUARE_ENERGY.md`.

## 0. Method, tags, and honesty notes

Tags: `N0` = already published (or an immediate corollary of a published statement); `N1` = strengthens, specializes, or re-derives a known result, or the explicit statement was not found but follows from found statements; `N2` = no prior statement found within the bounded scope below.

Search scope (bounded): web search plus fetching of arXiv abstract/HTML pages, about 25 queries and page fetches in one session. Not searched: MathSciNet, zbMATH, Google Scholar citation graphs, paywalled journal full texts. `N2` therefore means "not found in this scope", never "proved absent".

Verification levels used below:
- **V** = statement read verbatim (or in a short quotable fragment) from a fetched page.
- **S** = only seen in a model-written summary of a truncated page, or only in a search-result snippet. Treat as unverified.
- Several arXiv PDFs returned undecodable bytes; I used HTML versions when possible. Where a paper's relevant section was cut off, I say so.

Critical context discovered (changes the landscape for both reports):
1. **Brouwer's conjecture is claimed proved**: Kothari and Tudose, arXiv:2606.12197 (10 Jun 2026), "On Brouwer's Laplacian conjecture" (V: abstract, Theorem 3.1). Unrefereed as far as I could see. Several later preprints treat it as confirmed (2607.03388, 2607.08452, 2607.17293).
2. **The square-energy conjecture is claimed proved**: Liu, Tang, Zhang, arXiv:2607.18031 (20 Jul 2026), "The positive and negative square-energy conjecture" (V: Theorem 1.2, `min{s+, s-} >= n-1` for every connected graph). Unrefereed; authors report a Lean 4 formalization (S: not fetched).
3. Equality cases of both are now also claimed (Section 3 below).

Because these 2026 preprints are unrefereed, I tag "superseded" results conditionally: the tag is `N0` if the preprint is correct.

Attribution caution (Law 4): the task brief lists "Elphick-Linz, Abiad-et-al, Zhang, Liu, Wang, Du-Zhou, Mayank, Cooper, Rocha". Actual statements found are given per item; names are not credited for anything I did not see.

## 1. Bibliography actually used

| Key | Reference | URL | Level |
|---|---|---|---|
| EFGW16 | Elphick, Farber, Goldberg, Wocjan, "Conjectured bounds for the sum of squares of positive eigenvalues of a graph", Discrete Math. 339 (2016); arXiv:1409.2079 | https://arxiv.org/abs/1409.2079 | S (search snippet, Conjecture statement only) |
| ADGHHM23 | Abiad, de Lima, Desai, Guo, Hogben, Madrid, "Positive and Negative Square Energies of Graphs", Electron. J. Linear Algebra 39 (2023), DOI 10.13001/ela.2023.7827; arXiv:2303.11930 | https://arxiv.org/abs/2303.11930 | V for Sections 1 and 2; S for Sections 3 and 4 |
| EL23 | Elphick, Linz, "Symmetry and asymmetry between positive and negative square energies of graphs", arXiv:2311.11530 (v3, Apr 2024) | https://arxiv.org/abs/2311.11530 | V for first ~40k chars of 54k; no class results found |
| Z24 | S. Zhang, "Extremal values for the square energies of graphs", arXiv:2409.15504 (Sep 2024) | https://arxiv.org/abs/2409.15504 | V for abstract and Section 1; Section 4 onward S |
| AKMPZ25 | Akbari, Kumar, Mohar, Pragada, Zhang, "Refinement of a conjecture on positive square energy of graphs", arXiv:2506.07264 | https://arxiv.org/abs/2506.07264 | V Section 1; rest S |
| NZ26 | Ning, Zeng, "A Proof of a Conjecture on Positive and Negative Square Energies of Unicyclic Graphs", arXiv:2605.24668 (May 2026) | https://arxiv.org/abs/2605.24668 | V |
| LTZ26 | Liu, Tang, Zhang, "The positive and negative square-energy conjecture", arXiv:2607.18031 (20 Jul 2026) | https://arxiv.org/abs/2607.18031 | V for Sections 1 to 4.3 |
| HLW26 | Hu, Liu, Wang, "Extremal graphs for a conjecture on the square energy of graphs", arXiv:2608.17329 (18 Aug 2026) | https://arxiv.org/abs/2608.17329 | V for first ~40k of 68k chars |
| MT16 (attribution only) | Mohammadian, Trevisan, "cographs have no adjacency eigenvalue in (-1,0)"; attribution as reported in survey arXiv:2611.06981 | https://arxiv.org/abs/2611.06981 | S (search snippet; original paper not opened) |
| BN07 | Bollobas, Nikiforov, "Cliques and the spectral radius", JCTB 97 (2007) | none fetched | S (title and weakly-perfect statement only via Giacomelli's text) |
| G26 | Giacomelli, "The Bollobas-Nikiforov inequality for complete multipartite graphs, with remarks on the K4-free case", arXiv:2603.26379 (v1 27 Mar 2026, v4 18 Nov 2026) | https://arxiv.org/abs/2603.26379 | V for v3 body and v4 abstract page |
| LNW21 | Lin, Ning, Wu, "Eigenvalues and triangles in graphs", Combin. Probab. Comput. 30 (2021) 258-270 | none fetched | S |
| KT26 | Kothari, Tudose, "On Brouwer's Laplacian conjecture", arXiv:2606.12197 | https://arxiv.org/abs/2606.12197 | V (full HTML) |
| CCYZ26 | Cai, Chen, Yang, Zhang, "The Equality Cases For the Laplacian Conjecture of Brouwer", arXiv:2607.03388 (v2 10 Aug 2026) | https://arxiv.org/abs/2607.03388 | V partial (~40k of 66k chars) |
| CC26 | Cui, Chen, "Characterizing the equality case in Brouwer's inequality for Laplacian eigenvalues", arXiv:2607.17293 | https://arxiv.org/abs/2607.17293 | V |
| F24 | Filipovski, "A partial proof of the Brouwer's conjecture", arXiv:2412.12952 | https://arxiv.org/abs/2412.12952 | V |
| Lew26 | Lew, "An approximate version of Brouwer's Laplacian conjecture", arXiv:2601.17575 (Jan 2026) | https://arxiv.org/abs/2601.17575 | V abstract only |
| MAY10 | Mayank, "On variants of the Grone-Merris conjecture", Master's thesis, Eindhoven Univ. of Technology, 2010 | none (thesis) | V as a bibliography entry in KT26, F24, CC26; content not read |
| DZ12 | Du, Zhou, "Upper bounds for the sum of Laplacian eigenvalues of graphs", Linear Algebra Appl. 436(9) (2012) 3672-3683 | doi not fetched | V as bibliography entry; content not read |
| HMT10 | Haemers, Mohammadian, Tayfeh-Rezaie, "On the sum of Laplacian eigenvalues of graphs", Linear Algebra Appl. 432(9) (2010) 2214-2221 | not fetched | V as bibliography entry; content not read |
| COO21 | Cooper, "Constraints on Brouwer's Laplacian spectrum conjecture", Linear Algebra Appl. 615 (2021) 11-27; arXiv:2003.03447 | https://arxiv.org/abs/2003.03447 | V as bibliography entry; content not read |
| RT14 | Rocha, Trevisan, "Bounding the sum of the largest Laplacian eigenvalues of graphs", Discrete Appl. Math. 170 (2014) 95-103 | not fetched | V as bibliography entry (in CC26); content not read |
| HT16 | Helmberg, Trevisan, "Spectral threshold dominance, Brouwer's conjecture and maximality of Laplacian energy", arXiv:1604.07867 | https://arxiv.org/abs/1604.07867 | S (search snippet: cographs are spectrally threshold dominated; property preserved by union and complement) |

Not found in any fetched text: any attribution of a cograph result to "Wang", "Liu" (before 2026) or "Rocha" beyond RT14 above. Du-Zhou are cited by CCYZ26 for cographs (bibliography numbering inferred from a summary; level S), and Mayank (with Berndsen) by F24 for "split graphs, cographs" (V). I did not read those works, so I cannot say what each proves or at what generality.

## 2. LPI-277A (Brouwer, non-split gap) theorem-by-theorem

### A1. Universal upper bound c_k <= 2 - sqrt(2) for every k >= 2 (Theorem 4 and Corollary)

- Content: the family K_{k-2} join (C_4 plus p pendants at one vertex); gap_2 = smallest root r_3 of a cubic, which tends to 2 - sqrt(2) from above.
- Searches: "2 - sqrt 2" with Brouwer, non-split, gap, in queries on non-split gap, equality cases, k=3. No fetched text mentions the constant 2 - sqrt(2) or an infimum of the gap over non-split graphs. KT26 (V) contains neither "gap" nor "non-split". CCYZ26 and CC26 treat only exact equality.
- The ingredient "cone identity gap_{k+1}(K_1 join H) = gap_k(H)" is elementary (spectrum of a cone). I did not locate it stated in the fetched texts, but it is standard-looking and I would not call it a contribution.
- Tag: **N2** (bounded scope). The cubic computation is elementary; novelty lies in the question (infimum of the gap over non-split graphs), which appears unstudied in the scope searched.
- Interaction with new literature: since KT26 gives gap_k >= 0 for all graphs and CCYZ26/CC26 give gap_k > 0 for non-equality graphs (see A2), the true status is `0 <= c_k <= 2 - sqrt(2)` and Theorem 4 now bounds the best possible positive constant from above. Report Section 9's "open" status (is c_3 > 0?) remains open in the literature scope searched: KT26 gives no quantitative slack (V: "gap" and "strict" absent; proof chain has no stated surplus).

### A2. Non-split cographs have gap_k >= 1 for all 0 <= k <= n, sharp for 1 <= k <= n-2 (Theorem 2)

Pieces, with what was actually found:
- (a) gap_k >= 0 for cographs. Published: F24 (V) lists "split graphs [Mayank], cographs [Berndsen, Mayank]" as proven classes; CCYZ26 intro (V, short quote) says verified for "trees, unicyclic graphs, bicyclic graphs, threshold graphs, split graphs, cographs and regular graphs", citing three references that, by its bibliography (S), are HMT10, DZ12 and Berndsen. HT16 (S) says cographs are spectrally threshold dominated, closed under union and complement. Also the general theorem KT26 (V, Theorem 3.1) now covers all graphs. So gap_k >= 0 is **N0**.
- (b) Every extremal graph (gap_k = 0, 1 <= k <= n-1) is split, indeed threshold with clique number k+1: CCYZ26 Corollary 22 (V) and CC26 Theorem 1.3 (V). Both depend on KT26.
- (c) Cograph Laplacian spectra are integral (needed to upgrade `> 0` to `>= 1`). The report's own proof gets this from the join/union eigenvalue formulas; I did not find a fetched statement.
- Derivation from literature: (a) + (b) + integrality gives gap_k >= 1 for non-split cographs and 1 <= k <= n-1. This is nowhere stated in the fetched text. I searched for "non-split", "strict", "gap" in KT26 (absent), CCYZ26 (not found in verbatim part), CC26 (not discussed), F24 (not discussed).
- The report's proof is self-contained, uses only the union, complement and cone identities, and avoids Brouwer itself (its Section 2 says so). That is independent of the 2026 route.
- Sharpness examples (K_{k-1} join 2K_2, complement of 2K_2 plus isolated vertices): not found in literature scope.
- Tag: **N1** for the main inequality (the cograph case of Brouwer is N0; the uniform "+1" for non-split cographs is not stated in the texts I read but follows from found results plus integrality; the 2026 inputs are unrefereed). Sharpness statement: **N2** (bounded).
- Direct answer to the audit question: no source found in this scope proves "gap >= 1 for ALL non-split cographs and ALL k" as an explicit theorem.

### A3. Compactness theorem, hub-limit functional Phi, and l <= 1 limits >= 2 - sqrt(2) with equality only at P_3 (Theorems 6a, 6b, 6c, 7)

- No fetched text contains a configuration/limit functional, hub-blow-up compactness, or an analysis of c_k as an infimum. The nearest neighbours are Lew26 (approximate Brouwer, V abstract: `S_k - e <= max_U e(U) + (4k-2)sqrt(k)`), and the Ky Fan / projection method used in KT26 (V, Lemma 5.1: sum over edges of (P_ii + P_jj - 2P_ij - 1)). Theorem 6b's lower bound uses the same projection identity S_k = tr(PL) = sum over edges (p_u + p_v - 2P_uv); that identity is standard and appears in KT26. The compactness argument and its use are not found elsewhere.
- Theorem 6a (exact join case gap_{t+l}(K_t join H) = gap_l(H)): same elementary cone identity as in A1; not located in fetched texts, would not claim.
- Theorem 7 (l <= 1 limits have value >= 2 - sqrt(2), equality only at P_3 plus isolated vertices with Delta = 1 at the centre): no precedent found.
- Tag: **N2** (bounded). Caveat: its significance is conditional; the open Item 1 (finite non-split graphs, gap_3 >= 2 - sqrt(2)) is still open, so the compactness theorem reduces but does not settle c_3.
- Related theorem in the report, Theorem 5 (S_k <= e + 4k(k+1), hence c_k >= -7k(k+1)/2): **N0 (superseded)**. Brouwer's S_k <= e + k(k+1)/2 is KT26 Theorem 3.1 (V), and Lew26 (V abstract) gives S_k - e <= C(k,2) + (4k-2)sqrt(k) universally. KT26's own proof uses the same projection method as Theorem 5 (V, Lemma 5.6 bounds the sum of positive parts by k(k+1), exactly the shape of the report's 4k(k+1) estimate with a better constant). Before 2026 the 4k(k+1) bound may have been new; I did not check older results (e.g. the HMT10 or DZ12 universal bounds) because their texts were not read.
- Theorem 3 (c_1 = 1, via Merris' bound): not found stated; it is a k = 1 statement. Related k = 1 status is covered by the 2026 equality results (extremal means threshold with clique number 2, i.e. K_{1,n-1} plus isolated vertices). Tag **N1/N2** (n.b. quantitative `>= 1` not found; qualitative `> 0` follows from CCYZ26/CC26). I do not assert it is new.

### A4. Exact certification for all non-split graphs with n <= 10, all k (Section 8)

- No fetched text publishes a gap table over non-split graphs or the threshold 2 - sqrt(2). Any older statement that Brouwer's conjecture was checked by computer for small n (I recall such a remark in Brouwer-Haemers's book) was **not verified in this session**, so I do not cite it.
- The certified bounds are a computational artifact; the logic for k >= 4 uses the complement identity and cone identity, both elementary.
- Tag: **N2** (bounded), with the proviso that it is a finite computation, and that given KT26 the weaker statement gap >= 0 is no longer interesting, while the stronger statement `gap > 2 - sqrt(2)` for non-split n <= 10 is not in literature scope.

### A-summary of status after the literature update
The report's headline "c_3 > 0 open" and its proposed "Brouwer for non-split at k=3 would follow" are overtaken: Brouwer itself is (claimed) proved. What remains meaningful is the quantitative problem: is inf over non-split graphs of gap_k positive (conjecturally exactly 2 - sqrt(2))? No found source addresses it.

## 3. LPI-277B (square energies) theorem-by-theorem

Global status: LTZ26 Theorem 1.2 (V) states `min{s+(G), s-(G)} >= n-1` for every connected graph, with full proof text read (Sections 1 to 4.3). Hence every statement below of the form "s-(G) >= n-1 for class C" is **N0 (superseded, conditional on LTZ26)**. HLW26 Theorem 1.1 and Corollary 1.2 (V): `s+ = n-1` iff G is a tree; `s- = n-1` iff G is a tree or complete; otherwise both exceed n-1 strictly. Pre-July-2026 status is stated per item for historical priority.

### B1. Theorem 1: s+(G1 join G2) >= ab >= n-1, equality characterization

- Published: ADGHHM23 Lemma 2.4 (V): "s+(G join H) >= n-1" for non-empty G, H; Remark 1.3(2) (V): a complete bipartite spanning K_{r,n-r} gives s+ >= n-1; Corollary 2.5 (V): connected threshold graphs satisfy s+ >= n-1. Also AKMPZ25 Theorem 1.3 (V): dominating vertex and G != K_{1,n-1} implies s+ >= n; domination number <= 2 implies s+ >= n-1 (a join has domination number <= 2, an inference, not a stated join theorem).
- The stronger form `s+ >= ab` (via lambda_1(G) >= lambda_1(K_{a,b}) = sqrt(ab)) is the same spanning-subgraph argument as Remark 1.3(2). Equality `s+ = n-1 iff star` follows from HLW26 Theorem 1.1 (s+ = n-1 iff tree; a join that is a tree is a star). `s+ >= n when a, b >= 2` is a trivial algebra consequence.
- Tag: **N0** for `s+ >= n-1` on joins; **N1** for the sharper `s+ >= ab` with equality iff both sides edgeless (elementary Perron argument; not stated as such in found texts).

### B2. Lemma 3: edge-module lemma for s- on a K_{p,q} module via twin-weight trace derivative

- Search: no found text uses a smooth twin-weight deformation B_t = D_t A D_t with derivative -2 tr(N B') or a K_{p,q} module-deletion gain. ADGHHM23 and Z24 prove the related superadditivity s^{+-}(G) >= sum s^{+-}(G[V_i]) (Z24 Theorem 1.6 and Corollary 1.7, V; the report's superadditivity "Tool" is a restatement, so that tool is **N0**). Z24's Lemma 3.2 decomposes graphs into stars and cliques; the module-deletion technique is different.
- The only possible overlap: Z24 Theorem 1.10 (V): for three vertices inducing P_3, some u in U has s-(G) > s-(G minus u) + 1. This is a different inequality (vertex deletion gain >1 for P_3 triples), though in spirit similar. The report's Lemma 3 gives gain >= q or >= 2p-1 for K_{p,q} modules.
- Lemma 2 (the weighted 2-vertex spectral inequality `(N^2)_11 >= t1 t2 / 2`) is the technical core. Not found.
- Tag: **N2** (bounded), with note that its sole application in the report (Theorem 5) is now subsumed by LTZ26. Its independent value is a deletion lemma for s- with explicit gain, usable beyond cographs.

### B3. Theorems 5 and 6: s- >= n-1 for connected cographs; s- >= n for connected cographs without dominating vertex (sharp at C_4)

- Theorem 5. Before LTZ26: not found for cographs. ADGHHM23 (V, intro) cites [EFGW] for "complete q-partite graphs" (a sub-class of cographs), but states for threshold graphs only s+ (Corollary 2.5). Z24 Corollary 1.11 (V) gives s- >= n-1 (with equality iff K_{1,n-1} or K_n) for graphs with a dominating vertex, covering cones over cographs but not general cographs (e.g. complete multipartite with all parts >= 2). Z24 Theorem 1.3 gives only `n - gamma`. After LTZ26: **N0 (superseded)**. Historical tag at time of the report: would have been **N1/N2** for the cograph class beyond complete multipartite and dominating-vertex graphs; no search found it.
- Theorem 5's lemma that a cograph has no adjacency eigenvalue in (-1, 0) (Lemma 4(a)): **N0**. A survey (arXiv:2611.06981, S) attributes this to Mohammadian and Trevisan; I did not open the original. Lemma 4(b) (adding a true twin to a graph with no eigenvalue in (-1,0) raises s- by at least 1): not found; **N2** (bounded).
- Theorem 6 (`s- >= n` for connected cographs without dominating vertex, sharp at C_4): LTZ26 gives only n-1. HLW26 Corollary 1.2 gives only strict `> n-1`. Not found: a theorem giving `>= n` for this class. Note Z24 Corollary 1.9 (V): if V partitions into parts inducing bipartite graphs with at least |V_i| edges, then min(s+, s-) >= n. For a cograph with no dominating vertex this may apply for many graphs, but no found statement covers all of them. AKMPZ25 Section 1 (V): "A similar conjecture for s- does not hold, since there are many graphs (apart from K_n) with m >= n+1 and s- < n", i.e. `>= n` fails in general; the report's cograph restriction is consistent. Tag: **N2** (bounded).

### B4. Theorem 7: s- >= n for joins with matched independent partitions

- Proof uses superadditivity plus s-(K_{a,b}) = ab >= a+b for a,b >= 2.
- This is an immediate case of Z24 Corollary 1.9 (V): partition V into parts each inducing a bipartite graph G[V_i] with at least |V_i| edges, then min(s+, s-) >= n. Here each S_i union T_i induces K_{|S_i|,|T_i|} with |S_i||T_i| >= |S_i|+|T_i| edges.
- Tag: **N0** (special case of Z24 Corollary 1.9).

### B5. Theorem 8: Bollobas-Nikiforov bound and equality for complete multipartite graphs (r >= 3)

- Published: G26 (V, v3 body; v3 is superseded by v4 which "corrects errors ... equality cases"): proves `lambda_1^2 + lambda_2^2 <= 2(1-1/r) m` for K_{n_1,...,n_r}, equality for r >= 3 iff all parts equal (v3 claim). G26's own Remark 1.3 (V) says the result also follows from Bollobas-Nikiforov's theorem for weakly perfect graphs (chi = omega), which include complete multipartite graphs [BN07; attributed in the G26 text, original not opened]. The v4 comment field (V) says v1 to v3 had errors in equality cases and that equality is also attained by disjoint unions of two complete bipartite or balanced complete r-partite graphs (not complete multipartite, so no conflict with the report's scope).
- The report's proof (lambda_2 = 0, Cauchy-Schwarz plus Perron vector, `1 - sum y_c^2 <= 1 - 1/r`) matches the structure "Nikiforov spectral Turan plus lambda_2 = 0" in G26 Lemma 3.2/Theorem 2.1.
- Tag: **N0** (inequality: BN07 weakly perfect case, restated by G26; equality for complete multipartite with r >= 3 and equal parts: G26 v3, to be re-checked against v4 text which I did not read in full).

### B6. Proposition 9: star plus triangle, s- - (n-1) tends to 0

- Found: HLW26 Corollary 1.2 (V): non-tree non-complete connected graphs have strict `s- > n-1` (no quantitative gap). AKMPZ25 (V) remarks s- < n happens for many graphs. NZ26 Theorem 1.2 (V): for unicyclic graphs with cycle length k, k = 3 (mod 4) gives `s+ > n > s-`. The report's graph (star centre attached to one triangle vertex) is unicyclic with a triangle, so NZ26 gives `n-1 < s- < n` (the lower bound from HLW26 or LTZ26) but not convergence of the excess to 0.
- The assertion "excess tends to 0, so no positive constant gap exists for non-tree non-complete graphs": not found.
- Tag: **N2** (bounded). It is a short explicit computation; it complements the strictness of HLW26 by showing no uniform constant.

### B-summary on joins/cones (report's open items)
Report Section 9 items 1 and 2 (s- >= n-1 for every cone, s- >= n for joins without dominating vertex): cone case is Z24 Corollary 1.11 (V) (pre-existing, so the report's statement "open here" refers only to its own search ban); general `>= n-1` now LTZ26; `>= n` for joins with no dominating vertex remains unaddressed in found text and is false in general? Not determined: AKMPZ25's remark covers general graphs (not joins), and the C_4-type sharpness suggests the report's conjecture may hold only for cographs. I make no claim.

## 4. Gaps in this audit

1. Original texts of Mayank 2010, Du-Zhou 2012, HMT10, COO21, RT14, BN07 and Berndsen were not read; what each proves is unknown to me beyond bibliography-level citations in 2026 papers.
2. KT26, LTZ26, HLW26, CCYZ26, CC26 are arXiv preprints from Jun to Aug 2026; I found no journal reference. Their correctness is not independently verified here (LTZ26 reports a Lean formalization, not checked).
3. Parts of several fetched pages were truncated (Z24 Section 4 onward, ADGHHM23 Sections 3 and 4, CCYZ26 second half). A relevant statement could lie there. In particular Z24's summary mentions an argument on true twins and eigenvalue -1 for Corollary 1.11 (S); unverified.
4. G26 v4 full text not read; its corrected equality statement for complete multipartite graphs is taken from the abstract page only.
5. Sources listed as "S" should be confirmed before any citation in a paper.

## 5. Consolidated tag table

| Item | Statement | Tag | Key prior art |
|---|---|---|---|
| A1 | c_k <= 2 - sqrt(2), all k >= 2 | N2 | none found |
| A2 | non-split cograph gap_k >= 1 | N1 (cograph Brouwer is N0; uniform +1 derivable from CCYZ26, CC26, integrality) | F24, CCYZ26, CC26, KT26 |
| A2 | sharpness for 1 <= k <= n-2 | N2 | none found |
| A3 | compactness, Phi_l, l <= 1 limits | N2 | none found |
| A3 | S_k <= e + 4k(k+1) | N0 (superseded) | KT26 Thm 3.1, Lew26 |
| A3 | c_1 = 1 | N1/N2 | qualitative part from CCYZ26, CC26 |
| A4 | exact certificate n <= 10 | N2 (computational) | none found |
| B1 | s+ >= ab >= n-1 on joins | N0 (bound), N1 (ab form) | ADGHHM23 Lemma 2.4, Rem 1.3 |
| B2 | edge-module lemma | N2 | related: Z24 Thm 1.6, 1.10 |
| B3 | s- >= n-1 for connected cographs | N0 (superseded) | LTZ26 Thm 1.2 (pre-Jul 2026: not found) |
| B3 | cograph no eigenvalue in (-1,0) | N0 | Mohammadian-Trevisan (S) |
| B3 | s- >= n for cographs without dominating vertex | N2 | none found; HLW26 gives only `> n-1` |
| B4 | s- >= n for matched-partition joins | N0 | Z24 Cor 1.9 |
| B5 | BN bound, complete multipartite | N0 | BN07 (weakly perfect), G26 |
| B6 | star plus triangle excess tends to 0 | N2 | related: HLW26 Cor 1.2, NZ26 Thm 1.2 |
