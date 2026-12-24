# Prior-Art Lock (Law-4): odd girth >= 9 (k=4), general k, degree-variance stability, #C_5 threshold
Run date: 2026-12-22. Extends `PRIOR_ART_LOCK_EGS92.md` (k=3 lock). Scope: D_2(G) <= N^2/(2k+1)^2 for odd girth >= 2k+1, stability near odd-cycle blow-ups, and "#C_5 <= N^5/50500 => D_2 <= N^2/25".

## 0. Bottom line (read first)
- **k=3 and k=4: NO prior proof found. Nothing is N0.** No paper from 1975 to 2026 reached by this search proves D_2 <= N^2/49 for odd girth >= 7 or D_2 <= N^2/81 for odd girth >= 9. Furedi-Simonovits (2013) Conjecture 14.12 is still listed as open, and the erdosproblems.com #23 page (fetched 2026-12-22, last edited 2026-01-18) still states the general-k question as open with "Proof claims (0)".
- **EGS 1992 full text WAS obtained this run** (it was not in the k=3 lock). It proves nothing for k >= 3 and contains no occurrence of "girth", "C_7", or any odd cycle other than the pentagon and the definition of D(G). Details in section 2. This removes the main residual risk named in the k=3 lock.
- **No paper proves an asymptotic O(N^2/k^2) form either.** The closest is FHM 2021 (O_r(n^2/k^(r+1)) for h(G,k), a different parameter: k-colourability, unspecified constants).
- **No stability / degree-variance result for odd-girth >= 7 or >= 9 bipartization was found.** Closest: EGS Theorems 4, 5, 6 (k=2 only, dense) and min-degree stability literature (different hypothesis).
- Absence of a hit is not proof of absence. Coverage limits are in section 6.

## 1. Law-4 tags (N0 = already published, N1 = new variant or conditional strengthening of known framework, N2 = new proof of a previously open case)
| Claim | Tag | Basis |
|---|---|---|
| k=3: odd girth >= 7 => D_2 <= N^2/49 | **N2, provisional** | k=3 instance of FS13 Conj. 14.12; EGS92 full text read (nothing); no 2013-2026 paper found |
| k=4: odd girth >= 9 => D_2 <= N^2/81 | **N2, provisional** | k=4 instance of same; same evidence |
| general k | not claimed | still open; do not imply |
| U-2: degree-variance stability (650 eps for n=7, 2942 eps for n=9) | **N1 to N2, provisional** | no prior stability statement for odd girth >= 7 or 9 found; EGS Thm 4 style stability exists only for k=2 and is dense-range, qualitative (exists delta for each eps) |
| U-3: #C_5 <= N^5/50500 => D_2 <= N^2/25 (triangle-free) | **N1** | conditional strengthening toward open k=2 conjecture; no prior hit; pentagon-count literature bounds counts, not D_2 |
| C_7 / C_9 balanced blow-up sharpness | folklore, no novelty claim | elementary; EGS Thm 7 gives the canonical-deletion machinery for blow-ups |

Wording rules: say "k=3 and k=4 cases of a conjecture attributed to Erdos [FS13, Conj. 14.12]". Never say "solves Erdos Problem 23" (#23 is the k=2 question, open). If a reviewer finds a prior k=3 or k=4 proof, the Lean/rational formalization would downgrade to N0 (independent formalization); I found no such proof.

## 2. EGS 1992, full text audit (item 4 of the task)
- Source: P. Erdos, E. Gyori, M. Simonovits, "How many edges should be deleted to make a triangle-free graph bipartite?", in Sets, Graphs and Numbers, Colloq. Math. Soc. Janos Bolyai 60, North-Holland 1992, pp. 239-263. zbMATH Zbl 0785.05052.
- Mirror retrieved: https://korandi.org/docs/misc/erdos_gyori_simonovits.pdf (25-page scan, OCR text layer, 4.9 MB; pages numbered 239 to 263, so the whole article). Local copy at /tmp/egs_dl/egs.pdf (not copied into the project). OCR is noisy in formulas; I read statements around the OCR damage.
- Complete theorem inventory from the text:
  - Conj. 1 (Erdos): K_3 not in G_n => D(G_n) <= n^2/25, with H_n = C_5[n/5,...,n/5] sharp. The text says it is proven for some edge-density ranges ("proven for ... (see below)") and that "the general conjecture is still open: the middle interval" of densities "is unsettled". The exact density thresholds are garbled in the OCR, so I do not quote them.
  - Conj. 2 (Erdos): D(G_n) <= c * e(G_n) type conjecture; disproved by Erdos via random construction, then Thm 1 disproves the weakened version with e >= c n^2.
  - Thm 1: for every eps>0 there are graphs, K_3-free with >= c_eps n^2 edges, with D(G_n) > (1/2 - eps) e (random-construction counterexample; sharp by D <= e/2).
  - Thm 2 (exact): K_3 not in G_n and e(G_n) > n^2/5-type threshold => there is a pentagonlike H_n with e(G_n) <= e(H_n) and D(G_n) <= D(H_n).
  - Thm 3: structural form via a greedy algorithm (pick edge xy maximizing d(x)+d(y), put remaining vertices into two classes); Thm 3 implies Thm 2.
  - Thm 4: stability: if e(H_n) - delta n^2 <= e(G_n) then G_n can be made pentagonlike by deleting <= eps n^2 edges (qualitative delta(eps)).
  - Thm 5: same for graphs with at most delta n^3 triangles and >= n^2/5 - delta n^2 edges.
  - Thm 6, 6*: replace K_3 by any fixed 3-chromatic L (or few copies of L); same conclusions. Petersen-graph remark shows containment in a pentagonlike graph can fail.
  - Thm 7 + Cor. 1, 2: canonical edge-deletion for blow-ups L_k[n_1..n_k] (symmetrization argument), used to evaluate D for pentagonlike graphs H[n_1..n_5]. (Correction to the k=3 lock: its table called Thm 7 "D_2/n^2 non-decreasing under blow-up"; the text shows Thm 7 is the canonical-deletion theorem for blow-ups. The BCL citation of Thm 7 is consistent with the blow-up reduction but the wording differs. Minor.)
- Grep results on the full text: "girth": 0 hits. "C_7", "heptagon", "2k+1": 0 hits. "odd cycle": only in the definition of D(G) ("the minimum number of edges representing all the odd cycles of G"). Only blow-up host graph beyond K_3 setting is the pentagon C_5 and general 3-chromatic L.
- Does EGS Thm 6 cover odd girth >= 7 by taking L = C_5 or L = K_3? A graph of odd girth >= 7 is K_3-free, so Thm 2/6 apply with L=K_3 but only under e >= ~n^2/5 and conclude <= n^2/25 (pentagonlike extremal), which is weaker than n^2/49 and in the wrong density range (odd girth >= 7 graphs that are far from bipartite are much sparser). Taking L=C_5 gives a "pentagonlike" conclusion that is vacuous for our question. So no overlap.
- Verdict: **EGS 1992 proves only the k=2 (pentagon) theory plus general 3-chromatic L in the dense range. Nothing for k >= 3.** This is now a text-verified statement, not summary-level.
- Related primary text read: EFPS 1988 (https://static.renyi.hu/~p_erdos/1988-12.pdf, 13 pages): grep for girth, odd cycle, C_7, pentagon, 2k+1 returns no relevant hits; its section 5 "Generalizations and open problems" concerns K_r-free and p-colourability, not odd girth.
- Still unread: Erdos, "Some of my favourite problems in various branches of combinatorics", Matematiche (Catania) 47 (1992), 231-240 [Er92b, the source erdosproblems.com cites for the general-(2k+1) question], and Erdos, "Two problems in extremal graph theory", Graphs Combin. 2 (1986) 189-190, doi 10.1007/BF01788092 [FS13 ref [75]]. These are problem statements by Erdos; they cannot contain a proof of k=3 or 4 (two-page note and a problem survey), and no citing paper claims otherwise.

## 3. Direct answers to the numbered questions
1. **D_2 <= n^2/(2k+1)^2 for odd girth >= 2k+1, any k.** None found. Checked: EGS92 (full text), EFPS88 (full text), BCL21 arXiv:2103.14179 (full text grep: no "odd girth", no "2k+1"), BCL "10 Problems for Partitions of Triangle-free Graphs" arXiv:2203.15764 (full text grep: no odd girth hits), FHM21 arXiv:2102.10220 (odd girth appears only in h(G,k) = O_r(n^2/k^(r+1)) with unspecified constants and an Alon-Kahale lower-bound construction), FS13 arXiv:1306.5167 (Conj. 14.12 open, only k=2 results cited). Searches on Grzesik, Kral, Lovasz, Volec; Lidicky, Pfender; Korandi, Kral, Pach; Beke, Janzer; Sudakov; Conlon, Fox, Sudakov; Lin, Zeng; Gao, Janzer; Wu, Yuan; Zhang; Hu, Li, Wu returned nothing on odd-girth bipartization. Note: the Grzesik-Kral-Lovasz-Volec hit was the tournaments paper (arXiv:2008.06577), unrelated. Sudakov's K_4-free paper (arXiv:0706.4101) proves n^2/9 for K_4-free, different hypothesis.
2. **FS Conj. 14.12 proved for k=3, k=4, or large k in 2013-2026?** No hit. erdosproblems.com/23 (live fetch 2026-12-22) lists "Proof claims (0)" and still states the general question as open. No 2024-2026 arXiv paper found that proves, disproves, or extends it. **No O(n^2/k^2) asymptotic version found either** (FHM exponent is k^(r+1) for colourability, not bipartization of odd-girth graphs at the (2k+1)^2 scale).
3. **Stability for odd girth >= 7 or 9 near C_7 or C_9 blow-ups.** Not found. Nearest items, all different hypotheses:
   - EGS92 Thms 4, 5, 6: k=2 only, qualitative eps/delta, dense.
   - Andrasfai-Erdos-Sos 1974 (recalled, not fetched): odd girth >= 2k+1 and min degree > 2n/(2k+1) => bipartite.
   - Messuti-Schacht; Lu-Wang arXiv:2607.04323 (2026): odd girth >= 2k+1 and min degree > 4n/(6k-1) => homomorphic to the Mobius ladder on 4k vertices. Min-degree structural, no edge-deletion count.
   - Xue arXiv:2606.07358 (2026): H-free with delta >= (2/(2g+1)+eps)n can be made bipartite by deleting O(n^(2-rho)) edges. Min-degree regime, polynomial but not sharp-constant, no degree-variance statement.
   - Chen-Li-Wang arXiv:2608.30799 (2026): odd girth + algebraic connectivity. Spectral, different.
   None uses degree variance as the stability parameter.
4. **EGS92 full text.** Retrieved from a public mirror, see section 2. Proves only k=2 and 3-chromatic-L dense results.

## 4. Other 2026 items seen (flagged, not read beyond abstract)
- Ferudun, arXiv:2606.28041 v2 (2026-06-26): about the k=2 conjecture for N=5n, n <= 40. **v2 explicitly withdraws the v1 claim** (invalid flag-algebra certificate): "for 5 <= n <= 40 the statement is unproved, though not refuted." Earlier notes citing "Ferudun finite-range" must not treat it as established. Nothing on odd girth.
- Balogh, Buczek, Grzesik, Kuc, arXiv:2605.05346: K_4-free balanced bipartite distance n^2/9 (proves a BCL conjecture). Different hypothesis; shows this group is active on the neighbouring problems and has not mentioned odd girth.
- Balogh, Chen, Lidicky, arXiv:2606.20397: Ramsey-Turan style bipartite cuts. Not odd girth.
- Steiner, arXiv:2608.02522: high-odd-girth subgraphs of high chromatic graphs. Not edge deletion counts.
- Zenodo 10.5281/zenodo.25091168 (bipartisation budgets, tied to Erdos #74) and zenodo 24764899 (Erdos #556): not related to #23. The Zenodo pages sit behind an Anubis bot challenge; metadata came from the Zenodo API.
- erdosproblems.com/23 cross-links: OEIS A389646, A387954 (small-n values for the k=2 problem).

## 5. Statement comparison for the registry
- erdosproblems.com #23 states k=2 as the main question and the general (2k+1) version as a further question from [Er92b]. FS13 gives the same general version as Conj. 14.12 with ref [75] (Erdos 1986). The two source citations differ and remain unverified at primary level.
- formal-conjectures `ErdosProblems/23.lean` (per the k=3 lock) has k=2 only; no k >= 3 statement. A Lean k=3 and k=4 statement would be new there too.

## 6. Search coverage and honest limits
- Tools used: web search (standard and extended), arXiv API (title/abstract queries over 2026-12-22 snapshot), direct PDF retrieval with pdftotext grep (EGS92, EFPS88, BCL21, BCL22, FHM21, FS13), erdosproblems.com live fetch, Zenodo API. OpenAlex full-text queries hit the free-tier rate limit (HTTP 429) after the first few calls; the OpenAlex citing-set sweep from the k=3 lock (about 104 citing works) stands but was not repeated.
- NOT accessed: MathSciNet, Google Scholar, Semantic Scholar (no API access in this session), GitHub code search (the GitHub connector failed with an authorization error), paywalled Springer text of Erdos 1986.
- arXiv API title/abstract queries are weaker than full-text queries; a result that proves k=3 inside a paper whose abstract never says "odd girth" would be missed. The multi-paper grep above covers the known canonical sources only.
- Recommended before any public claim: (a) one MathSciNet/zbMATH "odd girth" AND "bipartite" review search by a human with access; (b) one email to Simonovits or Furedi asking if 14.12 is known for any k >= 3; both are cheap.

## 7. Sources
- EGS 1992 mirror: https://korandi.org/docs/misc/erdos_gyori_simonovits.pdf ; zbMATH Zbl 0785.05052 ; EMIS summary https://emis.muni.cz/classics/Erdos/cit/78505052.htm
- EFPS 1988, JCTB 45, 86-98: https://static.renyi.hu/~p_erdos/1988-12.pdf
- Furedi-Simonovits survey, arXiv:1306.5167, Conj. 14.11 and 14.12
- BCL, Max cuts in triangle-free graphs, arXiv:2103.14179 ; BCL, 10 problems for partitions of triangle-free graphs, arXiv:2203.15764
- Fox-Himwich-Mani (FHM), Making an H-free graph k-colorable, arXiv:2102.10220
- Sudakov, Making a K_4-free graph bipartite, arXiv:0706.4101
- Lu-Wang arXiv:2607.04323 ; Xue arXiv:2606.07358 ; Chen-Li-Wang arXiv:2608.30799 ; Ferudun arXiv:2606.28041 ; Balogh-Buczek-Grzesik-Kuc arXiv:2605.05346 ; Balogh-Chen-Lidicky arXiv:2606.20397 ; Steiner arXiv:2608.02522
- Erdos problem page: https://www.erdosproblems.com/23
- Erdos 1986: doi 10.1007/BF01788092 (bibliographic record only)
