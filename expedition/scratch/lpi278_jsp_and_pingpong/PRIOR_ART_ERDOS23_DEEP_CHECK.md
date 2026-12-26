# Deep prior-art check: Erdos #23 (6 unchecked sources)
Limited check: 6 web searches + 1 fetch-agent run (2 pages read, 3 returned 404). Snippet-level for EFPS/Sudakov. Absence of a hit is NOT proof of absence.
Scale: N0 = in literature, N1 = partial/weaker/conjectural prior art, N2 = none found.

| Item | Verdict | Evidence |
|---|---|---|
| Thm A (odd girth>=7 => D_2<=N^2/49) | N1 (revised from N2): statement is the k=3 case of a known Erdos-type CONJECTURE; no proof found | Survey (arXiv 1306.5167 snippet): Erdos conjectured odd girth >=2k+1 graphs can be made bipartite by omitting <= n^2 edges on (2k+1)n vertices; best known results cited only for k=1 (EFPS; Erdos-Gyori-Simonovits). No k=3 proof found. |
| Thm B (#C5 <= N^5/60000 => N^2/25) | N2 | No C5-count threshold result in any source seen. |
| Order-6 obstruction (38 weights, 93/2000) | N2 | Not mentioned anywhere seen. |
| Lean formalization | N2 for A/B | formal-conjectures Erdos23 docs page lists erdos_23_n1 (5 vertices), erdos_23_n1_tight, main erdos_23 (open statement). Raw 23.lean and PRs NOT read. |

Source-by-source:
- EFPS 1988 (JCTB 45:86-98): review gives triangle-free bound max{m/2 - 2m(2m^2-n^3)/[n^2(n^2-2m)], m - 4m^2/n^2} and (1/18 - eps)n^2. No odd-girth-7 or C5-free constant seen. Full text (core.ac.uk/download/480750157.pdf) NOT read.
- Sudakov 2007 (arXiv 0706.4101): K4-free => n^2/9, tight. Nothing on odd girth. Norin-Yepremyan: could not confirm such a paper.
- Fox-Himwich-Mani (arXiv 2102.10220): Thm 1.2 h(n,k,{C3..C_{2r+1}}) < c_r n^2/k^{r+1}; Thm 1.3 C_{2r+1}-free = odd-girth case + O(n^{3/2}); for k=2 only unspecified constants c_r. No n^2/49.
- erdosproblems.com/23: page not retrieved (search did not surface it); no update info seen. Status elsewhere: open; best n^2/23.5 (BCL 2103.14179).
- arXiv 2507.17492: search returned nothing for this ID; unresolved (may be wrong ID).
- Targeted phrase searches ("odd girth" "49", C5-free bipartite): no hit.
Caveat: arXiv 2606.28041 (N^2/25 for N=5n, n<=40) is withdrawn/invalid; OEIS A389646 comment a(5k)=k^2 for k<=40 is unverified.
Recommendation: claim Thm A as "k=3 case of Erdos' odd-girth conjecture, no proof found"; read EFPS full text and Erdos-Gyori-Simonovits before asserting priority.
