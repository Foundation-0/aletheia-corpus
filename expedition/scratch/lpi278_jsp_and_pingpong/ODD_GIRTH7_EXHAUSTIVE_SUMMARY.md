# Odd-girth >= 7 / C_5-density Law-4 audit: SUMMARY (2026-12-21)
CAVEAT: NOT exhaustive. About 9 web searches, 4 arXiv API queries, 3 direct page/PDF fetches. Absence of hits is weak evidence only.

## Classification
- Theorem A (odd girth >= 7 => D_2 <= N^2/49): N2_OPEN_CONJECTURE_SOLVED *if* the proof is correct. This is the k=3 case of Erdos Conj. 14.12.
  No paper found that proves, disproves or even singles out k=3. Not N0/N1 on the evidence I found, but I did not rule out a hidden proof.
- Theorem B (#C_5 <= N^5/60000 => D_2 <= N^2/25): N1 (probable novelty, low confidence). No hit for any C_5-count hypothesis.
  It is a conditional version of the open n^2/25 conjecture, so it is not a solved open problem.

## Best previously known bounds found
- Triangle-free: D_2 <= N^2/23.5 (= 1.064 n^2 with N=5n), Balogh-Clemen-Lidicky 2103.14179.
  N^2/25 is known only for density <= 0.2486 or >= 0.3197 (large N), and for N=5n, n<=40 by computation (2606.28041, unrefereed).
- Odd girth >= 7: NO specific bound found. Only the trivial consequence D_2 <= (triangle-free bound) <= N^2/23.5.
  Fox-Himwich-Mani 2102.10220 gives order n^2/k^(r+1) for k-colorability, with unspecified constants. It is not the N^2/49 form.
- Max-cut surplus results (e.g. 2104.06971: C_5-free, m/2 + Omega(m^{6/7})) bound edges, not D_2 by N^2/49. They do not imply Theorem A.

## Papers/sources checked
erdosproblems.com/23 (fetched: states k=3-type general question, cites [Er92b], best known 1.064n^2; no odd-girth-7 progress),
arXiv 1306.5167 (fetched: Conj. 14.12 verbatim, no k>=3 results), 2203.15764 (fetched, text grep only: no odd girth/1/49 hit; only C_5-blowup remarks),
2103.14179 (search snippets only), 2102.10220 (snippets only), 2104.06971 (snippet), 1609.05712 (abstract: Erdos n^2/50 sparse-half problem, a different problem),
2606.28041 (snippets: n^2/25 for N=5n, n<=40), 2611.05178 (snippet: odd girth >=7 cubic weighted max-cut), 0706.4101 (K4-free n^2/9), 2307.07962 (snippet).
## Not checked (see FULL)
EFPS 1988, Erdos 1986, EGS 1992 full texts; forward citations of these; BCL follow-ups; most listed authors' recent papers; flag-algebra certificates.
