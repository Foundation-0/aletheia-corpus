# Odd-girth-7 / C5-count citation sweep (OpenAlex + arXiv), run 2026-12-21

## Seeds and citing papers scanned (OpenAlex cites: filter, titles + abstracts)
- EFPS 1988 "How to make a graph bipartite" (W2167187693): 83 citing works scanned (cited_by_count 85)
- EGS 1992 "How many edges should be deleted..." (W7248120803): 1 citing work (OpenAlex record is thin)
- BCL 2021 "Max Cuts in Triangle-Free Graphs" (W3143259507): 17 citing works
- Erdos 1986 "Two problems in extremal graph theory" (W2076130582): 3 citing works (abstract missing)
Semantic Scholar not queried. arXiv API queried with 3 odd-girth / C_5 / bipartite queries.

## Keyword-matching papers inspected (girth, odd cycle, C5, pentagon, 49, bipart, max cut, flag)
- Bollobas-Gyori 2007 "Pentagons vs. triangles": max #C5 in triangle-free graphs. No D_2 bound.
- Hatami-Hladky-Kral-Norine-Razborov 2013 "On the number of pentagons in triangle-free graphs": N^5/1024 flag-algebra bound for #C5. No cut bound.
- Balogh-Clemen-Lidicky 2021 (2103.14179): triangle-free max-cut, D_2 <= N^2/23.5 (SDP/flag). Odd girth >= 7 not treated.
- Balogh-Clemen-Lidicky-Norin 2023 "Spectrum of triangle-free graphs": spectral, not odd girth 7.
- Balogh-Chen-Lidicky 2026 "Bipartite cuts in Ramsey-Turan style": K5/K6/K7-free, sublinear alpha; not girth.
- Balogh-Buczek-Grzesik-Kuc 2026, Buczek-Grzesik-Kuc 2026: K4-free balanced bipartite distance (n^2/9) and dense half. Not girth.
- Yan-Peng 2026 "Strong structural stability of C_{2k+1}-free graphs": stability for Turan-type, no D_2 bound (abstract not read in full).
- Abiad et al. 2026 (Caro-Wei bipartiteness; odd-cycle-free eigenvalues): spectral, no D_2 <= N^2/49.
- de Oliveira Neto 2026 (Erdos Prob. 23, C21 blow-ups, pentagon criteria): self-described partial, non-peer-reviewed, "does not resolve" N^2/25.
- Eriksson 2026 (Erdos Prob. 128, 1/40 n^2): triangle-free induced half; not odd girth.
- Fox-Himwich-Mani 2022, Carlson-Kolla-Li-Mani 2021, Kwan-Letzter-Sudakov-Tran 2020, Sudakov 2007, Norin-Sun 2016, Razborov 2021: triangle-free / K4-free / H-free cuts; none give odd girth >= 7 => N^2/49.
- arXiv hit: "The Erdos n^2/25 max-cut conjecture for small multiples of five..." (N^2/25 for special N only; no C5-count threshold seen, abstract not read).
- Furedi-Simonovits 2013 survey cites Erdos 1986; surveys the problem as open.

## Author check
No paper by Erdos-Gyori-Simonovits, Furedi, Gyori, Simonovits, Grzesik, Janzer, Lidicky, Pikhurko, Norin, Sudakov, Balla, Wu, Yepremyan, Hu, Ma, Hou or Zeng surfaced that proves or partially improves D_2 <= N^2/49 for {C3,C5}-free graphs, or any #C5 threshold giving N^2/25. (Authors were checked only through the citing sets above, not by per-author queries.)

## Law-4 verdict
- Theorem A (odd girth >= 7 => D_2 <= N^2/49): no prior proof found in any of ~104 citing works. Verdict: N2_OPEN_CONJECTURE_SOLVED, PROVISIONAL (k=3 case of Erdos 1986 Conj 14.12, no prior art located).
- Theorem B (#C5 <= N^5/60000 => D_2 <= N^2/25): no prior art found. Verdict: N1 (new result, not a conjecture resolution; N^2/25 conjecture itself remains open).
- Not airtight: EGS 1992 and Erdos 1986 have sparse OpenAlex citation data, and abstracts for several hits were not fully read. Before claiming, do a manual check of Furedi-Simonovits 2013 Sec. on Erdos 14.12 and erdosproblems.com #23 / odd-girth entry.
