# Codex Cloud Frontier Strike #15: Extremal Graphs $ex(n, C_4)$ / $ex(n, K_{2,3})$ / $ex(n, K_{3,3})$, Packing Designs $D(v,k,t)$, or Disjoint Golomb Rulers $H(m,k)$ World Records

## CRITICAL OUTPUT SIZE RULE (READ FIRST!)
Do ALL your C++17 `-O3` search, algebraic constructions, and exact verification inside the Cloud sandbox.
In your FINAL assistant message, output **ONLY** a compact, self-contained Markdown block of **AT MOST 6 KB** containing:
1. Exact live-table citation (exact URL + Dec 2026 published value vs your new strictly improved value).
2. Complete, exact, self-contained witness data (e.g. exact compact graph edge/adjacency encoding, exact difference-set/orbit generators, exact ruler mark tuples, or exact infinite-family formula + verification witness) so our local machine can verify every constraint in Python (`int`) and prove it in `Init`-only Lean 4.37.1 in 60 seconds!

## Mission
Avoid duplicating our already-sealed records:
- Zarankiewicz Table 4 (`z(6,20;3,5)=78`, `z(7,14;3,5)=68`) & Sadhu Conj 9.1 (`215/216`, `2/105`)
- Generalized Golomb `g=2 (n=20..21)`, `g=3 (n=19..28)` & Disjoint Golomb `H(9,13)<=134`, `H(2,24)=427`
- Brouwer `A(37..43, 8, 7)`

**Pick the HIGHEST-YIELD target below where you can shatter MULTIPLE live published world records (or settle an open exact value / infinite family) with compact exact witnesses (`<= 6 KB`):**
1. **Extremal $C_4$-free graphs $ex(n, C_4)$ or $K_{2,3}$-free / $K_{3,3}$-free / $C_6$-free graphs:**
   - Check live published tables (Garnick-Kwong-Lazebnik, Yuansheng-Rowlinson, Exoo, McKay, `Combinatorial Data` / `House of Graphs` / OEIS `A006855` for $ex(n, C_4)$ beyond $n=32$! Wait: $ex(n, C_4)$ is known exactly only up to $n \approx 32..36$, with open lower bounds for $n=33..60$!).
   - Search via C++17 simulated annealing / tabu / polarity-graph perturbations / Cayley / circulant / group-invariant graphs for strict new lower bounds on $ex(n, C_4)$ (OEIS `A006855`), $ex(n, K_{2,3})$, or $ex(n, \{C_3, C_4\})$ (girth $\ge 5$ extremal graphs, OEIS `A006856`!)!
2. **Disjoint Golomb Rulers $H(m, k)$ (extending our `H(9,13)<=134` breakthrough!):**
   - Check the live published $H(m, k)$ table (`arXiv` / Kløve / Shearer / Zhang-Ge / Drakakis / `2024-2026` papers) and smash 3–10 open entries `(m, k)` (e.g., `m=6..12, k=10..16`, or `m=2,3,4` large `k`) with exact pairwise-disjoint rulers!
3. **Dan Gordon's Packing Designs $D(v, k, t)$ (`https://www.dmgordon.org/`) or Optical Orthogonal Codes / Difference Triangle Sets:**
   - Beat live published lower bounds with compact orbit/cyclic/group-developed witnesses!

## Exactness Discipline
- Verify EVERY constraint exhaustively (`C_4`-free / `K_{s,t}`-free / distinct differences / disjointness / packing coverage) with TWO independent exact checks in the Cloud sandbox.
- Confirm strict improvement over the live Dec 2026 published table (never claim an old record!).
- Keep your FINAL message **<= 6 KB** with complete exact witnesses!
