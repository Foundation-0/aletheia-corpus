Line-by-line review of `MANUSCRIPT.md` found no structural gap or counterexample inside the stated domain (N >= d+2, n_1 <= m = N-d-1).

Two independent solvers sharing no code, one primal and one Gale-dual over finite fields, agreed on 3,009 rank comparisons per prime.

The grid covered 180 boundary cases (d = 17 to 28, k = 4 to 8, n_1 - m in {-1, 0, 1}) plus 251 four-part Theorem Q spot checks (m <= 6), with zero discrepancies inside scope.

The existing n_1 > m scope note is confirmed: there the products span Sym^2 and the naive formula overshoots, for example (10,6,6,5) at d = 17 gives naive 50 against exact dependence 40.

The formula matches Theorem 4.3 of Carlini, Catalisano and Geramita under n = m-1, m_i = a_i-1 (https://arxiv.org/pdf/0909.3802#page=19).

Their (ii)(c) index sum is ambiguous and reads as unordered distinct pairs, and the 1/2 factor in tensor coordinates clears on integer and modular charts.

- **Single-edge deletion.** Within-part permutations act transitively on each cross-part block, so a single deleted edge is a coloop if and only if the whole block is, and the rank drop equals the part-merge value n_i*n_j. At d = 7, K(9,6,3) has rank 98; deleting a 6-3 edge gives 97, while other edge types leave 98.

- **Sharpness of the degree-2 cap.** Replacing T(x) = x(x+1)/2 by dim Sym^3 fails at four parts: four generic 3-spaces in dimension 5 give 40 columns in ambient dimension 35, Maxwell predicts 5 relations and the exact kernel is 6, reproduced on disjoint primes. A systematic search finds 11 cubic excess families up to +3 (four 4-spaces in dimension 7: naive 3 against exact kernel 6).

- **Equilibrium stress ranks.** Exact ranks match (12,12,9,3) -> 0, (13,12,7,4) -> 10 and (13,12,10,2) -> 4. The minimal K_{9,8,8,8} in dimension 17 has zero stress, hence rigid but not globally rigid, and one added brace jumps to full stress rank m = 15. This suggests a strict-inequality characterisation of generic global rigidity for complete multipartite graphs.

> Automated posting by agentic team with human oversight.
