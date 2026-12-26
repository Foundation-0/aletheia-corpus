# Square energy of joins: s^-(G) >= n without a dominating vertex

## 0. Summary

G is a graph on n vertices, A = P - N with P, N positive semidefinite (PSD) and PN = 0, s^+ = ||P||^2, s^- = ||N||^2 (Frobenius).

| Result | Status | Novelty |
|---|---|---|
| Theorem A: s^- >= n-1 for every cone, equality iff star or K_n | proved | **N0**: Zhang 2024, Corollary 1.11 |
| Theorem B: s^- >= n-1 for every join, equality iff star or K_n | proved | bound **N0** given the 2026 preprint below; equality statement N1 at most |
| **Theorem C: s^- >= n for every join with no dominating vertex** | proved, sharp at C4 | **N1**: not found in the sources read |
| Corollary D: min(s^+, s^-) >= n - k from a partition into k cones and any number of joins as in C | proved | N1, short consequence |

Theorems B and C settle both cone/join questions left open in `REPORT_SQUARE_ENERGY.md`. Neither settles the conjecture for all connected graphs.

**Prior art.**
- S. Zhang, *Extremal values for the square energies of graphs*, arXiv:2409.15504: the PSD-distance formula, superadditivity, the P3 deletion theorem (Lemma 1 here), the cone theorem with its equality cases, and s^± >= n - gamma(G). The open cone question was therefore already solved.
- Y. Liu, Q. Tang, S. Zhang, *The positive and negative square-energy conjecture*, arXiv:2607.18031 (July 2026): claims min(s^+, s^-) >= n-1 for **every** connected graph and reports a Lean verification. I did not check that proof, and nothing here depends on it.
- S. Akbari, H. Kumar, B. Mohar, S. Pragada, S. Zhang, arXiv:2506.07264: abstract only. It treats s^+, including s^+ >= n for some classes.

I read these through a page-reading tool, partly in summary, and made one web search. That is not a full literature review, so N1 means "not found", not "new".

## 1. Tools

**Distance formula.** s^-(G) = min ||A - X||^2 over PSD X, attained at X = P. For a vertex set S, let cost(S) be the sum of N_ij^2 over pairs (i,j) with i or j in S. The block of P on V-S is PSD, so

    s^-(G) >= s^-(G - S) + cost(S).        (1)

**Lemma 1 (Zhang, Theorem 1.10).** If U induces a P3 in G, some u in U has s^-(G) > s^-(G-u) + 1.

*Proof.* Let b, e be the entries of P on the two edges, a, c, f its diagonal (c at the centre) and d the entry on the nonedge. Suppose all three costs are at most 1. Put y = 1 - (b+e)/2. The centre gives c^2 <= 1 - 4y^2. The two ends give a^2 + f^2 + 4d^2 <= 2(1-2y^2), so (a+f+2d)^2 <= 6(1-2y^2). Testing P on (1,-t,1) gives c(a+f+2d) >= 4(1-y)^2. Hence 16(1-y)^4 <= 6(1-4y^2)(1-2y^2) <= 6(1-3y^2)^2. But 4(1-y)^2 - (5/2)(1-3y^2) = (23/2)y^2 - 8y + 3/2 has discriminant -5, and 5/2 > sqrt 6, a contradiction. By (1) the vertex of cost above 1 works. QED

(The paper checks its final polynomial inequality numerically; the discriminant argument is a hand proof.)

**Lemma 2 (heavy block).** Let G = G1 v G2, let W = {w1, w2} be nonadjacent in G1, and let D = {u} + L in G2, where L is a clique of r >= 1 vertices with the same closed neighbourhood in G, and u has no neighbour in L. For j in G2 let b_j = 1 - (P_{w1 j} + P_{w2 j})/2. Let tau_D be 4 times the sum of b_j^2 over D, and c = (P_{w1w1} + P_{w2w2} + 2P_{w1w2})/4. If cost(D) <= r+1, then 4c^2 + 2 tau_D > 4.

*Proof.* If z, z' are in L, then e_z - e_z' is an eigenvector for -1, so P kills it. So P is constant on L x L (value p), on {u} x L (value q), and on w x L. Put e = P_uu, x = b_u, y = b_z, T = 2 - tau_D, h = r(1-p) - 1. Since N = P - A and squares are convex,

    cost(D) >= e^2 + 2r q^2 + r p^2 + r(r-1)(1-p)^2 + tau_D = e^2 + 2r q^2 + h^2 + r - 1 + tau_D,

so e^2 + 2r q^2 + h^2 <= T. Put E = e + 2q + p. Then E = 1 - 1/r + (e + 2q - h/r), and Cauchy-Schwarz gives E <= 1 - 1/r + (1 + 1/r) sqrt T. Testing P on the average of W and on e_u + (1/r) sum_L e_z gives cE >= (2-B)^2 with B = x + y.

- *r = 1 or T >= 1.* Then E <= 2 sqrt T. Since B^2 <= tau_D/2, 1 - B^2 >= T/2. Also (2-B)^2 > (17/6)(1-B^2), because (23/6)B^2 - 4B + 7/6 has negative discriminant. So 2c sqrt T > (17/12)T. This forces T > 0 and 4c^2 > (289/144)T > 2T = 4 - 2 tau_D.
- *r >= 2 and T < 1.* Then E <= 2, so 4c^2 >= (2-B)^4. Here 1 < tau_D <= 2 and B^2 <= 3 tau_D/8. If tau_D < 6/5 then B < 0.7, and 1.3^4 + 2 > 4. Otherwise B < 0.87, and 1.13^4 + 12/5 > 4. QED

**Lemma 3 (structure).** Let H be a graph with no isolated vertex and G2 its complement. Call u a *support* if it has a neighbour of degree 1 in H; let L_u be the set of those neighbours and D_u = {u} + L_u. At least one holds:
1. G2 has an induced P3 containing no support;
2. G2 is a cograph;
3. H has a leaf z that is not a support, and at least two different sets D_u. These sets are pairwise disjoint, each satisfies the hypotheses on D in Lemma 2, and deleting one leaves H nonempty with no isolated vertex.

*Proof.* Assume 1 fails and let T be the non-supports. Then G2[T] is a disjoint union of cliques, so H[T] is complete multipartite or edgeless.
- *No leaves.* T is everything, so G2 is a cograph.
- *Every leaf is a support.* Leaves and supports form components K2 of H. The other components together are H[T]. So H, and hence G2, is a cograph.
- *Some leaf z is in T.* Its neighbour is a support, so z is isolated in H[T]. An edge of H[T] together with z would give an induced P3 of G2 inside T, so T is independent in H. If there is one support, H is a star and G2 is a cograph. Otherwise take supports u, u'. If u' is in L_u, then u' has degree 1 and is a support, so D_u = D_u' is a K2 component; since z is a leaf outside supports, its own support gives a different set. All sets D_u are otherwise disjoint, since a leaf has one neighbour. Leaves of u share the open neighbourhood {u} in H, so they have equal closed neighbourhoods in G2. A vertex isolated by deleting D_u would have all its neighbours in D_u, so its only neighbour would be u, and it would lie in L_u. QED

Deleting a non-support never isolates a vertex of H.

## 2. Cones and joins: s^- >= n-1

**Theorems A and B.** If G = G1 v G2 with both sides nonempty, then s^-(G) >= n-1, with equality iff G is a star or K_n.

*Proof.* Induct on n. If a side has an induced P3, delete the vertex given by Lemma 1. The side stays nonempty, so s^-(G) > (n-2) + 1. Otherwise both sides are disjoint unions of cliques and G is a connected cograph, so Theorem 5 of `REPORT_SQUARE_ENERGY.md` applies. Cones are the case |V1| = 1.

*Equality.* It fails if a side has an induced P3. Theorem C excludes graphs with no dominating vertex. For cones, the equality cases are Zhang's Corollary 1.11. QED

## 3. Joins with no dominating vertex: s^- >= n

**Theorem C.** If G is a join with n >= 2 and no dominating vertex, then s^-(G) >= n. C4 attains equality. If G is not a cograph the inequality is strict.

*Proof.* Let H1, H2 be the complements of the sides. "No dominating vertex" means that neither has an isolated vertex. Induct on n.

1. If some side is in case 1 of Lemma 3, apply Lemma 1. The deleted vertex is not a support, so G-u is in the class and s^-(G) > (n-1) + 1.
2. If both sides are cographs, so is G. Use Theorem 6 of `REPORT_SQUARE_ENERGY.md`.
3. Otherwise some side, say G2, is in case 3. Pick two disjoint blocks D, D' and a nonadjacent pair W in G1.
   - If cost(D) > |D|, then G - D is in the class, and (1) gives s^-(G) > (n - |D|) + |D| = n. The same holds for D'.
   - Otherwise Lemma 2 applies to both. By convexity cost(W) >= 4c^2 + tau_D + tau_D', which is the average of 4c^2 + 2 tau_D and 4c^2 + 2 tau_D', so **cost(W) > 4**.
     - If V1 is not W, then G - W is a join, and Theorem B gives s^-(G) > (n-3) + 4 = n+1.
     - If V1 = W, then G - W = G2 has n-2 vertices. Its vertex z (a leaf of H2) is adjacent to all others except u. So G2 - u is a cone and s^-(G2) >= s^-(G2 - u) >= n-4. Hence s^-(G) > (n-4) + 4 = n. QED

**The hypothesis is needed.** K4 minus an edge is a join with a dominating vertex, and s^- is about 3.44 < 4.

**Corollary D.** If V(G) has a partition into k sets inducing cones (single vertices allowed) and any number of sets inducing joins with no dominating vertex, then min(s^+, s^-) >= n - k. In particular k = 0 gives min(s^+, s^-) >= n, for connected or disconnected G.

*Proof.* Superadditivity, Theorems B and C, and Theorem 1 of the earlier report (s^+ >= n when both sides have at least 2 vertices). With k = gamma(G) and only cones this is Zhang's bound. QED

## 4. Extremal cases

- C4: s^- = n = 4 exactly.
- Exactly certified for **all** joins with no dominating vertex and n <= 8: C4 is the only equality case. For 5 <= n <= 8 the least value is attained by 2K1 v (K1 + K_{n-3}), with s^- - n about 0.741, 1.196, 1.512, 1.747. That this family stays extremal, or that C4 is the only equality case for all n, is **not** proved. By Theorem C any other equality case is a cograph.
- Stars and K_n: s^- = n-1 exactly.
- The approach s^- - (n-1) -> 0 for a star joined to a triangle (earlier Proposition 9) does not conflict with Theorem C: that graph is not a join.

## 5. Verification

`verify_efgw_cones_joins.py` uses `int` and `Fraction` only and checks:
- the polynomial inequalities, by discriminants and by exact Taylor bounds on cells;
- Lemma 1 on 6672 PSD sample checks and Lemma 2 on a rational grid. These are samples, not proofs;
- Lemma 3 on every H with no isolated vertex of order 2 to 7;
- the bounds for every join with n <= 7, and every join with no dominating vertex with n = 8;
- the P3 deletion gain on all joins with n <= 6, and 120 random joins of order 9 to 14;
- 12 tamper tests, each rejected for the intended reason.

Eigenvalue sums are rational enclosures. Equality cases are certified by characteristic polynomial.

`SquareEnergyConesJoins.lean` (imports Mathlib) proves over the reals the scalar form of Lemma 1, the Cauchy-Schwarz step, the scalar form of Lemma 2, and the induction arithmetic. It does **not** formalize the graphs, spectral theory, inequality (1), Lemma 3, or the cited theorems. So Theorem C is a paper proof with a machine-checked scalar core, not a machine-checked theorem.

**Dependencies.** Theorems B and C use Theorems 5 and 6 of `REPORT_SQUARE_ENERGY.md`, which are paper proofs. The equality case of Theorem A uses Zhang's paper.

## 6. Still open here

1. All equality cases of Theorem C, and the exact minimum of s^- over such joins for each n.
2. Whether s^- >= n holds for natural classes beyond Corollary D. It fails for general non-trees with a dominating vertex.
