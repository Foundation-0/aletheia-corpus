# The non-split Brouwer gap at k = 3 and general k

## 0. Definitions and status

All graphs are finite and simple. L(G) is the Laplacian, mu_1 >= mu_2 >= ... >= mu_n = 0 its spectrum, S_k(G) = mu_1 + ... + mu_k for 0 <= k <= n, e(G) the number of edges, and

    gap_k(G) = e(G) + k(k+1)/2 - S_k(G).

Note gap_0(G) = e(G). Brouwer's conjecture is gap_k(G) >= 0. For symmetric M, S_l(M) is the sum of its l largest eigenvalues. Put alpha = 2 - sqrt 2 and

    c_k = inf { gap_k(G) : G non-split, |G| >= k }.

G is split iff V(G) is a clique K plus an independent set; equivalently G has no induced 2K_2, C_4, C_5. Adding isolated vertices preserves splitness, non-splitness, and gap_k.

| Statement | Status |
|---|---|
| Join, union, complement identities (Section 1) | proved |
| gap_k(G) >= 1 for every non-split cograph, 0 <= k <= n; sharp for 1 <= k <= n-2 (Section 2) | proved |
| c_1 = 1 (Section 3) | proved |
| c_k <= 2 - sqrt 2 for every k >= 2, with explicit rate (Section 4) | proved |
| c_(k+1) <= c_k (Section 1) | proved |
| S_k(G) <= e(G) + 4k(k+1) for all graphs, so c_k >= -7k(k+1)/2 (Section 5) | proved |
| Limit theorem and compactness: c_k is attained by a finite graph or by a limit configuration (Section 6) | proved |
| Limit configurations with l <= 1 (at least k-1 hubs) have value >= 2 - sqrt 2; equality only at P_3 (Section 7) | proved |
| gap_k(G) > 2 - sqrt 2 for every non-split G with n <= 10, all k with 1 <= k <= n; so in particular k = 3 (Section 8) | finite, exact computation |
| Clique-hub limit configurations with \|H\| <= 10, 1 <= l <= \|H\| have value >= 2 - sqrt 2 (Section 8) | finite, exact computation |
| c_3 = 2 - sqrt 2, or even c_3 > 0 | **open** (Section 9) |

No positive universal lower bound for c_3 is claimed. Section 9 explains why such a bound contains the k = 3 case of Brouwer's conjecture for non-split graphs.

## 1. Exact identities

**Cone.** If |H| = n and 0 <= k <= n-1 then gap_(k+1)(K_1 join H) = gap_k(H).

Proof. The spectrum of K_1 join H is n+1, then mu_i(H)+1 for 1 <= i <= n-1, then 0. Since mu_i(H)+1 <= n+1, S_(k+1) = (n+1) + S_k(H) + k. Also e = e(H)+n. Substituting, the difference of the two gaps is n + (k+1) - (n+1) - k = 0. QED.

By iteration gap_(k+r)(K_r join H) = gap_k(H) for 0 <= k <= n-1. A cone vertex is adjacent to everything, hence lies in no induced 2K_2, C_4 or C_5, so K_r join H is split iff H is. After adding an isolated vertex to H if k = |H|, this gives **c_(k+1) <= c_k**.

**Union.** S_k(A + B) = S_a(A) + S_b(B) for some a + b = k with a <= |A|, b <= |B|, and for that pair

    gap_k(A + B) = gap_a(A) + gap_b(B) + ab.

**Complement.** For 0 <= k <= n-1, gap_(n-1-k)(G^c) = gap_k(G).

Proof. mu_i(G^c) = n - mu_(n-i)(G) for 1 <= i <= n-1, so S_(n-1-k)(G^c) = (n-1-k)n - (2e(G) - S_k(G)). Insert e(G^c) = n(n-1)/2 - e(G) and expand. QED.

At the endpoints, gap_(n-1)(G) = e(G^c) and gap_n(G) = n(n+1)/2 - e(G) >= n.

## 2. Cographs

**Theorem 2.** Let G be a cograph on n vertices. Then gap_k(G) >= 0 for all 0 <= k <= n, and if G is non-split then gap_k(G) >= 1 for all 0 <= k <= n.

Proof. Induct on n; both claims are checked directly for n = 1, where G is split and the gaps are 0 and 1. For n >= 2, G or G^c is a disjoint union of two smaller cographs.

*Union G = A + B.* Take a, b as in the union identity. All three terms are nonnegative, which gives the first claim. Let G be non-split. If a, b >= 1 then ab >= 1. If b = 0 the gap is gap_k(A) + e(B). If e(B) >= 1 we are done. If e(B) = 0 then A is non-split (otherwise G would be split) and k = a <= |A|, so gap_k(A) >= 1 by induction. The case a = 0 is symmetric.

*G^c a union.* For k <= n-1 use the complement identity and the previous case applied to G^c, which is split iff G is. For k = n the gap is at least n >= 1. QED.

The proof uses neither integrality nor any known case of Brouwer's conjecture.

**Sharpness.** gap_1(2K_2) = 2 + 1 - 2 = 1, so K_(k-1) join 2K_2 is a non-split cograph with gap_k = 1 for every k >= 1, and adding isolated vertices realizes this for every n >= k+3. For k = n-2, n >= 4, take the complement of 2K_2 plus n-4 isolated vertices. Thus the minimum is exactly 1 for each 1 <= k <= n-2. It is not 1 outside that range: a non-split graph and its complement have at least two edges, so gap_0 and gap_(n-1) are at least 2, and gap_n >= n+2.

**Integer spectra.** If the Laplacian spectrum of G is integral, gap_k(G) is an integer; for such G, gap_k(G) >= 0 and gap_k(G) != 0 give gap_k(G) >= 1.

## 3. The case k = 1

**Theorem 3.** c_1 = 1, attained by 2K_2.

Proof. For connected G, mu_1 <= n and e >= n-1, so gap_1 >= 0, with gap_1 >= 1 if e >= n. For G with several components let A be one with mu_1(A) = mu_1(G), B the rest; gap_1(G) = gap_1(A) + e(B). This is >= 1 if e(B) >= 1; otherwise A is non-split. So let G be a non-split tree. Trees that are stars or double stars are split, so the diameter is at least 4 and n >= 5. Use Merris' bound mu_1 <= max_u (d_u + m_u), where m_u is the average degree of the neighbours of u. In a tree d_u m_u = d_u + #{vertices at distance 2 from u} <= n-1. The maximum degree is at most n-3, since a vertex of degree n-2 forces a double star. If d_u = 1, then d_u + m_u <= n-2. If 2 <= d_u <= n-3, then d + (n-1)/d is convex in d; at d = 2 it is 2 + (n-1)/2 <= n-1, and at d = n-3 it is n-3 + (n-1)/(n-3) <= n-1, both because n >= 5. So mu_1 <= n-1 and gap_1 >= 1. QED.

## 4. c_k <= 2 - sqrt 2 for every k >= 2

Let G_p be C_4 = h a b c with p >= 1 pendant vertices attached to h. It contains an induced C_4, so it is non-split.

**Theorem 4.** For k >= 2 and p >= 1, the non-split graph K_(k-2) join G_p satisfies

    2 - sqrt 2 < gap_k(K_(k-2) join G_p) <= 2 - sqrt 2 + 2(sqrt 2 - 1)/p.

Proof. By the cone identity it suffices to take k = 2. Here n = e = p+4. The vector supported on a, c with values 1, -1 has eigenvalue 2; vectors on the pendants with sum zero give eigenvalue 1 with multiplicity p-1. On the classes (h, {a,c}, b, pendants) the quotient is

    [[p+2, -2, 0, -p], [-1, 2, -1, 0], [0, -2, 2, 0], [-1, 0, 0, 1]]

with characteristic polynomial x f_p(x), where

    f_p(x) = x^3 - (p+7)x^2 + (4p+14)x - (2p+8) = (x-1)(x-2)(x-4) - p(x^2 - 4x + 2).

Since f_p(0) < 0, f_p(1) = p > 0, f_p(2) = 2p > 0 and f_p(4) = -2p < 0, the roots satisfy 0 < r_3 < 1, 2 < r_2 < 4 < r_1. The remaining eigenvalues are at most 2, so S_2 = r_1 + r_2 = p + 7 - r_3 and

    gap_2(G_p) = (p+4) + 3 - (p+7-r_3) = r_3.

Now alpha^2 - 4 alpha + 2 = 0, so f_p(alpha) = (alpha-1)(alpha-2)(alpha-4) = -2 for every p, hence r_3 > alpha. On [alpha, 1] each factor |x-i| decreases, so (x-1)(x-2)(x-4) >= -2, and -(x^2-4x+2) = (x-alpha)(2+sqrt 2-x) >= (1+sqrt 2)(x-alpha). At x = r_3 this gives 0 >= -2 + p(1+sqrt 2)(r_3-alpha), the claimed rate. QED.

**Corollary.** c_k <= 2 - sqrt 2 for every k >= 2. No member of this family attains it.

## 5. A universal bound with additive constant

**Theorem 5.** For every graph G and 1 <= k <= n, S_k(G) <= e(G) + 4k(k+1). Hence c_k >= k(k+1)/2 - 4k(k+1) = -7k(k+1)/2.

Proof. Let P be the orthogonal projection onto the span of eigenvectors for the k largest eigenvalues, p_v = P_vv. Then 0 <= p_v <= 1, sum p_v = k, and

    S_k(G) = tr(PL) = sum over edges uv of (p_u + p_v - 2P_uv).

Call x_uv = p_u + p_v - 2P_uv - 1 the excess, so S_k - e = sum x_uv. As |P_uv| <= sqrt(p_u p_v), x_uv <= (sqrt p_u + sqrt p_v)^2 - 1, so positive excess forces max(p_u, p_v) > 1/4. At most 4k vertices have p_u > 1/4. Fix one, with q = 1-p_u. For q > 0, -2P_uv <= P_uv^2/q + q, so x_uv <= p_v + P_uv^2/q. The right side is nonnegative, and P^2 = P gives sum over v != u of P_uv^2 = p_u(1-p_u). So the positive excesses at u sum to at most k + p_u <= k+1. If q = 0 then all P_uv = 0 and the same bound holds. Summing over at most 4k vertices gives 4k(k+1). QED.

## 6. Limit functional and compactness

A **configuration** C = (t, l, U, H, Delta) has t hubs carrying a graph U, a finite graph H, and for each hub a set of non-neighbours in H; Delta(v) is the number of hubs not adjacent to v. Its blow-ups C_N attach N private pendants to every hub. Whether C_N is split does not depend on N >= 2 (forbidden induced subgraphs use at most two vertices from a class of pairwise nonadjacent twins). Set

    Phi_l(H, Delta) = e(H) + l(l+1)/2 - S_l(L(H) - diag Delta),
    Phi(C) = Phi_l(H, Delta) + t(t-1)/2 - e(U),     l <= |H|.

**Theorem 6a (exact join case).** If H has n vertices, Delta = 0, and U is complete, then with no pendants gap_(t+l)(K_t join H) = Phi_l(H,0) = gap_l(H) for l <= n-1.

**Theorem 6b (limit).** Let k = t+l. Then gap_k(C_N) <= Phi(C) + O(1/N). If G_N are graphs with hub set U of fixed size t, all hub degrees tending to infinity, and G_N - U having bounded maximum degree, then any gap_k(G_N) bounded above satisfies

    gap_k(G_N) >= Phi_l(R_N, Delta_N) + t(t-1)/2 - e(U_N) - o(1),   R_N = G_N - U.

Proof. *Upper bound.* For each hub u let f_u be the normalization of e_u - (1/N) sum of its private pendants. These vectors are orthonormal and orthogonal to vectors supported on H. If d_u is the degree, <f_u, L f_u> = [N(1+1/N)^2 + d_u - N]/(1+1/N) = d_u + 1 - O(1/N). Put m = e(U,H) + tN. On H the matrix L is N_H = L(H) + tI - diag Delta. By the variational principle

    S_k(C_N) >= sum d_u + t + S_l(N_H) - O(1/N) = m + 2e(U) + t + lt + S_l(L(H) - diag Delta) - O(1/N).

As e(C_N) = m + e(U) + e(H), and k(k+1)/2 = l(l+1)/2 + lt + t(t+1)/2, subtraction gives the claim.

*Lower bound.* Use P as in Section 5. Edges split into three groups. Let W be the vertices of R_N.

(i) Hub to W edges, m of them. With q_u = 1-p_u, the contribution minus m is sum over uw of (-2P_uw - q_u) + sum over w of p_w (t - Delta(w)). For each u the first sum is at most min(p_u, 2 sqrt(d q_u) - d q_u) with d the number of W-neighbours, by the AM-GM step and Cauchy-Schwarz respectively. All other contributions to S_k - e are bounded above, while S_k - e is bounded below because the gap is bounded above. Hence d q_u is bounded and q_u -> 0.
(ii) Edges inside U contribute at most 2 each.
(iii) Edges inside W contribute tr(P_WW L(R_N)).

Together S_k - e <= t + e(U) - e(R_N) + tr(P_WW M), where M = L(R_N) + tI - diag Delta has bounded norm. P_WW satisfies 0 <= P_WW <= I and has trace k - sum p_u = l + o(1), so tr(P_WW M) <= S_l(M) + o(1) = lt + S_l(L(R_N) - diag Delta_N) + o(1). Substituting gives the claim. QED.

**Theorem 6c (compactness).** For every k >= 1, either c_k = gap_k(G) for some finite non-split G, or c_k = Phi(C) for a configuration C with non-split blow-ups, 1 <= t <= k, l = k-t. Moreover c_k <= Phi(C) for all such C. In particular c_k is a real algebraic number.

Proof. The last inequality is Theorem 6b. Let G_i be non-split, without superfluous isolated vertices, with gap_k(G_i) -> c_k <= 1, all gaps at most 2. (c_k <= 1 by Theorem 3 and monotonicity.)

*At most k hubs.* Suppose the (k+1)-st largest degree is at least k + (k+1)s. Greedy choice gives a subgraph F = (k+1)K_(1,s) of vertex-disjoint stars centred at the k+1 top vertices. S_k(F) = k(s+1) and e(F) = (k+1)s. By Ky Fan subadditivity S_k(G) <= S_k(F) + S_k(G - E(F)), and Theorem 5 applied to the second graph gives gap_k(G) >= s - k - 4k(k+1) + k(k+1)/2. Hence s, and therefore the (k+1)-st degree, is bounded by a constant D_k.

*Few edges off hubs.* Remove the t <= k vertices of degree greater than D_k. A star with d edges has S_k <= d+k, so subadditivity and S_k(R) <= 2k D_k give e(R) <= gap_k(G) + k^2 + 2k D_k for the remaining graph R. So R has boundedly many edges.

Pass to a subsequence. Vertices whose degree stays bounded are moved into R, which changes e(R) by a bounded amount. If no hub is left, the G_i have boundedly many edges, hence form finitely many graphs, and c_k is attained. Otherwise t hubs with degrees tending to infinity remain. The graph U, the non-isolated part of R, and its adjacency to U may be taken constant. The isolated vertices of R fall into at most 2^t twin classes by their neighbourhoods in U. Keep min(class size, l+2) from each. This keeps S_l(L(R) - diag Delta) unchanged, since each class contributes one repeated eigenvalue and at most l of them count, and it keeps non-splitness. (If fewer than l vertices of a class exist all are kept; |H| >= l since |R| grows.) Only finitely many configurations C arise, so one occurs infinitely often. Its blow-ups contain that non-split graph as an induced subgraph, so are non-split. Theorem 6b gives c_k >= Phi(C), and c_k <= Phi(C) gives equality. Eigenvalues are algebraic, hence so is c_k. QED.

## 7. Limits with at least k-1 hubs

**Theorem 7.** Let C have non-split blow-ups. If l = 0 then Phi(C) >= 1. If l = 1 then Phi(C) >= 2 - sqrt 2, with equality iff U is complete, H is P_3 plus isolated vertices, and Delta = 1 at the centre of P_3 (isolated vertices may have any Delta, end vertices have Delta = 0).

Proof. l = 0: Phi(C) = e(H) + (missing edges of U), an integer; if it were 0 then U would be a clique and the rest independent, a split graph.

l = 1: lowering the diagonal cannot raise eigenvalues, so Phi_1(H,Delta) >= gap_1(H) >= 0 (Section 3). If U is not complete, Phi(C) >= 1. Let U be complete. If H is non-split, Phi >= 1 by Theorem 3. If H has no edge, blow-ups would be split. If H has two components with edges, or a component with a cycle, Section 3 gives gap_1(H) >= 1. So H is a star or a double star (non-split trees being excluded), plus isolated vertices. The blow-up is split iff some clique K of H with H-K independent has Delta = 0 on K.

*Star K_(1,s), s >= 2.* {centre} is such a clique and every such clique contains the centre, so Delta(centre) >= 1. By monotonicity take Delta to be the indicator of the centre. The quotient of L - diag Delta has polynomial x^2 - sx - 1, with largest root (s + sqrt(s^2+4))/2 >= 1, and the other eigenvalues are 1 (isolated vertices give at most 0). Hence Phi_1 >= 1 - (sqrt(s^2+4) - s)/2, increasing in s, equal to 2 - sqrt 2 at s = 2 and larger for s >= 3. At s = 2 the top eigenvector is nowhere zero on P_3, so any further increase of Delta on P_3 is strict.
*Star K_(1,1).* Both {a} and {b} are such cliques, so Delta >= 1 on both ends; L(K_2) - I has top eigenvalue 1 and Phi_1 >= 1.
*Double star with a, b >= 1 leaves, n = a+b+2.* Eliminating leaves, the eigenvalues other than 1 above 1 that are not killed by symmetry satisfy A(x)B(x) = 1 with A(x) = x - 1 - a - a/(x-1), B(x) = x - 1 - b - b/(x-1), both increasing for x > 1. At x_0 = n - alpha:
A = b - 1 + sqrt 2 - a/(x_0-1), B = a - 1 + sqrt 2 - b/(x_0-1), and a, b < x_0 - 1 = a+b-1+sqrt 2.
For a = b = 1, A = B = 1. If a, b >= 2, both exceed sqrt 2. If b = 1 and a >= 2 (or symmetrically), A > sqrt 2 - 1 and B >= a - 1 + sqrt 2 - 1/(a + sqrt 2). For a >= 3 the product exceeds 0.41 * 3.18 > 1. For a = 2, A = sqrt 2 - 2/(2+sqrt 2) = 2 sqrt 2 - 2 and B = 1 + sqrt 2 - (2 - sqrt 2)/2 = 3 sqrt 2 / 2, product 6 - 3 sqrt 2 > 1. So A, B > 0 and AB >= 1 at x_0, hence there is no root beyond x_0, and gap_1(H) >= alpha with equality only for a = b = 1, that is P_4. Finally {centres} is a covering clique, so Delta is nonzero at a centre; the top eigenvector of L(H) on a connected bipartite graph has no zero entry, so lambda_1 drops strictly and Phi_1 > alpha. QED.

**Corollary.** For k = 2, c_2 = min(2 - sqrt 2, min over finite non-split G of gap_2(G)). For k = 3, any value below 2 - sqrt 2 must come from a finite graph or from a configuration with exactly one hub and l = 2. If gap_k(G) < 2 - sqrt 2 - eps for infinitely many non-split G without isolated vertices, then some configuration with 1 <= t <= k-2 has Phi(C) < 2 - sqrt 2.

## 8. Exact finite certificate

`work/run_cert.sh` compiles `work/bfs_k3_exact.cpp` with `g++ -O3 -std=c++20 -Wall -Wextra -Werror -pthread` and writes `work/cert_k3_exact.txt`. Only integers are used: characteristic polynomials by Faddeev-LeVerrier with checked divisibility, and Descartes' sign count on the shifted polynomial, exact for real-rooted polynomials. Each eigenvalue is bounded above by a multiple of 1/256, so each printed number divided by 256 is a rigorous lower bound for the gap. The test t/256 > 2 - sqrt 2 is the integer test (512-t)^2 < 2 * 256^2 (or t > 512).

**Graphs.** Every non-split graph with 4 <= n <= 10 vertices, one per isomorphism class (12,005,168 classes in total at n = 10), and every 1 <= k <= floor((n-1)/2). The complement identity covers the other k <= n-2; the endpoints k = n-1, n are covered by Section 2. Result: zero violations of gap_k > 2 - sqrt 2.

Certified lower bounds, times 256 (2 - sqrt 2 is about 149.96):

| n | k=1 | k=2 | k=3 | k=4 |
|---|---|---|---|---|
| 4 | 256 |  |  |  |
| 5 | 256 | 194 |  |  |
| 6 | 256 | 194 |  |  |
| 7 | 256 | 186 | 194 |  |
| 8 | 256 | 179 | 186 |  |
| 9 | 256 | 175 | 179 | 186 |
| 10 | 256 | 172 | 175 | 179 |

**Limit configurations.** Complete hub graph, every H with 2 <= |H| <= 10, every inclusion-minimal Delta in {0,1}^H giving non-split blow-ups, and 1 <= l <= |H|. Larger Delta only increases Phi. Result: zero violations of Phi_l >= 2 - sqrt 2, and equality only for l = 1 at P_3 (proved exactly in Section 7; its rounded entry is 149).

| \|H\| | l=1 | l=2 | l=3 |
|---|---|---|---|
| 2 | 256 | 1024 |  |
| 3 | 149 | 324 | 1279 |
| 4 | 149 | 178 | 368 |
| 5 | 149 | 167 | 195 |
| 6 | 149 | 162 | 178 |
| 7 | 149 | 158 | 169 |
| 8 | 149 | 156 | 165 |
| 9 | 149 | 155 | 161 |
| 10 | 149 | 154 | 159 |

For k = 3 the relevant new column is l = 2.

By the cone identity the graph certificate also covers K_r join G for all r >= 0 and n(G) <= 10. Not covered: non-split graphs with n >= 11 that are not such joins (or such graphs plus isolated vertices), and configurations with |H| >= 11. The enumeration is not a proof for all n.

## 9. What remains open

Conjecture: c_k = 2 - sqrt 2 for every k >= 2. Section 4 proves the upper bound. By Theorem 6c and Theorem 7, c_3 = 2 - sqrt 2 is equivalent to the conjunction of

1. gap_3(G) >= 2 - sqrt 2 for every finite non-split G (certified for n <= 10), and
2. Phi_2(H,Delta) >= 2 - sqrt 2 for every one-hub configuration, Delta in {0,1}^H, with non-split blow-ups (certified for |H| <= 10).

Item 2 follows from item 1 by Theorem 6b, so item 1 alone is the exact boundary. The proof of Theorem 6c gives explicit bounds on the (k+1)-st degree and on the edges off the hubs, but these are far too large to enumerate (for k = 3 the degree bound is above 200), and hub degrees are unbounded, with no effective rate established here.

A positive universal lower bound for c_3 would imply gap_3(G) > 0 for all non-split G, that is, Brouwer's inequality at k = 3 for that class. The results here do not prove this. What is proved unconditionally in that direction is Theorem 5, c_3 >= -42.

## 10. Artifacts and external facts used

- `BrouwerK3Sharp.lean`: zero imports. It checks the arithmetic of the cone, union, complement and hub identities, the cubic and its value at 2 - sqrt 2, the existence for each rational above 2 - sqrt 2 of p making the cubic positive there, and the induction of Theorem 2 on an abstract gap profile. It does **not** formalise graphs, matrices, eigenvalues, or Sections 3, 5, 6 and 7. Axioms reported are at most the three standard ones (propext, Classical.choice, Quot.sound).
- `verify_brouwer_k3.py`: rechecks the identities, the family for k = 2, 3, 4, 5, all labelled non-split graphs for n = 4, 5, 6 independently of the C++ code, all cograph spectra up to n = 10, sample limits, and the certificate file. For n >= 7 it checks the format, class counts and bounds of the log; it does not recompute it.
- Standard facts used: Ky Fan's variational principle and subadditivity, Laplacian spectra of joins and complements, mu_1 <= n, Merris' bound, characterisation of split graphs by 2K_2, C_4, C_5 (Foldes and Hammer), the Hammer-Simeone degree test, and Descartes' rule for real-rooted polynomials.
- `work/explore.cpp`, `work/phi.cpp`, `work/anneal.cpp` are floating-point exploration from Round 1. Nothing above relies on them.
