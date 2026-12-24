# Positive and negative square energy: joins, cographs, and an edge-module lemma

## 0. Summary

G is a graph with n vertices, m edges, adjacency matrix A = P - N with P, N positive semidefinite and PN = 0. Put s^+ = tr P^2 and s^- = tr N^2, so s^+ + s^- = 2m. The conjecture is min(s^+, s^-) >= n - 1 for connected G.

| Result | Scope | Status |
|---|---|---|
| Theorem 1: s^+ >= ab, hence >= n - 1 | every join, sides of size a, b | proved |
| Lemma 3: edge-module lemma for s^- | every graph with a K_{p,q} module | proved |
| Theorem 5: s^- >= n - 1 | every connected cograph | proved |
| Theorem 6: s^- >= n | connected cographs with no dominating vertex | proved, sharp at C4 |
| Theorem 7: s^- >= n | joins with matched independent partitions | proved |
| Theorem 8: Bollobas-Nikiforov bound and equality | complete multipartite, r >= 3 parts | proved |
| Proposition 9: excess of s^- tends to 0 | star plus triangle | proved |
| s^- >= n - 1 for every cone; s^- >= n for every join with no dominating vertex | arbitrary sides | **open here** |

**The requested theorem for all joins and all cones is not proved for s^-.** It is proved for s^+, and for s^- in the scopes above. No literature search was allowed, so novelty is not claimed for any item.

## 1. Tools

**Superadditivity.** For a partition V = V_1 + ... + V_k, s^-(G) >= sum s^-(G[V_i]), and likewise s^+. Proof: ||N||^2 >= sum ||N_ii||^2, and A_ii = P_ii - N_ii with P_ii positive semidefinite. The squared Frobenius distance from A_ii to the positive semidefinite cone is s^-(A_ii), so s^-(A_ii) <= ||N_ii||^2.

**Trace derivative.** f(x) = min(x,0)^2 is C^1 with f'(x) = 2 min(x,0). For a smooth symmetric family B_t with negative part N_t, d/dt s^-(B_t) = -2 tr(N_t B_t'). Also N B = -N^2.

**Twin weights.** Let u be a vertex of G', A' = A(G'), E = E_uu, D_t = I + (sqrt(t) - 1)E.
- False twins: B_t = D_t A' D_t. For integer t it has the same nonzero spectrum as G' with u replaced by t independent copies. Here B_t' = (E B + B E)/(2t), so d/dt s^- = (2/t)(N^2)_uu.
- True twins: B_t = D_t (A' + I) D_t - I. For integer t, the graph with u replaced by a clique of t copies has the spectrum of B_t plus t - 1 eigenvalues -1. Here B_t' = (E(B+I) + (B+I)E)/(2t), so d/dt s^- = (2/t)(N^2 - N)_uu.

## 2. Theorem 1: s^+ for all joins

**Theorem 1.** If G is a join with sides of size a, b >= 1, then s^+(G) >= ab >= n - 1. Equality s^+ = ab holds iff both sides are edgeless. Equality s^+ = n - 1 holds iff G is a star. If a, b >= 2 then s^+ >= n.

*Proof.* G contains K_{a,b} as a spanning subgraph, so s^+ >= lambda_1(G)^2 >= lambda_1(K_{a,b})^2 = ab. Any extra edge strictly raises lambda_1, because K_{a,b} is connected and its Perron vector is positive. K_{a,b} has spectrum sqrt(ab), -sqrt(ab), 0, which gives the first equality case. Finally ab - (a+b-1) = (a-1)(b-1) >= 0, and ab - a - b = (a-2)(b-2) + (a-2) + (b-2) >= 0 when a, b >= 2. QED

In particular s^+(K_1 v H) >= n - 1 for every H.

## 3. The edge-module lemma

**Lemma 2.** Let B be a real symmetric matrix with orthonormal coordinates f1, f2, ... and suppose
B f1 = sqrt(t1 t2) f2 + sqrt(t1) z and B f2 = sqrt(t1 t2) f1 + sqrt(t2) z, with z orthogonal to f1, f2 and t1 >= t2 > 0 real. Then (N^2)_{11} >= t1 t2 / 2. If t1 = t2, also (N^2)_{22} >= t1^2 / 2.

*Proof.* Put v = sqrt(t2) f1 - sqrt(t1) f2. Then B v = sqrt(t1 t2)(sqrt(t2) f2 - sqrt(t1) f1).

If t1 = t2 = t, then f1 - f2 is an eigenvector with eigenvalue -t. Its unit vector has squared inner product 1/2 with each of f1, f2, which gives t^2/2.

Let t1 > t2, t = t2, d = t1 - t, s = sqrt(t1 t2), so s > t. For an orthonormal eigenbasis let a, b be the coefficients of f1, f2 on an eigenvector with eigenvalue x. The formula for B v gives

    sqrt(t1) (x + t) b = sqrt(t) (x + t1) a.

If x = -t then a = 0. Otherwise b = R(x) a with R = sqrt(t/t1) (1 + d u), u = 1/(x + t). Let mu be the spectral measure of f1, which has no mass at -t. Then:
- total mass 1, and mean 0 because B_{11} = 0;
- f1 is orthogonal to f2, so the integral of R is 0 and the integral of u is -1/d;
- |f2| = 1, so the integral of R^2 is at most 1, and the integral of u^2 is at most (t1 + t)/(t d^2) = (s^2 + t^2)/(s^2 - t^2)^2. Equality holds if there is no eigenvalue -t.

Define

    k = (s-t)(3s-t)/(4s) > 0,   m = 2s^2/(3s-t) > 0,
    g(x) = -k (x-s)^2 (x+m) / (x+t)^2.

*Feasibility.* For x >= 0, g(x) <= 0. For x < 0, x != -t, the identity

    4s x^2 (x+t)^2 + (s-t)(x-s)^2 ((3s-t)x + 2s^2) = (x+s)^2 (4s x^2 - (s-t)(5s+t) x + 2s^2 (s-t))

has a nonnegative right side, and dividing by 4s(x+t)^2 gives g(x) <= x^2. So g(x) <= x^2 [x<0] on the support of mu, and (N^2)_{11} >= integral of g.

*Value.* With L = x + t,

    g = -k [ L + (m-3t-2s) + ((s+t)^2 - 2(s+t)(m-t)) u + (s+t)^2 (m-t) u^2 ].

The u^2 coefficient is nonpositive, since m - t = (2s-t)(s-t)/(3s-t) >= 0. So the upper bound on the integral of u^2 may be used. Substituting the integrals t, 1, -t/(s^2-t^2), (s^2+t^2)/(s^2-t^2)^2 for L, 1, u, u^2 makes the bracket equal to -2s^3/((s-t)(3s-t)), so the integral of g is at least s^2/2 = t1 t2/2. QED

**Lemma 3 (edge-module lemma, all graphs).** Let G have a module M (all vertices of M have the same neighbours outside M) inducing K_{p,q} with p >= q >= 1.
1. If p > q, deleting one vertex on the p side gives G' with s^-(G) >= s^-(G') + q.
2. If p = q >= 2, deleting one vertex on each side gives G' with s^-(G) >= s^-(G') + 2p - 1.

*Proof.* Represent the sides by weights t1, t2. The weighted matrix satisfies Lemma 2, with z the indicator of the common outside neighbourhood in weighted coordinates.
1. Fix t2 = q and move t1 from p - 1 >= q to p. The derivative is (2/t1)(N^2)_{11} >= q.
2. Move t1 = t2 = t from p - 1 to p. The derivative is (2/t)((N^2)_{11} + (N^2)_{22}) >= 2t, whose integral is 2p - 1. QED

**Corollary.** A connected counterexample to s^- >= n - 1 of minimum order has no module inducing K_{p,q} with p + q >= 3. The deletions keep G connected and gain at least the number of vertices deleted.

## 4. Cographs

**Lemma 4.** (a) A cograph has no eigenvalue in (-1, 0). (b) If G' has no eigenvalue in (-1, 0) and G adds a true twin to G', then s^-(G) >= s^-(G') + 1.

*Proof.* Every cograph is built from K_1 by adding twins. Assume A' has no eigenvalue in (-1,0), and let t run over [1,2].

*True twins.* The number of eigenvalues of B_t at most -1 is the number of nonpositive eigenvalues of D_t(A'+I)D_t, constant by Sylvester's law. Also B_t = D_t (A' + (1-1/t)E) D_t, so B_t has at most as many negative eigenvalues as A'. At t = 1 the two counts agree by hypothesis, so there is never an eigenvalue in (-1,0). The extra eigenvalue is -1. This proves (a) for this step. It also gives N^2 >= N, so the derivative (2/t)(N^2-N)_uu is nonnegative. Adding the extra eigenvalue -1 proves (b).

*False twins.* The number of negative eigenvalues of B_t = D_t A' D_t is constant. The number at most -1 equals the number of nonpositive eigenvalues of A' + D_t^{-2}. This is at least that of A' + I, which is the number of negative eigenvalues of A'. So no eigenvalue lies in (-1,0). QED

**Theorem 5.** Every connected cograph satisfies s^-(G) >= n - 1. With Theorem 1, min(s^+, s^-) >= n - 1.

*Proof.* Induct on n; K_1 is trivial. If G has true twins, delete one. The rest is a connected cograph and Lemma 4(b) gains 1.

Otherwise take a deepest internal node of the cotree. Its children are leaves. It is not a join node, since that would give true twins, so it is a union node. If it were the root, G would be edgeless with n >= 2, hence disconnected. So its parent J is a join node. The union children of J are also deepest, so they have only leaf children, and J has at most one leaf child. Thus J induces a complete multipartite module with parts t1 >= t2 >= ... and t1 >= 2. The two largest parts form a module inducing K_{t1,t2}, and Lemma 3 applies. A false twin of each deleted vertex remains, so G' is a connected cograph. The gain is at least the number of vertices deleted. QED

(For n >= 2 a connected cograph is a join, so Theorem 1 covers s^+.)

**Theorem 6.** A connected cograph with n >= 2 and no dominating vertex satisfies s^-(G) >= n. C4 attains equality.

*Proof.* Follow the same reduction; it must stop having this property at some step, since K_1 has a dominating vertex. Consider the step G to G' at which a dominating vertex x of G' first appears.
- *True twin v of u deleted.* If x is not u, then x is adjacent to u and hence to v. If x = u, it is adjacent to v. Either way x dominates G, a contradiction.
- *p > q.* If x is not a false twin of the deleted vertex v, then x is adjacent to a remaining twin of v and so to v, a contradiction. So x is a twin of v, p = 2 and q = 1. Then x is adjacent to every vertex outside the module, and so is the single vertex on the q side, which therefore dominates G, a contradiction.
- *p = q.* As above, x must be in the module and p = 2. The gain is 3 for two deleted vertices, and s^-(G') >= (n-2) - 1, so s^-(G) >= n.

Every earlier step gains at least the number of vertices deleted. QED

These theorems cover threshold graphs, complete multipartite graphs, cones over cographs, and joins of cographs.

## 5. A join theorem without the cograph hypothesis

**Theorem 7.** Let G = G1 v G2, and suppose for some k that V1 and V2 each partition into k independent sets of size at least 2. Then s^-(G) >= n, with equality at C4.

*Proof.* Pair S_i with T_i. Each S_i + T_i induces K_{|S_i|,|T_i|}, with s^- = |S_i||T_i| >= |S_i| + |T_i|. Apply superadditivity. QED

## 6. Bollobas-Nikiforov side

**Theorem 8.** Let G be complete multipartite with r >= 3 parts, not complete. Then lambda_1^2 + lambda_2^2 <= 2(1 - 1/r) m, with equality iff all parts have equal size.

*Proof.* Here omega = r. K_r is a proper induced subgraph and G has a pair of false twins. A = J - (sum of part all-ones blocks) has only one positive eigenvalue, and 0 is an eigenvalue, so lambda_2 = 0. For a unit Perron vector x, Cauchy-Schwarz gives

    lambda_1^2 = (2 sum_E x_i x_j)^2 <= 2m * 2 sum_E x_i^2 x_j^2 = 2m (1 - sum_c y_c^2) <= 2m (1 - 1/r),

where y_c is the sum of x_i^2 over part c. Equality forces x_i x_j constant on edges. Since r >= 3, all x_i are equal, so G is regular and its parts are equal. Conversely, with r parts of size a, lambda_1 = (r-1)a and m = r(r-1)a^2/2 give equality. QED

*Correction to the brief.* The extremal graph in `blowup.log` is not K4-like. Classes 0 and 1 are twins, as are classes 2 and 4, so it is K_{12,12,12}. The equality characterization is proved only within complete multipartite graphs.

## 7. Boundary examples

**Proposition 9.** Join the centre of a star with L leaves to one vertex of a triangle, so n = L + 4. Then s^- - (n-1) tends to 0 as L grows.

*Proof.* The nonzero spectrum is -1 and the roots of (x^2-L)(x-2)(x+1) - x(x-1). There are two negative roots. One tends to -1. The other tends to minus infinity and satisfies x^2 = L + x(x-1)/((x-2)(x+1)) = L + 1 + o(1). So s^- = 1 + 1 + L + 1 + o(1) = n - 1 + o(1). QED

So no positive constant can be added to n - 1 for s^- over non-tree, non-complete graphs.

**C5.** The characteristic polynomial is (x-2)(x^2+x-1)^2, so s^+ = 7 - sqrt(5) and s^+ - (n-1) = 3 - sqrt(5). That this is the minimum over all non-trees is a search observation from Round 1, not a theorem.

## 8. Certified computation

`verify_square_energy.py` uses only `int` and `Fraction`. Eigenvalues are counted exactly by Descartes' rule, which is exact for real-rooted polynomials, and s^- is enclosed by integer bisection. It checks:
- the two certificate identities on grids large enough to prove them, plus dual values and signs;
- both conjectured bounds for **every connected graph with n <= 7**, with strict excess for all non-trees (and for s^-, all non-complete non-trees); trees and K_n are exact equality cases;
- consistency of Lemma 3 on 250 random graphs, and of Lemma 4 and Theorems 5 and 6 on 400 random cographs. Tight cases are only checked as "no violation", because an interval cannot certify equality;
- C5, balanced multipartite equality, and the family of Proposition 9 up to L = 10^10.

`SquareEnergyBounds.lean` proves the certificate identity, both sign conditions, the dual value, the order inequalities, and the induction bookkeeping over the integers. All statements needed over the reals are polynomial identities or products of nonnegative factors, and are proved for real arguments in Section 3. Lean does **not** formalize the spectral steps: the trace derivative, inertia, or superadditivity. It uses no `sorry` and no custom axiom; `#print axioms` lists only propext, Classical.choice and Quot.sound.

The Round 1 programs in `work/`, including the exhaustive n = 9 and n = 10 logs, use floating point. They are search evidence only and support no claim here. Exact exhaustive certification stops at n = 7.

## 9. Open boundaries

1. s^-(K_1 v H) >= n - 1 for arbitrary H. A sufficient pointwise statement is (N^2)_jj >= P_jw for all j != w, with w dominating. Summing over j gives the claim, because (A^2)_ww = n - 1 and the sum of P_jw is (P^2)_ww. Round 1 searches found no violation, and its low-degree moment relaxation does not prove it.
2. s^- >= n for arbitrary joins with no dominating vertex.
3. The exact infimum of s^+ - (n-1) over non-trees, conjecturally 3 - sqrt(5).
4. Equality cases in Theorem 5, and the general Bollobas-Nikiforov conjecture.
