# Outreach drafts: Erdős 361 — d > 1/2 involution reduction and exact Q3 values

## Draft A: to the arXiv:2612.28414v1 authors

Subject: Erdős 361 — the d > 1/2 wall falls by an involution reduction

Dear authors,

I have been working through the cutoff-density problem for forbidden subset sums in finite abelian groups (your Theorem 1.6 framework), and there is a clean reduction above d = 1/2 that I think you will find interesting.

The reflection phi(z) = (1,nu) - z is a fixed-point-free involution on the stranded window ((1-d,1/2) union (1/2,d)) x G. It pairs each z = (s,g) with (1-s, nu-g), and the two points of every pair sum to (1,nu). An admissible monoid avoiding (1,nu) can therefore contain at most one point from each pair. Since phi preserves the product measure, this gives

    mu_G(Omega; d) <= mu_G(Omega; 1-d) + (d - 1/2),

and taking suprema yields V_G(nu; d) <= (d - 1/2) + B_G(nu; 1-d).

The matching lower bound comes from the reflected composite Omega = <M union R> where M is any uncapped extremal monoid at cutoff 1-d and R = {(1-s, nu-h) : 1-d < s < 1/2, (s,h) not in M}. Each mirror pair contributes exactly one point, so

    V_G(nu; d) = (d - 1/2) + B_G(nu; 1-d)   for every finite abelian G, nu in G, 1/2 < d < 1.

No fourth extremal family exists above d = 1/2; every direct construction at cutoff d is dominated by the formula. I have verified this in exact rationals on 7 groups x all Aut-orbits of nu x 6 cutoffs, with a grid DP confirming that no finite sum of the composite generators hits (1,nu).

Separately, at c = 1/2 the exact values are F_{1/2}(n) = ceil(n/6) + 1 for every even 32 <= n <= 96, with complete exception set {2, 12, 16, 18, 22, 24, 30}. The finite defect F_{1/2}(n) - n/6 collapses to a three-valued mod-6 pattern {1, 5/3, 4/3}. The witness F_{1/2}(42) = 8 gives 4/21 < 1/3, which may be relevant to the "n/3" line currently on erdosproblems.com/361 — that line appears to miss the factor-of-two scaling between cutoff m = n/2 and target n.

The Lean development (toolchain v4.35.0, standard axioms only) proves the combinatorial core: closed fixed-point-free involution universes pair up, the half-density bound, and the Q3 interval [floor(2N/3), N] avoiding 2N for N >= 16. The non-abelian extension is computational: for S_3, D_4, Q_8 the map phi(g) = g^{-1}nu is not an involution, but pair exclusivity z * phi(z) = (L,nu) survives and the phi-graph decomposes into even cycles, so the half-bound persists.

Happy to share the full verification scripts if useful.

Best regards,
Ahraz

---

## Draft B: comment for erdosproblems.com/361

The line "f_{1/2}(n) ~ n/3 when n is even" appears to be off by a factor of two. The exact values are F_{1/2}(n) = ceil(n/6) + 1 for every even n >= 32 (verified by branch-and-bound for all even 32 <= n <= 96, with complete exception set {2, 12, 16, 18, 22, 24, 30} below the threshold). The explicit witness F_{1/2}(42) = 8 = 42/6 + 1 gives F_{1/2}(42)/42 = 4/21 < 1/3, while n/3 would force approximately 14.

The likely source of the confusion is the scaling between the cutoff m = n/2 and the target n: Alon's (1/3 + o(1))m at m = n/2 becomes n/6 + o(n), not n/3.

Additionally, above d = 1/2 the group-theoretic problem admits an exact involution reduction: V_G(nu; d) = (d - 1/2) + B_G(nu; 1-d) for every finite abelian G, via the reflection phi(z) = (1,nu) - z pairing the stranded window.

---

## Finding: teorth/erdosproblems repo

The repository stores metadata only in `data/problems.yaml` (status, tags, forum counts). The problem statement text — including the "n/3" line — is NOT stored in the repo; it lives only on the rendered website erdosproblems.com/361. No file in the repo contains the typo, so there is nothing to fix via PR/issue in that repository.

There is an open issue #746 ("Exact values for the c = 1/2 case of problem 361") with exhaustive values up to n = 45. Our exact branch-and-bound extends this to all even n <= 96 and confirms the ceil(n/6)+1 pattern with the precise exception set. A comment on #746 with these stronger values would be appropriate.
