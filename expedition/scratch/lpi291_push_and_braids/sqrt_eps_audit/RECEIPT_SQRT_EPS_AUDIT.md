# Receipt: sqrt(eps) edit-distance stability audit

- **Verdict:** PASS_WITH_EXPLICIT_CONSTANT_FIX. `ed(G) = O_n(eps^{1/2} N^2)` holds for n = 7, 9.
- **Certified:** `ed(G) <= n^2 h N^2 = n^3 sqrt(2 M_n) sqrt(eps) N^2` for all N and all eps >= 0.
- **C_7** = 343 sqrt(1300) < 12368; **C_9** = 729 sqrt(5884) < 55920.
- The candidate's constant `n sqrt(2M_n)[n(n+1)+(n+2)/2]` (< 15270 and < 65930) is also valid, but weaker.
- Case 2 alone gives `(n^2/2 + n + 1.06) h N^2` (32.56 and 50.55), below the Case 1 factor n^2.
- **Catch A:** the per-class rounding gives moves `<= n(n+1)hN + n`, not `<= n(n+1)hN`. The repair uses the inverse L1 column norm n/2 and `sum(a_i - s_i) = -|E|`, giving `m <= n(n+1)/2 hN + n/4`.
- **Catch B:** missing edges among unmoved vertices total `(n+2+1/(n sqrt2))/2 hN^2 + nhN`, not exactly `(n+2)/2 hN^2`. The overshoot is absorbed by Catch A's slack.
- **Verified true:** `ed <= C(N,2) < N^2/2` for every N; Chebyshev `|B| <= N/(2n^2)`; H non-bipartite; `l = n`; `|E| <= nhN`; `deg(c_i) = q_i + e_i` exactly; `||r||_1 <= 2nhN`; `|a_i - N/n| <= nhN`; `sqrt(eps) N >= 1` (since `N^2 - n^2 D_2` is a positive integer, with no `n | N` needed).
- **Two-neighbour lemma:** holds for vertices on C too (C is chordless). Only distance 2 is allowed: distance 3 gives a 5-cycle; distance 4 on C_9 gives a 7-cycle.
- **Machine checks:** exact inverses of A(C_7) and A(C_9) have entries `+-1/2`. An exhaustive search over external neighbourhoods allows only the empty set, singletons and `{i-1, i+1}`. Class edges are allowed only for offsets `+-1`.
- In Case 2, N >= n^3 sqrt(8M_n) (24734 and 111839), so all additive O(n) and O(nhN) terms absorb.
- Full proof with repairs: AUDIT_SQRT_EPS_STABILITY.md.
