# LPI-274A2 | Sharp non-split Brouwer gap at k = 2 | 2026-12-21

gap_k(G) = m + k(k+1)/2 - S_k(G). Write r2 = sqrt 2, c0 = 2 - r2 = 0.5857864...

**Theorem (computer-assisted).** Every non-split graph G has gap_2(G) > 2 - r2, and the
constant is sharp: gap_2(Q_{p,0}) -> 2 - r2 for C4 with p pendants at one vertex.
Hence inf { gap_2(G) : G non-split } = 2 - r2, not attained.

**Law-4 tag: N2 candidate**, for this k = 2 lower bound only, on the coverage of
`PRIOR_ART_BROUWER_274A.md` (no new literature search here). The proof has not been refereed.
It is not a full Lean proof: one step is a floating-point C++ search, and two published
theorems are cited. Upper bound/family: N1 at most. Join identity: N0 (Cooper 2021).

## Proof
Cited inputs: [HMT] S_2(F) <= m(F)+3 for every graph (Haemers, Mohammadian, Tayfeh-Rezaie);
[LP] mu_2 >= d_2 for connected G, n >= 3 (Li, Pan; cited from memory, not in the audit file).
Notation: d1 >= d2 >= d3 top degrees, hubs v,u, W = other vertices.

**0. Heredity.** For a subgraph H, Ky Fan and [HMT] on G-E(H) give gap_2(G) >= m(H) - S_2(H).
So if gap_2(G) <= c0, every subgraph H has m(H) - S_2(H) <= c0.
**1. Disconnected.** Two nontrivial components force gap_2 >= 1 (use mu_1 <= m+1 on each, or
[HMT] on one plus an unused edge). Isolated vertices change nothing. Assume G connected.
**2. d3 <= 5.** If d3 >= 6, each of 3 hubs keeps 4 edges to non-hubs, giving H with 12 edges.
All 81 count patterns have m(H) - S_2(H) > 0.74 (exact check), so gap_2 > 0.74.
**3. Two-hub graphs (every edge meets {u,v}).** If uv is an edge G is split. Otherwise let there
be a, c private pendants and t common neighbours.
- c = 0, t >= 2: gap_2 = r_3, the least positive root of a cubic. With y = 1 - r_3 and
  K = r2 - 1 (so 1 - K^2 = 2K), (1-y^2)(a+y) = t y (a+t+2y). For y >= K the left side is
  <= 2y(a+y) < t y (a+t+2y), so y < K and gap_2 > c0. This is the tight case. (a = 0: gap_2 = 1.)
- a, c >= 1, t >= 1: gap_2 = nu_3 + nu_4 - 1, nu_4 = 1-y in (0,1), nu_3 = 1+z in (1,2), where y, -z are
  roots of h(y) = (1-y^2)(a+y)(c+y) - t y^2 (a+c+t+2y). Need z > y - K. Set w = y - K > 0.
  If max(a,c) >= 2, h(-w) > 0 follows from (1+y)(2+y)(1-y^2)w^2 < (1-w)(2-w)(1-w^2)y^2 on
  0 <= w <= c0 (exact interval check), and h(-1) < 0. If a = c = 1, nu_4 and nu_3 are roots of
  s^2-(t+2)s+t and s^2-(t+4)s+t+4: sum is 4-sqrt5 at t = 1, and > c0 + 1 for t >= 2.
- t = 0 is disconnected; c = 0, t <= 1 is split.

**4. d2 >= 12.** Let F be the r edges inside W, G0 = G - F. With P the top-2 projection of G and
(mu-d_i)x_i = -sum_{j~i} x_j, sum over the two eigenvectors of x_i^2 is <= d3/(d2-d3)^2, so
each edge of F has tr(P L_e) <= 4 d3/(d2-d3)^2 < r2 - 1 (d3 <= 5, d2 >= 12). Hence
gap_2(G) >= gap_2(G0) + r(1 - tr) > 2 - r2 when r >= 1, by [HMT] on G0. If r = 0 use step 3.
**5. d2 <= 11, d1 >= 30.** B = G - v, b = e(B), D = diag(1 on N(v)), theta = lambda_1(L(B)+D) <= 16
(Perron test vector = degrees). Interlacing gives mu_2 <= theta; the Schur complement gives
mu_1 < d1 + 1 + (d1+b)/(d1(d1-theta)). So gap_2 > V - (d1+b)/(d1(d1-theta)), V = b + 2 - theta.
Classify V for G non-split: B with two nontrivial components, or a cycle in its one: V >= 1.
Non-star tree on q vertices: q >= 6 V >= 3/4 (mu_1 <= max d_u + avg nbr degree); q = 5 V > 0.8;
P4 V > 0.637, theta < 4.363 (P4 with D = I is split). Star with centre not adjacent to v:
V >= (5-sqrt13)/2 > 0.697 for 3+ leaves; 2 leaves V > 3/4 or G = Q_{p,0} (step 3); centre
adjacent to v: split. The error is < 0.0430 for P4 and <= 0.1096 for b <= 16; for b >= 17, V >= 3.
All cases exceed c0.
**6. d1 <= 29, d2 <= 11, d3 <= 5: finite search.** By step 0 any violator is reached from K2 one
edge at a time through connected graphs with m - S_2 <= c0. `work/bfs 29 11 5 80` enumerates
all of these up to isomorphism: 887,428 graphs, **frontier empty at m = 43**. The least non-split
gap_2 found is 0.6100541, margin 0.0243 over c0. QED.

## Trust in step 6
- Double-precision Jacobi, filter tolerance 1e-7; not interval arithmetic.
- Rerun with tolerance 1e-3 also ends at m = 43 (887,813 graphs; `work/cert_tol1e-3.txt`).
- With the filter off, counts for m = 2..10 are 1,3,5,12,30,79,227,710,2322, which match the
  known numbers of connected graphs with m edges (recalled OEIS A002905).
- Its m = 10 minimum, 0.6734235, matches the earlier exhaustive n = 10 run.

## Other k
- k = 1: gap_1 >= 1 for non-split G. A second nontrivial component or a cycle gives it from
  mu_1 <= n. A non-split tree has max degree <= n-3 and mu_1 <= max(d_u + (n-1)/d_u) <= n-1.
- k >= 3: **lower bound open.** Joining K_{k-2} gives inf <= 2 - r2. No violation in
  the exhaustive n <= 10 data or the annealing runs; that is evidence, not proof.
- Join: gap_k(K_1 join H) = gap_{k-1}(H) for 1 <= k <= h; gap_{h+1}(K_1 join H) = gap_h(H) + 1.

## Lean receipt: `BrouwerSharpBounds.lean`, Lean 4.37.1, rc = 0, 0 imports, 0 sorry, 0 axiom
All guarded by `#guard_msgs`; no `Classical.choice`.
- [propext]: two_hub_neg, two_hub_root_lt, Q_root_lt, S_cone, cone_gap, cone_gap_endpoint, P3_middle_row
- no axioms: d2_threshold

Scope: Lean proves the c = 0 root inequality (all a >= 0, t >= 2), the join arithmetic on spectra,
one P3 eigenvector row and the step 4 threshold. It does not prove the theorem above, and does not
formalize spectra of graphs. Ordered-ring lemmas assume `MulMono` (a <= b, 0 <= c gives ac <= bc)
as an explicit class, true in the reals, because core derives it through choice.

## R4 receipt: `test_nonsplit_gap.py`, exact int/Fraction, about 6 s
`-I -B`, `-I -O -B`, `-I -B -W error`: all rc = 0, empty stderr, byte-identical stdout, sha256
`ccc123a1e59c682894a48203e118a82c823c9e53389efc8c9b36df0614b9ed76`.
It checks the constants of steps 2-5 exactly, all labelled non-split graphs on 4..6 vertices, and the
hash and termination of the search log. It does not recompute the search.
**Next:** redo step 6 with exact or interval arithmetic, then seek independent review.
