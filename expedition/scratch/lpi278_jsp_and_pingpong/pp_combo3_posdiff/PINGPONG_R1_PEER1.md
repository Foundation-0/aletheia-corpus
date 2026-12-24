# Ping-Pong Round 1 Handoff (Peer 1): Positive-Part Difference Sets

## Setup

For a finite set S of lattice points in Z^d (integer coordinates), define

  D_+(S) = { (x - y)_+ : x, y in S },  where (x - y)_+ = coordinatewise max(0, x_i - y_i).

D_+(S) is a finite subset of Z^d_{>=0}. Define

  h_d(n) = min { |D_+(S)| : S in Z^d, |S| = n },   h(n) = min over all d >= 1.

Notation: T_r = { u in Z^2_{>=0} : u_1 + u_2 <= r } (a triangle of side r).
Every claim below is verified exactly (integer arithmetic only) by
work/pp_r1_posdiff.py, which runs in under one second and exits 0.

## Proved results (with proof sketches)

1. Symmetries. D_+(S + t) = D_+(S) (translation), D_+(-S) = D_+(S)
   (reflection), and D_+(S) is unchanged by permuting coordinates.
   Proof: immediate from the definition; D_+ ranges over all ordered
   pairs (x, y), so swapping the roles of x and y changes nothing.

2. Dimension one is exact: h_1(n) = n for all n >= 1.
   Upper bound: the chain {0, 1, ..., n-1} has D_+ = {0, ..., n-1}.
   Lower bound: if a_1 < ... < a_n are the elements of S, then the n
   values a_n - a_i (i = 1..n) are distinct and lie in D_+(S).

3. Chain upper bound in every dimension: h_d(n) <= n for all d, n.
   Proof: a strictly increasing chain a_1 < ... < a_n (coordinatewise,
   e.g. the diagonal (i, ..., i)) gives the n distinct values
   (a_n - a_i)_+ = a_n - a_i inside D_+(S).

4. Hexagon witness (the n = 7 threshold). Let
   S_7 = {(1,0), (2,0), (0,1), (1,1), (2,1), (0,2), (1,2)} in Z^2.
   Then D_+(S_7) = T_2 exactly, so |D_+(S_7)| = 6 < 7 = |S_7|.
   Hence h_2(7) <= 6 and h(7) <= 6 < 7. This is the smallest known
   example with |D_+(S)| < |S|.

5. Scaled hexagon family H_m (d = 2, all m >= 1). Let
   H_m = { x in [0, 2m]^2 : m <= x_1 + x_2 <= 3m }.
   Then |H_m| = 3m^2 + 3m + 1 and D_+(H_m) = T_{2m} exactly, so
   |D_+(H_m)| = (2m+1)(m+1) = 2m^2 + 3m + 1.
   Proof sketch. Count: the box [0,2m]^2 has (2m+1)^2 points; those with
   sum < m number m(m+1)/2, and by the symmetry x -> (2m-x_1, 2m-x_2)
   those with sum > 3m also number m(m+1)/2; subtract both.
   For D_+: if u = (x - y)_+ with x, y in H_m and I = { i : x_i > y_i },
   then sum u = sum_{i in I} (x_i - y_i) <= 2m (if I = {1,2} use
   sum x <= 3m and sum y >= m; if |I| <= 1 use u_i <= x_i <= 2m), and
   each u_i <= 2m, so D_+(H_m) is contained in T_{2m}. Conversely, given
   u in T_{2m}, pick any integer a with max(0, u_2 - m) <= a <=
   min(m, 2m - u_1); this interval is nonempty because u_1 + u_2 <= 2m.
   Set y = (a, m - a) and x = y + u; then x, y lie in H_m and
   (x - y)_+ = u. So equality holds.
   Ratio: |D_+| / |S| = (2m^2 + 3m + 1) / (3m^2 + 3m + 1)
          = 2/3 + (3m + 1) / (3 (3m^2 + 3m + 1)),
   strictly decreasing in m (verified m = 1..8) and tending to 2/3 from
   above. The exponent log|D_+| / log|S| tends to 1 here, since both
   sizes are quadratic in m. Verified exactly for m = 1..8.

6. Product rule. For A in Z^{d1} and B in Z^{d2}, writing A x B for the
   concatenation product, D_+(A x B) = D_+(A) x D_+(B), hence
   |D_+(A x B)| = |D_+(A)| * |D_+(B)|.
   Proof: ((a,b) - (a',b'))_+ = ((a - a')_+, (b - b')_+) coordinatewise.

7. Product family (unrestricted d). Let S_k = H_1^k in Z^{2k}, the
   k-fold concatenation power of the hexagon (note H_1 = S_7). Then
     |S_k| = 7^k,   D_+(S_k) = T_2^k,   |D_+(S_k)| = 6^k.
   The ratio |D_+| / |S| = (6/7)^k tends to 0 exponentially in k, and
   the exponent log|D_+| / log|S| = log 6 / log 7 for every k (a
   constant below 1, approximately 0.921). Hence h(7^k) <= 6^k and
   h(n) <= n^(log 6 / log 7) along n = 7^k. Verified exactly for
   k = 1, 2, 3 (dimensions d = 2, 4, 6).

## Small-n status (exhaustive, exact)

Exhaustive minimum of |D_+(S)| over all n-subsets of each box:

| box | n range | min size of D_+(S) | minimizers at n = 7 |
|-----|---------|----------------|----------------------|
| [0,6], d = 1 | 2 to 7 | n | n/a |
| [0,2]^2 | 2 to 6 | n | n/a |
| [0,2]^2 | 7 | 6 | exactly 1 (a translate of S_7) |
| [0,3]^2 | 2 to 6 | n | n/a |
| [0,3]^2 | 7 | 6 | exactly 4 (the translates of S_7) |
| [0,1]^3 | 2 to 8 | n | n/a |
| [0,2]^3 | 2 to 4 | n | n/a |

Status of the h(n) < n threshold:
- n <= 6: every exhaustive search found min |D_+| = n, and no example
  with |D_+(S)| < |S| is known for |S| <= 6 in any dimension.
- n = 7: h(7) <= 6 via S_7; no example with |D_+| <= 5 is known.

Conjecture A: |D_+(S)| >= |S| for every finite S in any dimension
whose size |S| is at most 6 (equivalently h(n) = n for n <= 6).
Verified in all boxes above; not yet proved in general.

Conjecture B: h(7) = 6, and S_7 is the unique minimizer up to the
symmetries of result 1 (translation, coordinate permutation,
reflection). Supported by the minimizer counts in the table.

## Lower bounds proved so far

- h_1(n) = n exactly (result 2).
- h_d(n) <= n and h(n) <= n for all d, n (result 3).
- h(7) <= 6 and h(7^k) <= 6^k (results 4 and 7).
- For d >= 2 no lower bound on h_d(n) beyond |D_+| >= 1 is proved yet.

## Round 2 subgoals

1. Settle the threshold. Prove or refute Conjecture A (h(n) = n for
   n <= 6 in every dimension) and Conjecture B (h(7) = 6 with S_7 the
   unique minimizer up to the symmetries of result 1). Suggested
   attack: compression or shifting arguments that do not increase
   |D_+|, reducing to down-set S, then finite case analysis on the
   coordinatewise order structure.

2. Close the exponent gap. The best known exponent is log 6 / log 7
   (about 0.921, result 7); the best known ratio limit is 2/3
   (result 5), but there the exponent tends to 1, so ratio and
   exponent measure different asymptotics. Either (a) build a family
   with exponent strictly below log 6 / log 7 (search over slab sets
   { x in a box : A <= sum x_i <= B } and their products, or other
   base shapes replacing H_1), or (b) prove a lower bound
   |D_+(S)| >= c |S|^e with a specific e < 1 valid in all dimensions,
   or (c) determine the infimum e_inf = inf log|D_+(S)| / log|S|
   over all finite S in all dimensions. First concrete step: exact
   search over all S in [0,2]^2 and [0,1]^3 to find the base shape
   minimizing log|D_+| / log|S|.

3. Structure theorem and formalization. Prove that extremal sets can
   be taken slab convex (intersections of a box with sum constraints),
   extending results 5 and 6 toward a classification of all S whose
   D_+(S) is a down-set; then formalize results 1 to 7 and the
   exhaustive small-n table in a proof assistant (lattice arithmetic
   on integer vectors, finite set cardinalities).
