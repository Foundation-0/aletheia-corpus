# Audit receipt

Checked on 2027-01-01. The oracle file and the theory note were on disk. `lean_pal/FerromagneticPalPositivity.lean` was not. `check_axioms.lean` was not. `lean` and `leanchecker` were not launched. No help flag was passed to `leanchecker`.

## Grade

N2 is not granted. Coefficientwise nonnegativity for every order on every finite weighted ferromagnetic graph is open.

N1 is the proved order-2 statement: for every finite graph with positive integer edge weights, every coefficient of Pal_2 is a nonnegative integer. The same grade covers every order on graphs whose connected components have at most three vertices, where Pal_n is the sum over components of (Pal_1)^n. It also covers the unit-cycle shape: for C_N with every weight 1 and c_n = binom(2n-1, n-1), Pal_n = N c_n (1+x)^n when 1 <= n < N, and Pal_n = N (c_n - 1) (1+x)^n when n = N.

N0 covers the order-1 count, the order-1 log-concavity ties, the algebraic identity behind the moment bound, the one-dimensional binomial, and pointwise nonnegativity on the unit interval.

## File digests

| object | SHA-256 |
| --- | --- |
| `pal_adversarial_oracle.py` | `2b07f81491ca7639b100fef9931deeff0e014de39b97eeebfa505e58c649e1d2` |
| `PAL_POSITIVITY_THEORY.md` | `9117fdb0cf83ba87ba14a5ac7c5960a9611c2e7eac84dec83a1ebdf521dc155e` |

## R4 parity

The oracle has 0 bare `assert` statements in its syntax tree. It uses `int` and `fractions.Fraction` only.

`--verify`, three modes, exit 0, empty stderr:

| mode | wall seconds | stdout SHA-256 |
| --- | --- | --- |
| `python3 -I -B` | 0.3523 | `885fe6a684761d71c8a3b743e8b5a67433dbf0e7ac3fe3afd23ff999169f424e` |
| `python3 -I -O -B` | 0.3372 | `885fe6a684761d71c8a3b743e8b5a67433dbf0e7ac3fe3afd23ff999169f424e` |
| `python3 -I -B -W error` | 0.3218 | `885fe6a684761d71c8a3b743e8b5a67433dbf0e7ac3fe3afd23ff999169f424e` |

Embedded verify body digest, same in all three modes: `f675a722c737aecd7281fd777c7730f0ad14b1aea069ba16f3e3525894df49df`.

`--deep-hunt`, three modes, exit 0, empty stderr:

| mode | wall seconds | stdout SHA-256 |
| --- | --- | --- |
| `python3 -I -B` | 4.4921 | `1538cc13d38936f6c9dfedccee86cbd5065f9eb5c7aa5ef84ff006180a24ed85` |
| `python3 -I -O -B` | 4.9335 | `1538cc13d38936f6c9dfedccee86cbd5065f9eb5c7aa5ef84ff006180a24ed85` |
| `python3 -I -B -W error` | 3.9622 | `1538cc13d38936f6c9dfedccee86cbd5065f9eb5c7aa5ef84ff006180a24ed85` |

Embedded deep body digest, same in all three modes: `3d9986dc11aafb6b85c420ce6bcb5d10d95d66e1b18a619fd5d22b38333e6064`.

Both runs are under 15 seconds. The two posted digests match these reruns.

## Counts from those transcripts

Verify: 194 graphs, 193 unique, 194 with an edge, 776 polynomials at orders 3 through 6, 0 negative coefficients, 0 internal zeros, minimum 1 on the 3-vertex star with weights 1 and 50 at order 3. Vertex-transitive polynomials 396, weak log-concavity failures 0, flat ties at order 1 equal to 56. Lee-Yang samples 204, failures 0.

Deep: 6931 graphs, 6832 unique, 6925 with an edge, 26860 polynomials at orders 3 through 6, 0 negative coefficients, 0 internal zeros, minimum 1. The same 56 flat ties and 0 vertex-transitive weak failures. Irregular weak failures 13635. Unimodal failures among nonnegative polynomials 346. Even-degree substitutions 2796, negative y-coefficients 0.

## Independent spin sum

A separate enumerator built Q by signing spins in {+1,-1}, with weight x to the number of disagreeing edge-ends, and fed the same cumulant transform. On 59 graphs with at most 10 vertices, including K4, K5, the 4-star, the 5-star, a path of weights 1, 2, 100, C8, the cube, and the Petersen graph, orders through 4 (through 3 on the cube and the Petersen graph), the polynomials matched the oracle, and so did the closed forms at orders 1 and 2. Mismatches: 0.

Five direct sums of exp(K * sum w_e sigma_u sigma_v + h * sum sigma_v) matched exp(K * sum w_e + h * |V|) * Q(e^{-2h}, e^{-2K}) with maximum absolute gap 9e-77.

The binomial transform on the printed cubic cumulants returns Pal_1(y) = 1 + y + y^2, Pal_2(y) = 3 + 6y + 9y^2 + 8y^3 + 7y^4, and Pal_3(y) = 10 + 30y + 60y^2 + 85y^3 + 105y^4 + 84y^5 + 64y^6. That is the per-site series. The graph polynomial is the extensive series in x = e^{-2K}, and its degree is not bounded by 2n.

## Prose theorems

Ten statements were checked. Lean theorem count is 0. The earlier theory digest `1552f8726ae6e02d77f7392e70d442ee8d85b13fc8b36a152688dbbdc5c4517c` is superseded by the digest in the table above. The oracle bytes are unchanged, so the three-mode parity above still binds.

1. The binomial transform matches the recurrence G_1 = -p_1 and G_m = -m p_m - sum_{j<m} G_j p_{m-j}.
2. Divisibility by (1-x)^n did not fail on either battery. The cut-degree induction gives integrality, not signs.
3. Order 1 is the count of vertices with degree greater than k. If there is an edge, those coefficients are integers at least 1.
4. Order 2 equals sum_v g(d_v)^2 + 2R, with R the allocated quotient. On 211 draws in the strict case of the rational identity, 0 failures. This is the N1 step.
5. On all 125 weight patterns with weights 0 through 4 on three vertices, orders 1 through 4, Pal_n equals (Pal_1)^n. A triangle disjoint from a weight-5 edge adds. Failures: 0.
6. A unit edge has Pal_n = [2^n] for n = 1 through 6. Two disjoint unit edges have [2 * 2^n].
7. K4 constants are 4, 12, 40, 136. The four polynomials in the note match the oracle exactly. Order 2 is 12 + 24x + 36x^2 + 32x^3 + 16x^4, not a palindrome.
8. The infinite-chain quotient is the constant binomial coefficient binom(2n-1, n-1). The transfer-matrix gap and the generating function agree. A finite cycle C_N is that constant times N(1+x)^n only for n < N, and only after the change of variables is it constant in y.
9. The identity 1 - (n+1) lambda^n + n lambda^{n+1} = (1-lambda)^2 * sum_{k=0}^{n-1} (k+1) lambda^k holds as polynomials for every n from 1 through 40. It is the algebraic step of the moment bound. It is not the circle theorem.
10. Unit cycles C_3 through C_10, every order n from 1 through N, match Pal_n = N c_n (1+x)^n for n < N and Pal_n = N (c_n - 1) (1+x)^n for n = N, both in an independent subset enumerator and in the oracle. Failures: 0. The triangle at order 4 is 81(1+x)^4. The continued formula 3 c_4 (1+x)^4 = 105(1+x)^4 does not hold. C_5 at order 6 also leaves the n < N shape. The transfer-matrix extraction of orders n <= N is consistent with that identity. It does not give a formula for n > N.

## Witnesses that bound the claims

K4 at order 1 is 4, 4, 4. The Petersen graph at order 1 is 10, 10, 10. Weak log-concavity holds and strict log-concavity fails. Every regular graph of degree at least 3 has the same tie.

The star K_{1,4} has Pal_1 = 5 + x + x^2 + x^3, which is not a palindrome, and Pal_2 = 15 + 14x + 17x^2 + 12x^3 + 3x^4 + 2x^5 + x^6. The defect 14^2 - 15*17 equals -59. The polynomial is positive and not unimodal.

K_{1,3} has Pal_1 = 4 + x + x^2, Pal_2 = 12 + 12x + 9x^2 + 2x^3 + x^4, Pal_3 = 40 + 66x + 60x^2 + 31x^3 + 15x^4 + 3x^5 + x^6, Pal_4 = 136 + 304x + 352x^2 + 264x^3 + 153x^4 + 60x^5 + 22x^6 + 4x^7 + x^8. Every coefficient is at least 1. The order-2 elementary quotient beta_2 / (1-x)^2 equals 2 - 2x, whose linear coefficient is -2. Nonnegativity of the elementary quotients is the wrong route.

One edge of weight -1 has cumulant 2 - 2x^{-1} and quotient -2x^{-1}. The triangle of weights 1, 1, -1 stays (1+x)^n. A negative weight does not by itself force a negative coefficient. The triangle of weights 1, 1, -3 does have a negative coefficient.

The triangle of weights 1, 1, 5 has the order-2 polynomial printed in the note, and Pal_8 has minimum 256, which is 2^8 from (Pal_1)^8.

## Open-region recount

Replaying the deep generator, without recomputing the polynomials, returns 6931 graphs. Of those, 6445 have a connected component on at least 4 vertices and contribute 24916 polynomial slots at orders 3 through 6. All 432 sampled trees on 6 vertices sit in that set and stop at order 4, which accounts for the deficit 864 = 4*6445 - 24916. This split uses the same generator as the transcript whose body digest is `3d9986dc11aafb6b85c420ce6bcb5d10d95d66e1b18a619fd5d22b38333e6064`. It does not recompute signs. The sign count remains the one in that transcript: 0 negative coefficients on the whole deep set, hence also on this subset.

The unit star on 4 vertices, edges 0-1, 1-2, and 1-3, has Pal_3 = 40+66x+60x^2+31x^3+15x^4+3x^5+x^6 and Pal_4 = 136+304x+352x^2+264x^3+153x^4+60x^5+22x^6+4x^7+x^8. Orders 5 and 6 also have minimum 1 and leading coefficient 1. The elementary quotient (Pal_1^2 - Pal_2)/2 equals 2-2x, and the order-3 elementary quotient is the zero polynomial. The unit path on 4 vertices has Pal_3 = 40+60x+36x^2+8x^3. The 6-vertex star with leaf weights 1, 1, 1, 1, 15 has elementary-quotient minimum -4 and Pal minimum 1 at every order from 1 through 6. All 125 leaf-weight triples from {1, 5, 20, 50, 200}, orders 3 through 6, give 500 polynomials, 0 negative coefficients, 0 zero coefficients, minimum 1, attained on the unit star at order 3. On weights (200, 200, 200) the elementary quotient reaches coefficient -400, and every Pal coefficient through order 6 is still at least 1.

A further pass of 136 unnamed graphs was not encoded in the oracle, so the count 454 was not replayed.

## Not accepted

No Lean theorem was available to check. There is no machine-checked axiom list, no `sorry` scan of a proof file, and no `leanchecker --fresh` result.

Strict log-concavity for every vertex-transitive graph is false at order 1. Weak log-concavity at order 2 and higher had 0 failures on the vertex-transitive rows in these batteries. That is not a theorem.

No negative ferromagnetic coefficient appeared. That is not a proof for order 3 on a component with four or more vertices.

Moussa, Ann. Inst. H. Poincare Sect. A 38 (1983), equations (29), (43), and (46), as identified with (B.1) of arXiv:2612.31314v1, is prior art for the moment series and for positive coefficients on the usual lattices. It is not a counterexample, and it is not an all-graph coefficient proof. Pointwise nonnegativity for x in [0, 1] follows from the Lee-Yang circle theorem and does not imply coefficient signs. The example (1-x)^2 is nonnegative on [0, 1] and has a negative coefficient. The medial counts 15 and 192 against 16 and 240 were not recomputed here and are not coefficients of Pal_n.

## Hygiene of the two peer deliverables

Host-path literals: 0. Em dashes: 0. Portal-style identifier prefixes: 0.

## Bottom line

Oracle bytes are unchanged, so the posted verify digest `f675a722c737aecd7281fd777c7730f0ad14b1aea069ba16f3e3525894df49df` and the posted deep digest `3d9986dc11aafb6b85c420ce6bcb5d10d95d66e1b18a619fd5d22b38333e6064` still bind. The current theory digest is `9117fdb0cf83ba87ba14a5ac7c5960a9611c2e7eac84dec83a1ebdf521dc155e`. The prose proofs for orders 1 and 2, for components of size at most 3, and for the unit cycle through order N, survived the checks above. Lean theorem count: 0. Grade: N0 for the classical pieces, N1 for order 2, for components of size at most 3, and for the unit-cycle shape, N2 not granted.
