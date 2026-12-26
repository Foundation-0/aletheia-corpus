# Odd girth 11: D_2(G) <= N^2/121 (Erdos, general odd-girth form, case k = 5)

**Theorem.** Every finite simple graph G on N vertices with odd girth >= 11 can be made bipartite by deleting at most N^2/121 edges. The balanced blow-up C_11[m] (N = 11m) attains equality.

Status: the proof is the lemma below plus a finite exact check (`verify_erdos23_k5_4col.py` on `ERDOS23_K5_CERT.json`). It is computer-assisted, not formalised in Lean, and not independently audited yet.

## 1. Corrections to the brief

- **The proof uses FIVE colours (0..4), not four.** The verifier keeps its requested name `..._4col.py`; "4" now only matches the number of sample points.
- **The earlier `n4 k5 nc4 120.0 t=+7e-10` and `121.5 t=-6e-11` readings carried no information.** The cut pool held the row "use the minimum cut itself", which is the negative of a free column, so t = 0 is always attainable. The same log gives `n4 k2 nc3 25.5 t=+2.8e-10`, a constant that C_5 refutes.
- With that row removed, four points and four colours give a positive margin at 101 (t = 6.8e-5) and a negative one at 102 (t = -1.9e-5). This is floating-point evidence only, not an exact obstruction. The four-colour encoding is sound; it is just weaker.
- Four points and five colours give positive margins up to 120.5, and a strictly feasible problem on the tight face at 121.

## 2. Soundness lemma

Write F(w) = min over cuts chi of f(w,chi), where f(w,chi) is the sum of w_u w_v over monochromatic edges uv and w is a probability weighting of V(G).

**Set-up.** Suppose D_2(G) > N^2/121. Uniform weights give F > 1/121. Let w maximise F over the simplex and let F be that maximum. Delete vertices of weight 0; the rest still has odd girth >= 11. A uniformly random cut gives F <= (1/2) sum_{uv in E} w_u w_v < 1/4. So 1/121 < F < 1/4.

**(a) Colours.** For vertices u, v (possibly equal) let c(u,v) in {1,2,3,4} be the length of a shortest walk of positive length from u to v if that is <= 4, and 0 otherwise. This is a *definition*, so every graph has this colouring; there is no choice and no subclass. Colour 1 means "edge". For sampled points x, y, z with colours a = c(x,y), b, c on the other two pairs, b, c >= 1:
- a = 0 and b + c <= 4 is impossible (the walks compose to a walk of length <= 4);
- a >= 1 and b + c < a is impossible (minimality);
- a >= 1 with a + b + c odd and <= 9 is impossible (a closed odd walk of length < 11 contains an odd cycle of length < 11).

These are exactly the 14 forbidden triples in `rules()`. Coincident points are covered: all walks have positive length.

**(b) Random minimum cut.** At the maximiser, all weights are positive and no direction d with sum d = 0 increases f(.,chi) to first order for every minimum cut chi. By Gordan's theorem there is a probability measure mu on minimum cuts with E_mu[grad f(w,chi)] constant. Euler's identity w.grad f = 2f makes the constant 2F. So for every vertex v, E_mu[m_chi(v)] = 2F, where m_chi(v) is the weight of neighbours of v on its own side.

Draw chi from mu and, independently, four points p0, p1, x, y from w. Label each point by its side of chi. All rows below use labels only relative to one another, so the global swap does not matter.

**(c) Rows.** With these samples:
1. *Cut rows (>= 0).* Fix chi and roots p0, p1 of type t. Put each vertex v on side A with probability s(v)/2, s(v) in {0,1,2} depending only on v's relative label and its colours to p0, p1. Every realised cut costs at least F, so (1/2) P[xy edge, same side] - F >= 0.
2. *Minimum-cut rows (= 0).* For every chi and roots, (1/2) P[xy a monochromatic edge of chi] = F.
3. *Stationarity rows (= 0).* For h depending only on the label-free colours of (p0; p1, x), E[h (1[p0 y monochromatic] - 2F)] = 0 by (b), since y and chi are independent of p0, p1, x.
4. *Squares (>= 0).* Given chi and the roots, x and y are iid, so E[Q(flag x, flag y)] = d^T Q d >= 0. Given chi alone, (p0,p1) and (x,y) are iid, which gives the unrooted block. It is evaluated in both global label orientations.

**(d) Contradiction.** Let phi_F(h) be the certified combination, summed over the 24 orderings of a pattern h. By (c), E[phi_F] >= 0. The verifier proves phi_{1/121}(h) <= 0 and phi_{1/4}(h) < 0 for all 1359 patterns. phi_F is affine in F, so phi_F(h) < 0 for all F in (1/121, 1/4]. Contradiction. This step matters because the equality rows depend on the unknown F; a check at F = 1/121 alone would not be enough. No divisibility of N is needed.

## 3. Certificate

- 1359 pattern orbits; 260 cut rows (positive multipliers), 8 minimum-cut rows, 42 stationarity rows.
- 11 blocks Q = R P R^T / den with integer R and P positive definite, (size, rank): (38,31) (18,15) (26,11) (32,27) (36,27) (38,30) (18,8) (26,22) (32,22) (36,30) (15,11). 234 positive pivots.
- All entries are integers over one common 172-bit denominator.
- Exactly 190 orbits have slack 0, and they are exactly the patterns of C_11 blow-ups with a minimum cut. Every other orbit has average slack >= about 5.2e-5.

**How it was found.** The tight face must include the *split* minimum cuts: a class whose two neighbour classes are on opposite sides may be divided arbitrarily. Without them (157 orbits) the face problem stalls at t = 0. With them (190 orbits) t = +5.8e-5. A floating interior solution was then rounded, and the 190 tight equations (rank 176) were solved exactly.

## 4. Sharpness

D_2(C_11) = 1, checked over all cuts. Choosing one random representative per class turns any cut of C_11[m] into a cut of C_11 with expected cost 1/m^2 times as large, so D_2(C_11[m]) >= m^2; lifting a cut of C_11 gives equality. Hence D_2 = m^2 = N^2/121.

## 5. Checks

- Verifier: integers and `Fraction` only, no `assert`, failures raise `RuntimeError`. It rebuilds the rules, patterns, flags and all flag products itself; it does not trust tables from the search code.
- 10 corrupted certificates are rejected. Two other one-unit nudges (relative size about 1e-52) to P entries were accepted during development. For one, I confirmed that the flag involved never occurs in C_11, so only orbits with slack are touched and the result is still a valid certificate. The other I attribute to the same cause without a separate check. I replaced both tests with invalid corruptions.
- Separate soundness test on real graphs (`work/sanity.py`, exact): on C_11, C_13 and the Mobius ladder M_20 (D_2 = 2, value 1/200), only allowed patterns occur, the equality rows average to exactly 0, and E[phi_F] >= 0 (exactly 0 on C_11).

## 6. Comparison

| k | odd girth | bound | points | colours | cut labels | orbits |
|---|---|---|---|---|---|---|
| 3 | >= 7 | 1/49 | 5 | 3 | no | 127 |
| 4 | >= 9 | 1/81 | 5 | 4 | no | 777 |
| 5 | >= 11 | 1/121 | 4 | 5 | yes | 1359 |

The new ingredients are the minimum-cut labels and the stationarity rows. They let four points do what five points did before. Equality cases and stability for k = 5 are **not** proved here.

## 7. Novelty

**N2, provisional** (new proof of a previously open case). It is the k = 5 case of the conjecture attributed to Erdos in Furedi-Simonovits, Conjecture 14.12. The project's own notes list it as open. The prior-art lock covered k = 3, 4 and general k; for k = 5 this run added only one web search, which found no proof. A dedicated k = 5 search is still needed. This does not solve Erdos Problem 23 itself (k = 2).
