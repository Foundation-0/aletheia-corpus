# Sharpening the dimension exponent of arXiv:2612.39689v1

## 0. Verdict: `SHARPENED_BOUND`, plus `FARKAS_TIGHT_IN_FAMILY` for the sharpened family

Write h = 1/(d-1) and **alpha\*(d) = (d-1)^2/(3d-5)**. Note alpha\*(d) - (d-1)/3 = 2(d-1)/(3(3d-5)) > 2/9.

| Result | Statement | Status |
|---|---|---|
| Audit | No gap found in Lemmas 2-12 or Theorem 7. (d-1)/3 is not optimal, even for the paper's own construction. | read line by line; exponents and constants checked exactly |
| **Theorem A** | d >= 5, beta in (0,1]: C_{d,beta}(eps,1,1) >= c eps^-alpha for every alpha < alpha\*(d) with alpha <= 1+1/beta. For d = 4: every alpha < 6/5. | proof in Section 3 |
| **Theorem B** | Within the K-scale static-platform family, alpha <= alpha\*(d). | exact dual certificate, Section 4 |
| **Theorem C** | The brief's manifold claim is false on a fixed closed manifold. Corrected two-sided statement given. | proof in Section 5 |

What this gives at beta = 1:

| d | paper | here | best upper bound quoted in the paper |
|---|---|---|---|
| 4 | none (planar eps^-1 up to logs) | eps^-(6/5 - z) | eps^-2 |
| 5 | none (same) | eps^-(8/5 - z) | eps^-2 |
| 6 | none (same) | eps^-(25/13 - z), 25/13 = 1.923... | eps^-2 |
| >= 7 | eps^-2 | eps^-2 (nothing new) | eps^-2 |

(z > 0 arbitrary, constants depend on z.) **Not achieved:** eps^-2 at d = 5 or 6. Theorem B shows this family cannot
reach it. Gradient-descent optimality does move for some beta < 1: the least certified dimension
drops from 9 to 8 at beta = 2/3 and from 12 to 11 at beta = 2/5.

**Confidence.** Theorem A is a new proof written in this session as a modification of the paper's. No one else has checked
it, and it is not formalised. The Python script checks its exponent inequalities, not its analysis. I did
not search the literature for prior or concurrent improvements.

## 1. Forensic audit

| Item | Check | Result |
|---|---|---|
| Lemma 2 | s = (Delta/L)^{1/(1+beta)}, gradient factor s/Delta | correct |
| Tree, Facts 1-2 | G >= 8R, G < 16R + D/(n+1) < 2D, lost fraction <= 17 X^-eta, N = Theta(S) | correct |
| Lemma 3 | all o(.) relations; the four closed forms -12/((d-1)(3d-7)^2), -(3d-19)/(3d-7)^2 + (d-1)b eta, -(3d-4)/(3d-7)^2, 3(d-5)/((d-1)(3d-7)) | exact for 7 <= d <= 120 and nine values of beta |
| Facts 3-6 | L_e in [R,5R], arrival by T_e - 2W, p' <= 1 + 15/8 <= 3, speed <= 9*7 = 63 | correct |
| Facts 7-9, Lemma 4 | one active non-ancestral platform; D/2 <= A <= 3X | correct |
| Fact 10 | uses X^{2/alpha-1} <~ A^{2/alpha-1}, so **needs alpha >= 2** | correct for d >= 7 |
| Fact 14, Lemma 5 | U_A = r^2(3-2r), U_Z = 3(1-r)^2, Hessian -(6(1-r)/A)(-r,1)^{(x)2}; interpolation **needs 1/(alpha-1) <= 1** | correct for alpha >= 2 |
| Lemma 6 | sqrt(1+63^2)/256 <= 1/4; D Pi > 1/3; 3 sqrt65 <= 27; 1/108 > 1/256; 512 sqrt17 < 4096 | correct; delta could be about 1/2112 |
| Lemma 9, Facts 18-20 | independence of first and transverse coordinates; coefficient max(l,1-l) >= 1/2 | correct |
| Lemma 11 | <= q+1 ordinary leaves | correct |
| Lemma 12, Facts 21-23 | conditioning on F_l, not on "pointer reaches l"; miss-simulation is exact | correct; this is the delicate step and it is sound |
| Theorem 7, Facts 24-26 | X positions for rule 1, D positions for rule 2; 1/8 + 1/4 = 3/8 < 1/2 | correct |
| Corollary 8 | scaling | correct |

Points worth flagging, none of them a gap:
1. **Theorem 7 only holds for eps <= eps_beta.** The brief omits this restriction.
2. **Constants are astronomically small.** At d = 7, eta = 1/14^3 and Fact 2 needs 34 S0^-eta <= 1/2, so S0 >= 68^2744 > 10^5000
   and c <= 10^-5000. The result is purely asymptotic.
3. **alpha >= 2 is a second, separate use of d >= 7** (Fact 10, Fact 14, Lemma 5). Changing b alone does not extend
   the proof to d <= 6. Section 3 removes this restriction.
4. **(d-1)/3 is an artefact of choosing b = 1 - 3/(3d-7).** See Section 2.

## 2. Why-peel: where 7 and the 3 come from

Measure exponents relative to a node of duration X: child D = X^dl, displacement R = X^rho, child displacement
V = D^rho = X^nu, platform radius W = X^om, well width w(X) = X^g with **g = 1 - 1/alpha**. The binding constraints are:

- (gap) rho <= dl, since the centre moves at speed O(1).
- (stage hit) 1 < (d-1)(rho - om): X pointer positions, each with a (W/R)^{d-1} chance of finding a future platform.
- (plateau) nu <= om: the platform must contain its child's motion.
- (connection) dl + (g - rho) + (d-2)(g - nu) < 0: D positions guess the path leaving a known child.
- (Hessian) 2g < om + dl g.

**The denominator 3** is three separate losses of h: alpha = 1/(1-g) and g = 1 - 3h + O(h^2).
1. One h from the stage hit at the current scale.
2. One h from the same stage hit one generation up, because the child inherits rho/x <= 1 - h.
3. One h from (d-2)/(d-1) in the connection hit, whose timing coordinate gains nothing since D/R >= 1.

**The threshold 7.** With b = 1 - 3/(3d-7), the stage exponent is -(3d-19)/(3d-7)^2 plus a tiny term, which is negative only for d >= 7.
Also (d-1)/3 >= 2 first holds at d = 7. So 7 is where 3h <= 1/2.

**Re-optimising the paper's own one-scale tree.** Let l be the larger root of l^2 - l + h = 0. Taking rho, dl -> l gives
sup alpha = (2-l)/(2-2l+h): about 1.695 (d=6), 2.055 (d=7), 2.402 (d=8), against (d-1)/3 = 1.667, 2, 2.333.
One scale is impossible for d <= 5, because rho(1-dl) <= 1/4 forces d - 1 > 4.

**What is wasteful.** One displacement scale R serves both time lag X (needing R >= W X^h) and time lag D (needing only
R >= W D^h), while R <= D pushes D up. Using several scales between platforms removes this waste.

## 3. Theorem A (sharpened lower bound)

**Theorem A.** Let beta in (0,1], and let alpha > 1 satisfy alpha <= 1+1/beta and alpha < alpha\*(d) if d >= 5, or alpha < 6/5 if d = 4.
Then there are c, eps0 > 0 depending on (d, beta, alpha) with C_{d,beta}(eps,1,1) >= c eps^-alpha for 0 < eps <= eps0.

**Corollary.** If (d-1)^2/(3d-5) > 1 + 1/beta then C = Theta(eps^-(1+1/beta)) and gradient descent is optimal.
The sufficient dimension is about 3/beta + 10/3 instead of 3/beta + 4.

### 3.1 Construction
Fix K and exponents 1 = x_0 > x_1 > ... > x_K = dl, rho_0 > ... > rho_{K-1}, and om. Nodes have a type m in {0,...,K-1}. The root has
type 0, and children of type m have type m+1 mod K. A type-0 node of duration X starts a *block*. Inside it:

- a type-m node has duration X^{x_m} and is partitioned as in (6), with child duration X^{x_{m+1}} and R_m = X^{rho_m};
- its child entrances and its exit follow (7) with R = R_m;
- all gaps of the block use smoothing width w(X) and waiting time 2W, W = 20 X^om, in (9);
- **only type-0 nonroot nodes k carry a platform**: centre U_k, radius W, height P_k = X + 2(a_k - a_j) - D, where j is
  the previous type-0 ancestor and D = X^dl. Heights telescope as in (10).

K = 1 is the paper's construction. Put nu = rho_0 dl, the exponent of a type-0 child's displacement V.

**Required strict inequalities**

- (E1) rho_m < x_{m+1}, and nu <= om
- (E2) x_m < (d-1)(rho_m - om) for every m
- (E3) g < nu
- (E4) dl + (g - rho_{K-1}) + (d-2)(g - nu) < 0, and dl + (d-1)(g dl - nu) < 0
- (E5) 2g < om + dl g
- (E6) only if alpha < 2: 1/2 < om + dl(1/2 - g)

**Feasibility.** Take om = 1 - 2h - s, rho_m = om + h x_m + mu, x_{m+1} = rho_m + mu. The map x -> om + hx + 2mu contracts by h,
so x_K tends to (1-2h)/(1-h) as K -> infinity and s, mu -> 0. Then rho_0 -> 1-h and nu -> 1-2h, with nu <= om when mu is
small compared with s and K is large. In the limit:
- (E4) becomes g < (1-h)(1-2h) =: g\*, and 1/(1-g\*) = alpha\*(d). Its second half has slack since 2h^2 < h.
- (E5) reads g(2-dl) < om, and at the limit g\*(2-dl) = 1-2h exactly, so it is strict for g < g\*.
- (E6) holds for d = 5, 6. For d = 4 it reads g < 1/6, i.e. alpha < 6/5.

Rational certificates: d=6, alpha=2487/1300, K=4, s=1/1000, mu=1/10000. d=5, alpha=159/100, K=4, s=1/500, mu=1/10000.
d=8, alpha=5/2, K=2, s=1/100, mu=1/1000. Others are in the verifier output. QED (feasibility)

### 3.2 Geometry: which facts change
- **Facts 1-5.** Each used only R_{m+1} << R_m, W << R_m << X^{x_{m+1}} and w(X) << R_m. All follow from (E1)-(E3).
  Levels shrink by a power, so sums of X^-eta are geometric and N = Theta(S). Also |C - U_j| <= 4R_m on a type-m node.
- **Facts 6, 12.** Unchanged, since the block uses the single width w(X).
- **Facts 7-9.** Platform k is active only in (a_k - 2W, b_k), inside its type-(K-1) parent. Two platforms adjacent to one gap
  are >= 2R_{K-1} apart. So at most one non-ancestral platform is nonzero, and D/2 <= A <= 3X. If the recursion stops inside a
  block, X is bounded and A >= X.
- **Fact 11.** Induct over type-0 ancestors only: |z - U_k| <= 4w(X) + 4V < W/2.
- **Fact 13.** In outgoing gaps of type-(K-1) nodes the proof is unchanged (before departure A < 7D). In gaps of type m < K-1
  there is no platform, so use only |z - C(t)| < 4w(X).

### 3.3 Regularity and small gradients
**alpha >= 2.** (E5) is exactly w(X)^2 = o(W w(D)). Fact 10, Fact 14 and Lemma 5 then hold verbatim.

**alpha < 2 (new).** Three replacements are needed.
1. *Hessian.* The bound S^{2/alpha-1} is now largest at the root. By (E5), |D^2 Pi| <~ X/(W w(D)) = o(X^{2/alpha-1}) <= S^{2/alpha-1}.
2. *Gradient of Pi.* s'(x)^2 <= 90(1 - s(x)), because 10x^4(1-x) <= 1 + 3x + 6x^2. With cutoffs s1, s2 and
   A >= P_k(1 - s1 s2), this gives |grad Pi| <~ (P_k/W) sqrt(1 - s1 s2) <~ sqrt(XA)/W. Since A >= D/2 and alpha < 2,
   (E6) makes this o(A^{1/alpha}). Fact 15 uses Fact 10 only through this bound, so it holds.
3. *Hoelder bound.* Fact 14's computation gives |D^2 g| <~ S^{2/alpha-1}; the cross term is
   |grad A|^2/A <~ 1 + X/W^2 <= S^{2/alpha-1}, using om > g. Also |grad g| <~ S^{1/alpha}. Interpolating,
   [grad g]_beta <~ S^{beta(2/alpha-1) + (1-beta)/alpha} = S/w(S)^{1+beta}, which is Lemma 5.

**Lemma 6.** Facts 16-17 concern a single platform and the gap next to it, always in a type-(K-1) node, so they apply as written.
In gaps of type m < K-1 no platform varies, so D Pi = 0 and Fact 15 already excludes small gradients. The cases t < 0 and t > S are
unchanged. Hence |grad g| <= delta still forces (t,z) into the final well.

### 3.4 Query bounds
Definition 10, Lemma 11 and Facts 21-23 are used with these hit events at a type-m node j:
- *Stage hit k*: during stage k, the query is in the well or within 2W of the centre of a platform active at that time.
- *Connection hit i*: during outgoing gap i, the query is in the well or, if m = K-1, within 2W of U_j + u_{i+1}.

On a miss the reply depends only on the public background, platforms of type-0 ancestors, and (type K-1, gap i) platform i, all with known
entrances. So the simulation in Fact 22 remains exact.

*Stage hit <= C(W/R_m)^{d-1}.* Every centre visible at time t inside child k is U_j + u_k + Y, with Y depending only on draws inside
that child and so independent of u_k. Conditioning on Y gives the bound, and the well radius is 4w(X) <= W. The outgoing gap is Lemma 9(ii).
Rule 1 has at most X^{x_m} pointer positions, so (E2) gives a total of X^-eta.

*Connection hit, m = K-1.* As in Lemma 9(i): (W/R_{K-1})^{d-1} + (w(D)/V)^{d-1} + (w(X)/R_{K-1})(w(X)/V)^{d-2}, times D positions. By (E2) and (E4) this is X^-eta.

*Connection hit, m < K-1.* The exit has spread R_{m+1}, so the bound is C(w(X)/R_{m+1})^{d-1}, times X^{x_{m+1}} positions. This is X^-eta by (E2) at
type m+1, because g < om.

Summing over the ancestors of a leaf gives P(leaf skipped) <= C S0^-eta <= 1/4. Facts 25-26 finish the proof with alpha in
place of min{(d-1)/3, 1+1/beta}. **QED**

## 4. Theorem B: exact optimality inside the family

**Theorem B.** Allow any sequence of blocks, not necessarily periodic, with static platforms and w(X) = X^g, and suppose there is at
least one nonroot block. Then g <= (d-2)(d-3)/(d-1)^2, i.e. alpha <= alpha\*(d).

*Proof.* Take a nonroot block with x_0 = 1. Primes denote its parent block; rl is the last rho in a block and x'l the last x.
Multiply the closed constraints by these nonnegative weights and add.

| constraint | weight |
|---|---|
| (d-1)g + dl - rl - (d-2)nu <= 0 | 1/(d-1) |
| rl - dl <= 0 | 1/(d-1) |
| nu - om <= 0 | (d-2)/(d-1) |
| (d-1)om - (d-1)rho_0 <= -1 | (d-2)/(d-1)^2 |
| rho_0 - om' <= 0 | (d-2)/(d-1) |
| x'l + (d-1)om' - (d-1)rl' <= 0 | (d-2)/(d-1)^2 |
| -x'l <= -1 | (d-2)/(d-1)^2 |
| rl' <= 1 | (d-2)/(d-1) |

The left side collapses to g and the right side to (d-2)/(d-1) - 2(d-2)/(d-1)^2 = (d-2)(d-3)/(d-1)^2. Equality is attained at rho_0 = om' = 1-h,
om = nu = 1-2h, dl = rl = (1-2h)/(1-h), x'l = rl' = 1. QED. (Checked exactly for 4 <= d < 200.)

**Scope.**
- At d = 6 the cap is g = 12/25, just short of the 1/2 needed for eps^-2.
- When alpha = 1+1/beta the width X^{1/(1+beta)} is forced by Hoelder scaling, so for gradient-descent optimality the power-law
  assumption costs nothing. Below that cap, narrower wells at small depth are allowed. The exponent arithmetic then suggests
  33/17 at d = 6 and 22/13 at d = 5. **This is unproved.**
- Two other mechanisms failed on heuristic grounds. *Moving platforms* would remove the third loss, but the algorithm knows where the
  platform starts and finds its departure in about R/W < D queries. *Larger exit platforms at random times* gain
  a time factor in the stage hit and lose the same factor in the connection hit.
- This is not a lower bound on what other constructions can do. The true exponent for 3 <= d <= 6 at beta = 1 remains open.

## 5. Theorem C: compact manifolds

**The brief's hypothesis fails.** With Delta = L = 1, the hard instance has physical diameter of order Delta/eps, which does not fit in a fixed compact manifold.

**Theorem C(i), upper bound.** Let M^d be closed, with L and beta fixed. For small eps a deterministic method uses at most
C_M eps^{-((1+beta)/beta) * d/(d+1+beta)} queries, strictly fewer than eps^-(1+1/beta) in order. At beta = 1 this is eps^{-2d/(d+2)}.

*Proof.* Query an N-point net of mesh r <= C N^{-1/d}. The global minimiser x\* has zero gradient, so integrating along a geodesic, the best
net point has gap <= L r^{1+beta}/(1+beta). Riemannian gradient descent from there, with steps of length at most c(eps/L)^{1/beta} < r_inj, lowers f by
at least c L^{-1/beta} eps^{1+1/beta} per step. The cost is N + C N^{-(1+beta)/d} eps^{-(1+beta)/beta}. Balance the two terms. QED

At beta = 1 the exponents for d = 3,4,5,6,7 are 6/5, 4/3, 10/7, 3/2, 14/9. Compactness therefore changes the answer in every dimension.

**Theorem C(ii), lower bound on the round sphere S^d of radius rho.** Let alpha be admissible in Theorem A. There are c, c1 > 0 such that, if
eps' = eps/(L^{1/(1+beta)} Delta^{beta/(1+beta)}) is small and **Delta <= c1 rho eps**, then C_{S^d}(eps,L,Delta) >= c (1/eps')^alpha.

*Proof.*
1. *Size.* With s = (Delta/L)^{1/(1+beta)}, the region |x| <= 10S has physical radius 10 s S^{1/alpha} = 10 c0 delta Delta/eps, which is at most a small multiple of rho.
2. *Public exterior.* For 5S <= |x| <= 10S replace g by chi g + (1-chi) 2|x|, with chi radial and decreasing. There g <= 2|x|, so the chi' term has the sign of x.
   In the tube t > S and in the tube t < 0, |z| small, the t-derivative has the sign of t and size >= 1/2. Elsewhere the radial derivative is at least 1/600 > delta.
   So no small gradients appear, and Lemma 5 survives because chi varies on scale S.
3. *Hiding the maximum.* A function on a closed manifold has a maximum, and a public one costs one query. Put this instance at the north pole and
   minus an independent copy at the south pole, joined by a radial function of slope 2. The only small-gradient regions are the two hidden exits.
4. *Two instances.* Choose S0 so that each succeeds with probability <= 3/16. The total is <= 3/8 < 1/2.
5. *Curvature.* In normal coordinates with sqrt(kappa) r <= 1 and |K| <= kappa, Rauch comparison gives
   **1 - kappa r^2/3 <= g_ij <= 1 + 2 kappa r^2/5** as quadratic forms. On the sphere g_ij <= 1, so charts never shrink gradients. The Christoffel term
   adds at most C_d kappa r^2 L to the Hoelder constant, which c0 absorbs. QED

**Corollary (fixed sphere, eps -> 0).** Using the smaller gap c1 rho eps gives C >= c (L rho^beta/eps)^{alpha/(1+beta)}. For beta = 1 and d >= 7 this is eps^-1,
against the upper bound eps^{-2d/(d+2)}. The gap between them is open.

**Regimes.** For Delta << rho eps the Euclidean exponent transfers. For Delta >> rho eps finite diameter dominates and Theorem C(i) applies. Curvature enters
only through kappa r^2 with r ~ Delta/eps.

**Other closed manifolds, including SO(n), n >= 3.** The two-pole trick needs a function with exactly two critical regions. If each is a single nondegenerate
point, Reeb's theorem makes M a topological sphere, which SO(n) is not. Further critical points would have to be hidden too. I have no lower bound there, but C(i) still applies.

## 6. Verification

`verify_gd_lower_bound.py` uses only `int` and `Fraction`, with 0 `assert` statements and 0 float literals. It runs 13336 checks.

| mode | exit | stdout SHA-256 | stderr |
|---|---|---|---|
| `python3 -I -B` | 0 | `5134726bf12f50736a9bd7a19bd2d586d2691205dae7a7b063da7f4d6cfb07d5` | 0 bytes |
| `python3 -I -O -B` | 0 | same | 0 bytes |
| `python3 -I -B -W error` | 0 | same | 0 bytes |

The three-mode set was run three times with identical output, saved in `verify_output.txt`.

Script SHA-256: `e94220006f4a4477d872cb4a241f1307acd3db44e987dccdbbe59baf885de0e6`

**Covered:** paper exponents and constants, Theorem A certificates, the Theorem B dual and primal, the one-scale optimum, 36 negative controls,
the progress measure on six small trees, integer partitions, lattice ball counts, and manifold exponents.
**Not covered:** the analytic estimates in Sections 3.2-3.4 and 5, which rest on the written proofs. Pointwise inequalities (s'^2, metric distortion) are checked on
101- and 100-point rational grids; the s'^2 bound also has the short proof in 3.3.

## 7. Lean blueprint
`GdLowerBoundBlueprint.lean` is `Init`-only text for Lean 4.37.1 and was **not compiled**. It states and proves by `omega` the barrier at d = 5 and d = 6 (Theorem B),
the infeasibility of alpha = 2 at d = 6, and the counting core of Lemma 11 by list induction. The probabilistic and analytic parts would need Mathlib.

## 8. Next steps
1. Independent review of Section 3.3 (alpha < 2) and the miss-simulation in 3.4. These carry the new d = 5, 6 bounds.
2. Try depth-dependent well widths (33/17 at d = 6).
3. Reaching eps^-2 at d = 6 needs a mechanism that weakens the connection hit; the shortfall in g is only 1/50.
