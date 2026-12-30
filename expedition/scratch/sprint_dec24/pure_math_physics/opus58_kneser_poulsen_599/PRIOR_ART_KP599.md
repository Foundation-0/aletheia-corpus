# PRIOR_ART_KP599.md — prior-art ledger for OPUS58 (Kneser–Poulsen, `1337isnot1337/solved-conjectures#599`)

Law-4 policy: every attribution below was checked against a primary source that was actually read
in this session, unless the entry says "not re-read". Status labels used for our results:
**N0** = already in the literature (no novelty claimed). **N1_provisional** = we found no prior statement, but
priority is provisional and the item may be folklore.

## 1. Sources read (archived with SHA-256 in `prior_art_sources/`)

| Source | What was read | SHA-256 of archived PDF |
|---|---|---|
| K. Bezdek, R. Connelly, *Pushing disks apart – the Kneser–Poulsen conjecture in the plane*, arXiv:math/0108098v1 (2001); J. reine angew. Math. **553** (2002) 221–236 | full text (12 pp.) | `40e36d188a4dd69236770b169238993301d42aa7d1586ac740d19fc637a6b5bc` |
| I. Gorbovickis, *Kneser–Poulsen conjecture for a small number of intersections*, Contrib. Discrete Math. **9** (2014), no. 1, 1–10 (received 2010, revised 2014) | full text (10 pp.) | `be9679f31ce54b6f516e5d8ddbc7756f281369b2a40e0793b757ca7c88127e23` |
| H. Cheng, S. P. Tan, Y. Zheng, *On continuous expansions of configurations of points in Euclidean space*, arXiv:1107.0140 | abstract page only | — |
| G. Aishwarya, D. Li, *Gaussian Convolution, Internal Energies, and the Kneser–Poulsen Conjecture*, arXiv:2609.07041v2 (Sep 2026) | abstract page only | — |
| B. Csikós, *On the volume of the union of balls*, Discrete Comput. Geom. **20** (1998) 449–461 | **not re-read**; used only in the form quoted identically by BC (Thm 2) and Gorbovickis (Thm 2.2) | — |

### Corrections to the brief's attributions

* The Gorbovickis paper linked in #599 is **Contrib. Discrete Math. 9(1), 2014**. It is not "2018 / Conformal
  Dynamical Systems". (Gorbovickis' *central set* paper in DCG 2018 is a different work. It was not read and is not used.)
* Bezdek–Connelly's `N <= d+3` result (Cor. 4) holds for **arbitrary** expansions, not only continuous ones.
  The proof applies Remark 1 to their Lemma 1 motion. Gorbovickis restates it as his Theorem 1.5.
* BC's main theorem (Thm 1) covers **both** unions and intersections, given a piecewise-smooth expansion in `E^{d+2}`.

## 2. What the primary sources contain (verified)

**Bezdek–Connelly 2002.**
* Lemma 1: the analytic motion `p_i(t) = ((p_i+q_i)/2 + cos(πt)(p_i−q_i)/2, sin(πt)(p_i−q_i)/2)` in `E^{2n}`
  has monotone distances.
* Thm 1: a piecewise-smooth expansion inside `E^{n+2}` implies the union and intersection inequalities in `E^n`.
* Cor. 3: KP holds if the vectors `p_i − q_i` lie in a 2-dimensional subspace.
* Remark 1: it suffices that the affine span of the motion has dimension `<= n+2` and is piecewise constant.
* Cor. 4: `N <= n+3`.
* Cor. 5: KP holds if `q_i ∈ {p_i, λp_i}`.
* Cor. 7: nonemptiness of intersections is monotone (Kirszbraun).
* Thm 3: the weighted boundary volume is monotone under smooth expansions.
* Remark 3: positivity of the mixed derivative `∂^{k+1}_{t,s^k}` of the walls in `E^{4k}` would give KP in `E^{2k}`.

**Gorbovickis 2014.**
* Thm 1.3: KP holds if, in the initial configuration, the intersection of every pair of balls meets at most
  `d+1` other balls. Cor. 1.4 is the version with interior points.
* The mechanism:
  * Lemma 3.1 = BC Cor. 6.
  * Cor. 3.2 gives `π^k Vol_n` as a `k`-th `s`-derivative.
  * Lemma 3.3: if a polyhedron is cut out by `n` halfspaces in `E^{n+2k}`, the `(k+1)`-th `s`-derivative is
    nonnegative.
  * Lemmas 4.3 and 5.1 and Cor. 5.3 run this along Alexander's motion. That motion keeps the points affinely
    independent in `E^{d+2k}` with `d+2k >= N−1`.
  * Kirszbraun propagates "niceness" along the motion.

**Cheng–Tan–Zheng 2011.** For every `d >= 2` there are configurations of `(d+1)^2` points in `E^d` with
`q` an expansion of `p` but no continuous expansion in dimension `< 2d`.

**Aishwarya–Li 2026 (v2).** The abstract says majorisation is preserved under Gaussian convolution for `n <= 2`,
with partial results in higher dimensions, and that this implies "several principal known cases" of KP. Which
cases are covered is **not** checked here, and we claim nothing about them.

## 3. Separation of our results from prior art

| Our item (report §) | Relation to prior art | Status |
|---|---|---|
| Prop. C1: `jrank(all) <= d+2` ⇒ KP (unions and intersections) (§6) | Immediate from BC Lemma 1 + Remark 1. BC Cor. 3 is the special case where the affine map is the identity. | **N0** |
| Lemma C2: `jrank = rank(G+G') = dim(col G + col G')`; `n_+(G'−G) >= jrank − rank G` and `n_-(G'−G) >= jrank − rank G'` (§6) | elementary linear algebra; no prior statement found | N1_provisional (minor) |
| Cor. C3: `n_+(G'−G) <= 2` or `n_-(G'−G) <= 2` ⇒ KP (§6) | reformulation of BC Remark 1 through Lemma C2 | N1_provisional (minor; substance is BC) |
| Remark C4 / E3: `jrank <= d+2` is not necessary for a monotone motion in `R^{d+2}` (§6) | trivial observation, certified exactly | N0-level |
| **Theorem A**: wall-local joint-affine-rank criterion, with only strictly changed, intersecting pairs constrained (§4) | The idea is the #599 lead ("joint affine rank of the balls capable of influencing each power wall"). The derivative mechanism is Gorbovickis'. New here: BC's 2d-dimensional motion replaces Alexander's, joint rank replaces cardinality, and a distributional proof removes the affine-independence perturbation step. | N1_provisional. Credit for the formulation belongs to the #599 author. We supply a complete proof. |
| Cor. A1: Theorem A ⇒ Gorbovickis Thm 1.3 (§4) | recovers known result | N0 |
| Prop. A2 / E2: influence sets defined by the wall disk (halfspace cuts or ball touches) are not monotone under expansion; triple-intersection sets are (BC Cor. 7) (§4) | no prior statement found | N1_provisional (small) |
| Prop. A3: wall-level `k`-th derivative can be strictly negative once local joint rank is `d+3` (sharpness of `d+2` in the wall-by-wall method) (§4) | complements Gorbovickis Lemma 3.3 and qualifies BC Remark 3 wall-by-wall | N1_provisional |
| **Theorem B**: radial (lower-bound-only) criterion. Local joint rank up to `d+4` is allowed when every influencing ball strictly power-owns the radical foot along the motion. For `d ∈ {3,4}` there is no rank condition. (§5) | The idea is the #599 "radial convexity" lead. We give the precise form, a proof, and its limit `b >= 2k−4`. | N1_provisional (credit for the idea: #599 author) |
| Lemma B2 (triangle identity `Φ_{ij|l}+Φ_{jl|i}+Φ_{li|j} = −16·Area²`; `Φ_{ij|l} = −λ_l·CM`) (§5) | elementary barycentric identity for the radical centre; likely classical in some form | identity: N0-likely; consequence for Theorem B: N1_provisional |
| Example E1 (Theorem A applies; BC Remark 1/Cor 3/Cor 4 and Gorbovickis Thm 1.3 do not) (§4) | illustrative; ad-hoc chaining arguments for this specific instance are not excluded | N1_provisional (illustration only) |

## 4. Explicit non-claims

* **The Kneser–Poulsen conjecture is NOT resolved** for any `d >= 3`.
* We claim no priority for: Csikós' formula; the BC motion; BC Theorem 1, Remark 1, Cor. 3, Cor. 4, Cor. 5,
  Cor. 7; the `(d+2k)`-dimensional `s`-derivative mechanism (Gorbovickis / BC Remark 3); Kirszbraun's theorem.
* Theorems A and B are proved for **unions** only. The intersection analogue (farthest-point walls) is not
  treated.
* No complete configuration was found in which Theorem B applies but Theorem A does not (see report §5.4).
