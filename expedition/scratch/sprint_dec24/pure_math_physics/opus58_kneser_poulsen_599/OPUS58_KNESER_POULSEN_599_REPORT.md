# OPUS58 — Kneser–Poulsen (`1337isnot1337/solved-conjectures#599`): a proof of the wall-local joint-affine-rank criterion, a precise radial-convexity criterion, and exact-rational certificates

**Scope label:** `ALETHEIA-SCOPE: pure-lean`. **Date:** 2026-12-30.
**Verdict:** The unrestricted Kneser–Poulsen (KP) conjecture is **not** resolved. Both criteria proposed in #599
turn out to be **correct** theorems once stated properly; no counterexample to either exists. The main points:

1. **Theorem A (Track A, proved).** Fix an expansion `p → p'` in `R^d`. Suppose that for every pair of balls
   that intersect and whose center distance strictly increases, the balls meeting `B_i ∩ B_j` in the initial
   configuration have joint affine rank `<= d+2`. Then `Vol_d(∪B') >= Vol_d(∪B)`. This strictly contains
   Gorbovickis' theorem (CDM 2014), which counts balls instead of measuring rank. The bound `d+2` is sharp for
   the wall-by-wall method (Prop. A3).
2. **Adversarial finding (Track A).** The influence set must be defined through triple intersections in the
   initial configuration. Influence sets defined from the wall disk are **not** monotone under expansion. This
   holds both for "the halfspace cuts the wall" and for "the ball touches the radical disk". Exact certificate E2.
3. **Theorem B (Track B, proved).** If every influencing ball strictly power-owns the radical foot along the
   Bezdek–Connelly motion (the "lower bounds along rays" situation), the admissible local joint rank rises from
   `d+2` to `d+4`. For `d ∈ {3,4}` this removes the rank condition entirely. The exact limit of the method is
   `b >= 2k−4` (sign table C4B).
4. **Triangle identity (new tool, likely classical).**
   `Φ_{ij|l} + Φ_{jl|i} + Φ_{li|j} = −16·Area(p_i p_j p_l)^2`. So at most two of a triangle's three radical feet
   are owned by the third ball. This constrains where Theorem B can be used.
5. **Track C.** The question "does an inertia/rank condition on the Gram difference give an `R^{d+2}` motion?"
   has the answer *yes, and it is essentially Bezdek–Connelly Remark 1*. The exact invariant is
   `jrank = rank(G+G')`. A clean sufficient test is `n_+(G'−G) <= 2` or `n_-(G'−G) <= 2`, which is strictly weaker than
   `rank(G'−G) <= 2` (certificate E3b). Neither condition is necessary for a monotone motion to exist (E3).
6. **Verification package.** Two zero-shared-code, zero-float verifiers pass 77/77 and 76/76 exact checks. All 53
   adversarial mutants are killed, with no survivors. 3×R4 parity is 9/9.

---------------------------------------------------------------------------------------------------

## 1. Setting and notation

Balls `B_i = B(p_i, r_i) ⊂ R^d` with `R_i := r_i^2`. The expanded configuration has centers `p'_i`, with
`D_ij = |p_i−p_j|^2 <= D'_ij = |p'_i−p'_j|^2`. Power functions are `π_i(x) = |x−p_i|^2 − R_i`. Power cells are
`V_i = {π_i <= π_l ∀l}`, radical hyperplanes are `H_ij = {π_i = π_j}`, and walls are `W_ij = B_i ∩ B_j ∩ V_i ∩ V_j ⊂ H_ij`.
The *radical foot* `f_ij` is the point of the line `p_i p_j` lying on `H_ij`. Explicitly,
`f_ij = p_i + λ(p_j−p_i)` with `λ = (D_ij+R_i−R_j)/(2D_ij)`, and it is the center of the disk `B_i ∩ H_ij`.

* **Joint affine rank.** For an index set `S`, `jrank(S)` is the affine dimension of `{(p_i, p'_i) : i ∈ S} ⊂ R^{2d}`.
* **Initial influence sets.** For `i<j`, `N_ij := {i,j} ∪ {k : B_i ∩ B_j ∩ B_k ≠ ∅}`, computed in the
  initial configuration with closed balls.
* **Changed pairs.** A pair is changed if `D'_ij > D_ij`.

**The motion.** We use the Bezdek–Connelly motion [BC, Lemma 1], `q_i(t) = (a_i + cos(πt) b_i, sin(πt) b_i) ∈ R^{2d}`
with `a_i = (p_i+p'_i)/2` and `b_i = (p_i−p'_i)/2`. Put `σ(t) = (1−cos πt)/2 ∈ [0,1]`. Then exactly

    |q_i(t) − q_j(t)|^2 = (1−σ) D_ij + σ D'_ij                                         (1.1)

(certificate C1). For `t ∈ (0,1)` the map `(p_i, p'_i) ↦ q_i(t)` is an invertible linear map applied to
`(a_i, b_i)`. Hence

    affine rank {q_i(t) : i ∈ S} = jrank(S)  for t ∈ (0,1),   and  <= d at t ∈ {0,1}.   (1.2)

Fix `k := ⌈d/2⌉` and `D := d + 2k`, so that `2d <= D`. We regard `R^{2d} ⊂ R^D`.

## 2. Prior art actually used (details and hashes: `PRIOR_ART_KP599.md`)

* **[BC]** Bezdek–Connelly, J. reine angew. Math. 553 (2002). Used: Lemma 1, Thm 1, Remark 1, Cor. 3–5, Cor. 7
  (Kirszbraun), and Remark 3, which proposes positivity of `k`-th `s`-derivatives in `E^{4k}`.
* **[G]** Gorbovickis, Contrib. Discrete Math. 9(1) (2014). Thm 1.3 assumes "the intersection of every pair of
  balls has common points with no more than `d+1` other balls". His proof runs Alexander's motion in
  `E^{d+2k}` with `d+2k >= N−1` and uses the `s`-derivative calculus (Lemma 3.1, Cor. 3.2, Lemma 3.3).
* **[Cs]** Csikós' formula (DCG 1998), as quoted identically in [BC, Thm 2] and [G, Thm 2.2]: for a smooth motion
  in `R^n` with pairwise distinct points, `d/dt Vol_n(∪B_i) = Σ_{i<j} d'_ij Vol_{n−1}(W_ij)`.
* **[CTZ]** Cheng–Tan–Zheng, arXiv:1107.0140: `2d` dimensions are needed in general for a continuous expansion.
* **[AL]** Aishwarya–Li, arXiv:2609.07041v2: abstract only. Not used.

## 3. The wall calculus in `R^{d+2k}`

Let `u` be a radius parameter. Replace every `R_i` by `R_i + u` for `|u| < δ <= ½ min R_i`. Power differences do
not depend on `u`, so cells and radical hyperplanes are independent of `u` [BC Lemma 5; G Prop. 4.2]. Write
`B_i^{(u)} = B(p_i, (R_i+u)^{1/2})`.

**Lemma 3.1 (endpoint identity).** Let the centers lie in a `d`-dimensional affine subspace of `R^D`. Put
`V(v) := Vol_d(∪ B^d(p_i, (R_i+v)^{1/2}))`, where a ball with negative squared radius is empty. Then
`G(u) := Vol_D(∪ B^{D,(u)}_i) = (π^k/(k−1)!) ∫_{−∞}^u (u−v)^{k−1} V(v) dv`. Consequently `G ∈ C^k` and
`G^{(k)}(u) = π^k V(u)`.

*Proof.* Slice the union at a point `z` of the orthogonal `R^{2k}`. The slice is `∪ B^d(p_i, (R_i+u−|z|^2)^{1/2})`.
Integrate in polar coordinates: `dz = (σ_{2k−1}/2) t^{k−1} dt` with `t = |z|^2`, and `σ_{2k−1}/2 = π^k/(k−1)!`
(certificate C3a). Then `V` is continuous, and `d^k/du^k ∫_{−∞}^u (u−v)^{k−1}V = (k−1)! V(u)` (certificate C3b
checks the polynomial case of this calculus). ∎

This is [G, Cor. 3.2] / [BC, Lemma 7] in integrated form.

**Lemma 3.2 (wall structure).** Fix `t`, a pair `(i,j)`, and `|u| < δ`. Put `H = H_ij`, `f = f_ij`, and
`ρ^2 = R_i − |f − p_i|^2`. Then `W_ij^{(u)} = P ∩ {x ∈ H : |x−f|^2 <= ρ^2 + u}`. The polyhedron is
`P = {x ∈ H : π_i(x) <= π_l(x), l ∈ N^δ_ij(t)}`, where `N^δ_ij(t)` is computed with the enlarged balls
`B^{(δ)}` at time `t`.

*Proof.* Take `l ∉ N^δ_ij(t)`. Suppose `x` lies in the `δ`-disk and `π_l(x) < π_i(x)`. Then
`π_l(x) < π_i(x) = π_j(x) <= 0` at level `δ`, so `x ∈ B_i^{(δ)} ∩ B_j^{(δ)} ∩ B_l^{(δ)}`, which is a
contradiction. So constraint `l` is redundant on the `δ`-disk. ∎

**Lemma 3.3 (propagation).** The configuration `q(t)` is an expansion of `q(0)`. By Kirszbraun's theorem
[BC Cor. 7; G §5], `N^δ_ij(t) ⊆ N^δ_ij(0)`. For `δ` small enough, `N^δ_ij(0) = N_ij`. The reason is that a finite
family of empty triple intersections of compact balls stays empty under a small enlargement.

**Lemma 3.4 (radial representation).** Let `L = span{q_l − q_i : l ∈ N^δ_ij(t) ∪ {j}}`, with
`ℓ := dim L <= jrank(N_ij)` by (1.2) and Lemma 3.3. Put `L_0 = L ∩ (q_j−q_i)^⊥`, with `a' := ℓ−1`, and
`b := D−1−a' = d+2k−ℓ`. Then `P = f + (Q × L^⊥)` with `Q ⊂ L_0` a closed convex polyhedron, and

    m(u) := Vol_{D−1}(W_ij^{(u)}) = ω_b ∫_0^{ρ^2+u} (ρ^2+u−s)^{b/2} h(s) ds = ω_b (K_b * h)(ρ^2+u),     (3.1)

where `K_b(x) = x_+^{b/2}` (with `K_0 = 1_{x>0}`), and `h(s) = ½ s^{a'/2−1} σ_Q(√s)`. Here
`σ_Q(R) = H^{a'−1}{θ ∈ S^{a'−1} : Rθ ∈ Q}`, so `h ds` is the pushforward of Lebesgue measure on `Q` under `y ↦ |y|^2`.

*Proof.* The constraint normals `q_l − q_i` lie in `L`, and `f − q_i ∈ L`. Use Fubini over `L^⊥`, whose
dimension is `b`. ∎

**Lemma 3.5 (Csikós integrated).** For each `|u| < δ`,
`Vol_D(∪B^{(u)}(q(1))) − Vol_D(∪B^{(u)}(q(0))) = ∫_0^1 Σ_{i<j} d'_ij(t) m_ij(t,u) dt`. Here
`d'_ij(t) >= 0` by (1.1), and `d'_ij ≡ 0` for unchanged pairs.

**Master inequality.** Take `φ ∈ C_c^∞((−δ,δ))` with `φ >= 0`. Lemma 3.1 at both endpoints, Lemma 3.5, and
Fubini (all integrands are bounded) give

    π^k ∫ (V_1 − V_0) φ du = ∫_0^1 Σ_{i<j} d'_ij(t) ⟨ ∂_u^k m_ij(t,·), φ ⟩ dt .        (3.2)

Here `⟨∂_u^k m, φ⟩ := (−1)^k ∫ m φ^{(k)} du` is the distributional derivative. So **if every changed, intersecting
pair has `∂_u^k m_ij(t,·) >= 0` as a distribution on `(−δ,δ)` for a.e. `t`, then `V_1 >= V_0` on `(−δ,δ)`.**
Continuity then gives `V_1(0) >= V_0(0)`, which is KP. No continuity of the wall terms in `t` is needed, so walls
may vanish or reappear and centers may pass through degenerate affine positions. This is how we avoid
Gorbovickis' affine-independence perturbation step.

By (3.1), `∂_u^k m = ω_b (K_b^{(k)} * h)(ρ^2+·) = ω_b (K_b^{(k−1)} * h')(ρ^2+·)`. The second form uses
`h(0+) = 0`, which holds in case (b) below. Write `P(β,j) := Π_{m=0}^{j−1}(β−m)` (certificate C4):

* `K_b^{(k)} = P(b/2,k) x_+^{b/2−k}`, which is `> 0` and locally integrable for `b >= 2k−1`. It equals
  `(k−1)! δ_0 >= 0` for `b = 2k−2`, and has a negative coefficient for `b = 2k−3` (C4A).
* `K_b^{(k−1)}` is `> 0` and locally integrable for `b >= 2k−3`. It equals `(k−2)! δ_0 >= 0` for `b = 2k−4`, and has a
  negative coefficient for `b = 2k−5` (C4B).

## 4. Track A — the wall-local joint-affine-rank criterion

**Theorem A.** Let `d >= 2` and let `p → p'` be an expansion in `R^d` with pairwise distinct initial centers.
Suppose that every changed pair `(i,j)` with `B_i ∩ B_j ≠ ∅` satisfies `jrank(N_ij) <= d+2`. Then
`Vol_d(∪_i B(p'_i, r_i)) >= Vol_d(∪_i B(p_i, r_i))`.

*Proof.* Take `ℓ <= jrank(N_ij) <= d+2` (Lemma 3.4). Then `b = d+2k−ℓ >= 2k−2`, so `K_b^{(k)} >= 0`. Since
`h >= 0`, we get `∂_u^k m_ij = ω_b K_b^{(k)} * h >= 0` for every `t ∈ (0,1)`.

Two kinds of pair need no condition. Unchanged pairs have `d'_ij ≡ 0`. Pairs that are disjoint at time 0 stay
disjoint at level `δ` for all `t`, by Kirszbraun and smallness of `δ`, so `m_ij ≡ 0`. Now apply (3.2). ∎

**Corollary A1 ([G, Thm 1.3] recovered).** If `|N_ij| <= d+3` for all pairs, then `jrank(N_ij) <= d+2`.

**Remarks.** (i) The influence set is taken at the initial configuration. Propagation along the motion is
automatic by Kirszbraun (Lemma 3.3). (ii) Replacing Alexander's motion by the BC motion is essential. Along
Alexander's affinely independent motion, local rank equals `|N_ij|−1`, so only cardinality can be controlled.
Along the BC motion, local rank equals the joint affine rank (1.2).

**Example E1 (certificate C6).** Take `d = 3`, `R_i = 1`, and 16 balls: a 7-ball unit-cube cluster, three
2-ball arms, and three movers. The motion is `p' = 2p` except that the movers receive the out-of-pattern
offsets `(0,½,0)`, `(0,0,½)`, `(½,0,0)`. Every pair is strictly changed. Then:

* `jrank(all) = 6 > d+2`, so BC Remark 1 / Cor. 3 do not apply.
* `N = 16 > d+3`, so BC Cor. 4 does not apply.
* Pair `(0,1)` has 5 > `d+1` other balls through the common point `(3/7,3/7,3/7)`, so Gorbovickis' hypothesis fails.
* Every possibly-intersecting pair (45 pairs; disjointness certified exactly) has `jrank(N̂_ij) <= 3 <= 5`.

So Theorem A applies. (We do not claim that no ad hoc chaining argument handles this particular instance.)

**Proposition A2 (influence must be defined Kirszbraun-monotonically; certificate C7).** Put all centers on
one line in `R^d`. Take `p_i = 0` with `R_i = 4`, `p_k = −1` (fixed), and move `p_j` from 1 to `5/4` with
`R_j = 2`. The pairwise distances go `1→5/4`, `1→1`, `2→9/4`, so this is an expansion. The radical foot moves
from `3/2` to `57/40`, and the radical disk stays nondegenerate.

* With `R_k = 198/25`: `π_i(f) − π_k(f)` is `−2/25` at time 0 and `+7/100` at time 1. So `k`'s halfspace does
  not cut the wall initially, but at time 1 it swallows the whole wall (collinear centers).
* With `R_k = 15129/2500`: `π_k(f)` is `124/625 > 0` at time 0 and `< 0` at time 1. So `B_k` misses the radical
  disk initially and meets it later.

In both cases `B_i ∩ B_j ∩ B_k ∋ 1` at time 0. *Hence a wall-local hypothesis stated with endpoint-wall
influence sets is not preserved along expansions.* The triple-intersection set `N_ij` must be used, or the
hypothesis must be imposed along the whole motion.

**Proposition A3 (sharpness of `d+2` for wall-by-wall positivity).** Let `k >= 2` and `D = d+2k`. Take any wall
whose polyhedron in `H` has the form `f + (Q × R^{2k−3})`, with `Q` a bounded polytope in a `(d+2)`-dimensional
`L_0` lying strictly inside the disk `|y|^2 < ρ^2`. For example, `Q` can be a `(d+2)`-simplex cut out by `d+3`
balls whose normals span `L`, so the local rank is `d+3`; this is realizable by choosing centers in `L` and
radii. Then near `u = 0`,
`∂_u^k m = ω_{2k−3} P(k−3/2, k) ∫_Q (ρ^2+u−|y|^2)^{−3/2} dy < 0`, because `P(k−3/2,k) < 0` (C4A).
So individual wall terms in (3.2) can be strictly negative once the local rank reaches `d+3`. Any proof beyond
Theorem A must use cancellation between walls or more geometry. Theorem B is such geometry. (This is a statement
about configurations in `R^{d+2k}`. We do not claim such a wall occurs along a BC motion with `d'_ij > 0`, and it
is not a counterexample to KP.)

## 5. Track B — radial convexity from the radical foot

**Lemma B1 (ownership polynomial; certificate C5a,b).** Define
`Φ(D_ij, D_il, D_jl, R_i, R_j, R_l) := 2D_ij(R_l−R_i−D_il) − (D_ij+R_i−R_j)(D_jl−D_il−D_ij)`. Then
`Φ = 2D_ij (π_i(f_ij) − π_l(f_ij))`, and `Φ` is symmetric under `i ↔ j`. So `Φ > 0` exactly when ball `l` strictly
power-owns the radical foot `f_ij`. Equivalently, `f_ij` lies strictly outside the halfspace `{π_i <= π_l}` of `H_ij`.

*Proof.* `π_i(f)−π_l(f) = R_l−R_i−D_il−2λ⟨p_i−p_l, p_j−p_i⟩` and `⟨p_i−p_l, p_j−p_i⟩ = (D_jl−D_il−D_ij)/2`. ∎

**Lemma B1′ (lower bounds along rays).** Let `Q = ∩_l {y ∈ R^{a'} : ⟨y,n_l⟩ <= c_l}` with all `c_l < 0` and
`a' >= 2`. Every ray from the origin meets `Q` in `[α(θ),∞)` or not at all, with
`α(θ) >= min_l |c_l|/|n_l| > 0`. So `σ_Q(R)` is nondecreasing, `h` is nondecreasing, and `h ≡ 0` near `0`.

*Proof.* If `⟨θ,n_l⟩ >= 0`, then `R⟨θ,n_l⟩ >= 0 > c_l` has no solution. Otherwise the constraint reads
`R >= c_l/⟨θ,n_l⟩ > 0`. ∎

**Theorem B.** Let `d >= 3`, `k = ⌈d/2⌉`, and let `p → p'` be an expansion with distinct initial centers.
Suppose every changed pair `(i,j)` with `B_i ∩ B_j ≠ ∅` satisfies one of:

* **(a)** `jrank(N_ij) <= d+2`; or
* **(b)** `jrank(N_ij) <= d+4`, and for every `l ∈ N_ij∖{i,j}` and every `σ ∈ [0,1]`,
  `Φ(D_ij(σ), D_il(σ), D_jl(σ), R_i, R_j, R_l) > 0`, where `D(σ) = (1−σ)D + σD'`.

Then KP holds for `p → p'`. For `d ∈ {3,4}` the rank bound in (b) is automatic (`jrank <= 2d <= d+4`), so (b) is
just the radial condition.

*Proof.* Case (a) is Theorem A. In case (b), take `t ∈ (0,1)`. By (1.1) and Lemma B1, every
`l ∈ N^δ_ij(t) ⊆ N_ij` has `f_ij(t)` strictly outside its halfspace. So in Lemma 3.4 all `c_l < 0`.

If `a' <= 1`, then `ℓ <= 2 <= d+2` and case (a) applies. Otherwise Lemma B1′ gives `h' >= 0` (a measure) and
`h(0+) = 0`. Also `ℓ <= d+4` gives `b >= 2k−4`, so `K_b^{(k−1)} >= 0`. Hence
`∂_u^k m = ω_b K_b^{(k−1)} * h' >= 0`. Conclude with (3.2). ∎

**Why this is the right form of the #599 "radial convexity" test.** For `k = 2`, which is all that `d ∈ {3,4}`
needs, `∂_u^2 m >= 0` says exactly that the wall volume is **convex in `u = r^2`-shift**. Case (b) supplies this
because `m = M∘g` with `M` convex and nondecreasing and `g(u) = (ρ^2+u)_+^{(D−1)/2}` convex. For `k >= 3`, radial
lower bounds alone are not enough in our argument. One needs `b >= 2k−4`, and C4B shows the coefficient turns
negative at `b = 2k−5`. **Upper bounds along rays are harmful.** A ray leaving `P` inside the disk gives a
downward kink, and its delta enters `∂_u^2 m` with a negative sign.

**Lemma B2 (triangle identity; certificates C5c, C5d).** As a polynomial identity in
`(D_ij, D_il, D_jl, R_i, R_j, R_l)`,

    Φ_{ij|l} + Φ_{jl|i} + Φ_{li|j} = −(2(D_ijD_il + D_ijD_jl + D_ilD_jl) − D_ij^2 − D_il^2 − D_jl^2) = −16·Area^2 .

More precisely, `Φ_{ij|l} = −λ_l · 16·Area^2`, where `λ_l` is the barycentric coordinate of the radical center
at vertex `l`. **Consequence:** at most two of the three radical feet of any triangle are strictly owned by the
opposite ball. So three changed walls `(i,j), (j,l), (i,l)` with `B_i ∩ B_j ∩ B_l ≠ ∅` can never all be handled
by (b) at the same time.

**Example E4 (local certificate for (b) where (a) fails; certificate C9).** Take `d = 3` and `R = 2` for all
balls. The pair is `i = (−1,0,0) → (−6/5,0,0)` and `j = (1,0,0) → (6/5,0,0)`. Five balls `l` near the origin move
by `l' = (11/10)l + w_l`. Then:

* The configuration is an expansion on all 21 pairs.
* The origin lies in all 7 balls, so `N_ij` is everything.
* `jrank(N_ij) = 6 > 5`, so (a) fails.
* Each `Φ_l(σ)` is positive on `[0,1]`, by exact quadratic certificates.

**5.4 Honest limitation (open).** A randomized search over `d = 3` two-rigid-body configurations
(`explore/search_thmB*.py`; exploration only, not a certificate) found **no complete** configuration in which
every changed wall satisfies (a) or (b) while some wall needs (b). Lemma B2 explains part of the obstruction.
Whether Theorem B is strictly stronger than Theorem A on complete configurations is **open**.

## 6. Track C — Gram, inertia, and the `R^{d+2}` question

**Lemma C2.** Let `G, G'` be the centered Gram matrices of `p, p'`, so `G = −½ J D J` (C2d). Then:

* `jrank(all) = dim(col G + col G') = rank(G+G')`.
* `n_+(G'−G) >= jrank − rank G` and `n_−(G'−G) >= jrank − rank G'`.

*Proof.* `rank(G+G') = dim(col G + col G')` holds for PSD matrices, and this equals the rank of the stacked
coordinates, i.e. `jrank`. For the inertia bound: on `ker G`, the form `x^T(G'−G)x = x^T G'x` is PSD. Its rank
there is `dim ker G − dim(ker G ∩ ker G') = (N−rank G) − (N−jrank)`. ∎

**Proposition C1 ([BC] Lemma 1 + Remark 1; N0).** If `jrank(all) <= d+2`, then KP holds for unions and
intersections. The reason is that the BC motion then has piecewise-constant affine span of dimension `<= d+2`.
BC Cor. 3 (`p_i − p'_i` in a 2-plane) and Cor. 4 (`N <= d+3`) are special cases. Equivalently, there is an affine
map `A` with `p'_i − Ap_i` in a fixed 2-plane.

**Corollary C3.** If `n_+(G'−G) <= d+2−rank G` or `n_−(G'−G) <= d+2−rank G'`, then KP holds. In particular
**at most two positive or at most two negative eigenvalues of `G'−G` suffice, in every dimension and for every
cardinality.** This answers the brief's question affirmatively, but the substance is BC Remark 1. Certificate
E3b has `inertia(G'−G) = (2,2,3)` and `rank(G'−G) = 4`, so the inertia test strictly extends `rank(G'−G) <= 2`.

**Remark C4 (no characterization).** `jrank <= d+2` characterizes exactly when *the BC/Gram-linear motion*
fits in `R^{d+2}`. It does **not** characterize the existence of *some* monotone motion in `R^{d+2}`. In E3
(certificate C8), three straight-line outward moves of hull vertices give a monotone motion inside `R^3`, yet
`jrank = 6` and `inertia(G'−G) = (3,3,1)`. [CTZ] shows that in general no characterization by a fixed extra
dimension can hold.

## 7. Verification receipts

| Artifact | Result |
|---|---|
| `python3 -I -B verify_kp599.py` | `VERIFY_KP599: ALL 77 CHECKS PASS` (≈0.3 s) |
| `python3 -I -B independent_recheck.py` | `INDEPENDENT_RECHECK: 76/76 claims confirmed` (≈1.1 s) |
| `python3 -I -B mutate_kp599.py` | `53 mutants, 53 killed, 0 survived, 0 invalid` (all killed by a failing check, rc=1) |
| `python3 -I -B run_r4.py` | `R4: 9/9 runs exit 0 with empty stderr; stdout parity per script: YES` |

* **Hygiene.** No float literals or calls, no `/` or `//`, no `assert`, and imports limited to
  `sys, ast, fractions` in both verifiers. Each verifier enforces this on itself by AST check, and the
  independent one also checks the primary verifier.
* **Independence.** The re-checker shares no code. It uses different algorithms: Bareiss rank,
  Faddeev–LeVerrier characteristic polynomial with Descartes' rule for inertia, and a grid `{0..3}^6`
  determination proof of the polynomial identities.
* **Mutant coverage.** Certificate and data tampering, matrix and sign flips, counterexample invalidation, and
  AST injections.
* **R4 history.** The first R4 run caught `ResourceWarning`s under `-W error` from unclosed files. These were
  fixed, and the final run is clean.
* **Pinned files.** All release files are pinned in `SHA256SUMS`, including the two archived prior-art PDFs.
* **CPU.** At most 2 workers were used, only during exploration. All verification runs are sequential, and
  temporary directories are removed.

## 8. Novelty separation (summary; full table in `PRIOR_ART_KP599.md`)

* **N0:**
  * Prop. C1 (BC Remark 1).
  * Cor. A1 (Gorbovickis Thm 1.3).
  * The `s`-derivative mechanism ([G], [BC Remark 3]).
  * Csikós' formula, the BC motion, and Kirszbraun.
* **N1_provisional:**
  * Theorem A as stated, with a complete distributional proof. Credit for the formulation belongs to the
    #599 author's lead.
  * Theorem B, the precise radial criterion with the `d+4` rank and its `b >= 2k−4` limit. Credit for the idea
    belongs to the #599 lead.
  * Prop. A2 (non-monotone wall-disk influence).
  * Prop. A3 (sharpness).
  * Lemma C2 and Cor. C3 (inertia form; minor).
  * The use of Lemma B2. The identity itself is likely classical.

## 9. Limitations and open questions

1. KP remains open for `d >= 3`. Theorems A and B are conditional criteria for **unions**. The intersection
   analogue would use farthest-point walls with reversed signs and is not done here.
2. Theorem B's hypothesis (b) is time-dependent. It is checkable exactly (quadratics in `σ`), but no complete
   configuration separating B from A was found (§5.4).
3. Open: do negative wall terms (Prop. A3) actually occur along BC motions of `d`-dimensional expansions? If
   not, BC Remark 3 might hold for structural reasons. If they do, cancellation between walls is unavoidable.
4. Open: a version of Theorem A in which the rank hypothesis is checked along the motion. This could use
   `N^δ_ij(t)` and time-dependent ranks, possibly via a better choice of motion than BC's. Such a version could
   cover configurations whose initial influence sets are large but shrink immediately.
