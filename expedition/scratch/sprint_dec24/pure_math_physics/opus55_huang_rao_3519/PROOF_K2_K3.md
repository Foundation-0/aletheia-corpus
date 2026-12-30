# Ranks k = 2 and k = 3 of Huang–Rao Question 5.1 (gap of three), with exact thresholds

Notation: `D(n,k) = C(n-2,k-2)`. A point is *high* if its degree exceeds `D(n,k)`.
The claim at rank `k` is: at most `k+1` high points (equivalently `d_{k+2} <= D`).

Throughout, enlarging a family can only raise degrees, so it suffices to prove the
claim for **maximal** intersecting families.

## Lemma 0 (kernel form of a maximal intersecting family), `n >= 2k`

Let `F ⊆ C([n],k)` be maximal intersecting and let `𝒯` be the set of inclusion-minimal
covers (transversals) of `F` of size at most `k`. Then

1. `F = { A ∈ C([n],k) : A ⊇ T for some T ∈ 𝒯 }`;
2. `𝒯` is an intersecting antichain.

*Proof.* (1) A member of `F` meets every member, so it is a cover of size `k` and contains a
minimal cover. Conversely a `k`-set `A` containing a cover is itself a cover, so `F ∪ {A}` is
intersecting and maximality gives `A ∈ F`. (2) If `T1, T2 ∈ 𝒯` were disjoint, extend them to
disjoint `k`-sets (possible as `n >= 2k`); both lie in `F` by (1), a contradiction. Minimality
gives the antichain property. ∎

## Theorem A (k = 2). For every `n >= 4`, every intersecting `F ⊆ C([n],2)` has `d_4(F) <= 1 = D(n,2)`.

*Proof.* Two disjoint edges are forbidden. If `F` has two edges `ab, ac`, every further edge
meets both, so it contains `a` or equals `bc`. Hence `F` is a star (every degree except the
centre is `<= 1`) or a subfamily of a triangle (at most 3 points have positive degree,
so `d_4 = 0`). ∎

(The verifier re-checks "every intersecting graph is a star or a sub-triangle" exhaustively for `n <= 6`.)

## Lemma 1 (two-covers of a non-star triple system)

If `B1, B2, B3` are pairwise-intersecting 3-sets with `B1 ∩ B2 ∩ B3 = ∅`, then at most 7 pairs
meet all three. Hence every intersecting 3-graph `G` with no point common to all members
(τ(G) >= 2) has at most 7 two-element covers.

*Proof.* A pair meeting all three sets lies inside `B1 ∪ B2 ∪ B3` (at most 9 points). The pair
cannot contain a point outside the union, because the other point would have to lie in all three
sets. Exhaustive enumeration (verifier, check `L1`) gives the maximum value 7, attained by
`{012, 013, 234}`. For a general `G` with no common point, choose `B1 ∈ G`. For each `b ∈ B1`
choose a member avoiding `b`, which exists because no point is common to all members. Three
members of `G` with empty common intersection result, and the covers of `G` are among their covers. ∎

## Theorem B (k = 3). For every `n >= 8`, every intersecting `F ⊆ C([n],3)` has `d_5(F) <= n-2 = D(n,3)`.
For `n = 7` the bound fails: `F = C([5],3)` has five points of degree `6 > 5`.

So the exact threshold for rank 3 is `n_0(3) = 8`, and in particular gap three (`n >= 9`) holds.

*Proof for `n >= 9` (by hand).* Let `F` be maximal intersecting with kernel `𝒯` (Lemma 0).
Suppose 5 points have degree `>= n-1`.

**Case τ = 1** (`𝒯` contains a singleton `{x}`). All 3-sets through `x` lie in `F`. A member `B`
avoiding `x` would be disjoint from some 3-set `{x,u,v}` with `u,v ∉ B` (here `n >= 6`).
So `F` is the full star at `x`, and every other point has degree `n-2`. One high point.

**Case τ = 3** (`𝒯` has no sets of size `<= 2`). For a point `y` let `G` be the members avoiding
`y`. The pairs `{u,v}` with `{y,u,v} ∈ F` are 2-covers of `G`. Also, no point `b` is common to all
members of `G`, since otherwise `{y,b}` would be a 2-cover of `F`. By Lemma 1, `d_y <= 7 < n-1`
whenever `n >= 9`. No high points.

**Case τ = 2.** The 2-sets of `𝒯` form a nonempty intersecting graph: a triangle or a star.

*Triangle `abc`.* A 3-set of `𝒯` would meet all three edges, so it would contain two of `a,b,c`
and hence an edge, which contradicts the antichain property. So `𝒯 = {ab,bc,ca}`, and a point `y ∉ {a,b,c}` has
degree 3 `< n-1`. At most 3 high points.

*Star, centre `x`, leaf set `L`, `s = |L|`.* Let `𝒜` (resp. `ℬ`) be the 3-sets of `𝒯`
containing (resp. avoiding) `x`. Members of `𝒜` contain no leaf. Members of `ℬ` contain all of
`L` because they meet every edge `xℓ`, so `ℬ ≠ ∅` forces `s <= 3`. If `ℬ = ∅` then `F` is
contained in the star at `x`, which is Case τ = 1. Exact degrees:
`d_ℓ = (n-2) + |ℬ|` for a leaf `ℓ`, and `d_y = s + a_y + b_y` for `y ∉ L ∪ {x}`, where `a_y, b_y` are
the numbers of members of `𝒜, ℬ` containing `y`.

* `s = 3`: `ℬ = {L}` and `𝒜 = ∅` (a 3-set through `x` with no leaf misses `L`). Non-leaves have
  degree 3. High points: `x` and the 3 leaves, 4 in total. This is the Hilton–Milner family.
* `s = 2`: `ℬ = {L ∪ {w} : w ∈ W}`. Each member of `𝒜` contains `x` and all of `W`.
  `|W| >= 3`: `𝒜 = ∅`, non-leaves have degree `<= 3`. `|W| = 2`: `|𝒜| <= 1`, so non-leaves have
  degree `<= 4 < n-1`. `|W| = 1`: `𝒜 ⊆ {{x,w,u}}`, `d_w <= 3 + (n-4) = n-1` and every other
  non-leaf has degree `<= 3`. At most `x, ℓ1, ℓ2, w` are high, 4 in total.
* `s = 1`: `ℬ = {ℓ} * H` for a nonempty graph `H` on `V' = [n] \ {x,ℓ}`, and
  `𝒜 = {x} * A'` where every edge of `A'` is a 2-element vertex cover of `H`.
  For `y ∈ V'`, `d_y = 1 + deg_{A'}(y) + deg_H(y)`, so `y` is high only if
  `deg_{A'}(y) + deg_H(y) >= n-2`.
  If `A' = ∅`, then `d_y <= 1 + (n-3) < n-1`.
  If `H` is a single edge `ab`, only `a, b` can be high.
  If `H` is a star with `>= 2` edges and centre `c`, only `c` can be high (a leaf `a` of `H` has `deg_H(a) = 1` and `deg_{A'}(a) <= 2`, and a point outside `H` has `deg_{A'} = 1`, so these have degree `<= 4 < n-1`).
  If `H` is not a star, fix an edge `uw ∈ A'`. Every `y ∉ {u,w}` has `deg_H(y) <= 2` and
  `deg_{A'}(y) <= 2`, so `d_y <= 5 < n-1` (here `n >= 7`).
  In all cases at most 2 high points lie in `V'`, so at most 4 in total.

In every case at most 4 = k+1 points are high, a contradiction. ∎

*Proof for `n = 8` (and independent re-proof for `9 <= n <= 12`).* This is an exact branch-and-bound
infeasibility search (`verify_hr3519_exact.py`, check `BNB`, re-run independently in
`independent_recheck.py`). It searches for an intersecting `F ⊆ C([n],3)` with `d_i >= n-1` for
all `i ∈ T = {0,…,4}`. By symmetry `T` may be taken to be the 5 highest-degree points.
Shifting `S_{ij}` with `i < j` both outside `T` preserves intersection and every degree in `T`.
So `F` may also be assumed shifted on the complement of `T`. The search is exhaustive under
this normalisation and reports infeasibility.
