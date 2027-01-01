import Ising.PaperII.Arithmetic.CyclotomicNorms.Log
import Ising.PaperII.Arithmetic.CyclotomicNorms.Graph
import Ising.PaperII.Arithmetic.TraceFormula.Cubic
import Ising.PaperII.Arithmetic.TraceFormula.Four
import Ising.PaperII.Numerics.WalkRecursion.Exact

set_option autoImplicit false

/-!
# Paper II, stage P2G: the occupation ratio on a general graph (definitions)

Source: `sections/03-galois-construction.tex`, l.475-650 of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/` (Section "Volume independence of the
coefficients at fixed order"): the lattice-gas polynomial `P_G(λ)`, the vertex deletion identity
(eq:vertex-split), the recursion (eq:vertex-ratio) for the occupation ratio, (eq:torus-ratio) and
the proof of Lemma `lem:stabilize`.

## The setting

* A graph is a `SimpleGraph Λ` on an arbitrary vertex type `Λ` together with a finite set `W` of
  vertices: the finite graph meant is the graph induced by `G` on `W`. The paper's finite graph
  is the case `W = Finset.univ`; the paper's `G - v` is `W.erase v`. Plus-boundary regions of a
  lattice are the case `Λ = ℤ^d`.
* `w : Sym2 Λ → R` is a weight on each edge, the paper's `q = 1/y` being the constant weight;
  the weights `q_i = 1/y_i` of Appendices G and H are the case `p2G_stepW`.
* `a : Λ → R` are the activities, the paper's `λ_i`.

`R` is a commutative ring. Where a quotient occurs, `R = A⟦X⟧` (the paper: `A = E = ℚ(y)`,
`X = t`), the activities have constant term zero ("positive order in `t`"), and the quotient by
a series `F` with constant term one is the product with `PowerSeries.invOfUnit F 1`.

## Objects

* `p2G_edges G S`, the edges with both ends in `S` (so that `e_G(S) = p2B_edgesIn G S` is its
  cardinality); `p2G_wt G w a S = ∏_{i ∈ S} λ_i ∏_{e ⊆ S} q_e`.
* `p2G_P G w W a = Σ_{S ⊆ W} p2G_wt G w a S`, the paper's `P_G(λ)`; `p2G_occ G w W a v`, the part
  of the sum with `v ∈ S` ("the contribution to `P_G` with `v` occupied").
* `p2G_ratio G w W a v`, the occupation ratio `𝓡_v`: the contribution with `v` occupied over the
  contribution `p2G_P G w (W.erase v) a` with `v` unoccupied.
* `p2G_Enum G W v nb`: `nb : Fin d → Λ` is an ordering `w_1, …, w_d` of the neighbours of `v` in
  `W`, without repetition. `p2G_shift w v nb i a`: the activities after `i` shifts, i.e.
  `λ_{w_j}` is multiplied by `q_{v w_j}` for the first `i` neighbours. The paper's `λ^{(i)}`,
  `i = 1, …, d + 1`, is `p2G_shift w v nb (i - 1) a`, its `w_i` is `nb (i - 1)`.
* `p2G_factor q R = (1 + q R)/(1 + R)`, the factor of a neighbour in (eq:vertex-ratio).
* `p2G_ball G W v ℓ`, the vertices of `W` at distance at most `ℓ` from `v` in the graph induced on
  `W`; `p2G_BallIso … ℓ φ`: `φ` is an isomorphism of the balls `B_ℓ(G, v)` and `B_ℓ(G', v')`
  "with their activities".
* `p2G_stepGraph u`, the graph on an additive group `H` whose edges join `x` and `x + u_i`;
  `p2G_stepW u c`, the weight `c_i` on the edges in direction `i`; `p2G_stepBonds u S`, the bonds
  `(x, i)` inside `S`. The nearest-neighbour graph of the torus `Λ_L` is `p2G_torusGraph L`, that
  of `ℤ³` is `p2G_siteGraph`.
* `p2G_lam = t y³` and `p2G_q = y⁻¹` in `E⟦t⟧`, `E = ℚ(y)`; `p2G_torusR L o`, the ratio `𝓡_o` of
  the torus; `p2G_siteR V o`, the ratio of a finite `V ⊆ ℤ³` with plus boundary.
* `p2G_QVo L o = Q_{V,o} = Σ_{S ∋ o} t^{|S|} y^{3|S| - e(S)} ∈ ℤ[y][t]`.
-/

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### The lattice gas on a finite graph -/

section Gas

variable {Λ : Type*} [DecidableEq Λ] {R : Type*} [CommRing R]

/-- The edges of `G` with both ends in `S`. -/
def p2G_edges (G : SimpleGraph Λ) [DecidableRel G.Adj] (S : Finset Λ) : Finset (Sym2 Λ) :=
  S.sym2.filter fun e ↦ e ∈ G.edgeSet

/-- The lattice-gas weight `∏_{i ∈ S} λ_i ∏_{e ⊆ S} q_e` of the set `S` of occupied vertices. -/
def p2G_wt (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (a : Λ → R)
    (S : Finset Λ) : R :=
  (∏ i ∈ S, a i) * ∏ e ∈ p2G_edges G S, w e

/-- The lattice-gas partition function `P_G(λ) = Σ_{S ⊆ W} ∏_{i ∈ S} λ_i ∏_{e ⊆ S} q_e` of the
graph induced by `G` on `W` (§3 l.485-489; there `q_e = q` for every edge). -/
def p2G_P (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (W : Finset Λ)
    (a : Λ → R) : R :=
  ∑ S ∈ W.powerset, p2G_wt G w a S

/-- The contribution to `P_G(λ)` of the configurations in which the vertex `v` is occupied. -/
def p2G_occ (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (W : Finset Λ)
    (a : Λ → R) (v : Λ) : R :=
  ∑ S ∈ W.powerset.filter (fun S ↦ v ∈ S), p2G_wt G w a S

/-- `nb = (w_1, …, w_d)` is an ordering of the neighbours of `v` in the graph induced on `W`:
no repetition, and the values are exactly the neighbours. -/
def p2G_Enum (G : SimpleGraph Λ) (W : Finset Λ) (v : Λ) {d : ℕ} (nb : Fin d → Λ) : Prop :=
  Function.Injective nb ∧ ∀ x, (∃ i, nb i = x) ↔ x ∈ W ∧ G.Adj v x

/-- The activities after the shifts of the first `i` neighbours of `v` in the ordering `nb`:
`λ_{w_j}` is multiplied by the weight of the edge `{v, w_j}` for `j < i` (§3 l.507-509). The
paper's `λ^{(i)}`, `1 ≤ i ≤ d + 1`, is `p2G_shift w v nb (i - 1) a`. -/
def p2G_shift (w : Sym2 Λ → R) (v : Λ) {d : ℕ} (nb : Fin d → Λ) (i : ℕ) (a : Λ → R) : Λ → R :=
  fun x ↦ if ∃ j : Fin d, (j : ℕ) < i ∧ nb j = x then w s(v, x) * a x else a x

/-- All neighbours of `v` shifted at once: `λ_x ↦ q_{vx} λ_x` for `x` adjacent to `v`. On `G - v`
it is `λ^{(d+1)}` for every ordering of the neighbours. -/
def p2G_full (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → R) (v : Λ) (a : Λ → R) :
    Λ → R :=
  fun x ↦ if G.Adj v x then w s(v, x) * a x else a x

end Gas

/-! ### The occupation ratio -/

section Ratio

variable {Λ : Type*} [DecidableEq Λ] {A : Type*} [CommRing A]

/-- The occupation ratio `𝓡_v`, "the ratio of the contribution to `P_G` with `v` occupied to that
with `v` unoccupied" (§3 l.503-505), a power series; the denominator
`P_{G-v}(λ) = p2G_P G w (W.erase v) a` has constant term one when the activities have positive
order. -/
def p2G_ratio (G : SimpleGraph Λ) [DecidableRel G.Adj] (w : Sym2 Λ → A⟦X⟧) (W : Finset Λ)
    (a : Λ → A⟦X⟧) (v : Λ) : A⟦X⟧ :=
  p2G_occ G w W a v * PowerSeries.invOfUnit (p2G_P G w (W.erase v) a) 1

/-- The factor `(1 + q 𝓡)/(1 + 𝓡)` of (eq:vertex-ratio). -/
def p2G_factor (q F : A⟦X⟧) : A⟦X⟧ := (1 + q * F) * PowerSeries.invOfUnit (1 + F) 1

end Ratio

/-! ### Balls -/

section Balls

/-- The vertex set of the ball `B_ℓ(G, v)`: the vertices of `W` at distance at most `ℓ` from `v`
in the graph induced by `G` on `W` (§3 l.564). -/
def p2G_ball {Λ : Type*} (G : SimpleGraph Λ) (W : Finset Λ) (v : Λ) (ℓ : ℕ) : Set Λ :=
  {x | x ∈ W ∧ (p2B_induced G W).edist v x ≤ ℓ}

/-- `φ` is an isomorphism from the ball `B_ℓ(G, v)` to the ball `B_ℓ(G', v')`, the graphs being
induced on `W` and on `W'`: a bijection of the vertex sets that maps root to root, preserves and
reflects adjacency, and preserves the edge weights and the activities ("the subgraph induced by
the vertices at distance at most `ℓ` from `v`, with their activities"). -/
structure p2G_BallIso {Λ Λ' R : Type*} (G : SimpleGraph Λ) (W : Finset Λ) (w : Sym2 Λ → R)
    (a : Λ → R) (v : Λ) (G' : SimpleGraph Λ') (W' : Finset Λ') (w' : Sym2 Λ' → R)
    (a' : Λ' → R) (v' : Λ') (ℓ : ℕ) (φ : Λ → Λ') : Prop where
  /-- `φ` is a bijection of the two balls -/
  bijOn : Set.BijOn φ (p2G_ball G W v ℓ) (p2G_ball G' W' v' ℓ)
  /-- `φ` maps the root to the root -/
  root : φ v = v'
  /-- `φ` preserves and reflects adjacency on the ball -/
  adj : ∀ x ∈ p2G_ball G W v ℓ, ∀ y ∈ p2G_ball G W v ℓ, G'.Adj (φ x) (φ y) ↔ G.Adj x y
  /-- `φ` preserves the edge weights on the ball -/
  weight : ∀ x ∈ p2G_ball G W v ℓ, ∀ y ∈ p2G_ball G W v ℓ, G.Adj x y →
    w' s(φ x, φ y) = w s(x, y)
  /-- `φ` preserves the activities on the ball -/
  act : ∀ x ∈ p2G_ball G W v ℓ, a' (φ x) = a x

end Balls

/-! ### Graphs given by steps: tori and lattices -/

section Steps

variable {H : Type*} [AddCommGroup H] {ι : Type*}

/-- The graph on an additive group `H` in which two distinct elements are adjacent when they
differ by one of the steps `u_i`: the torus and the lattices of the paper. -/
def p2G_stepGraph (u : ι → H) : SimpleGraph H where
  Adj x y := x ≠ y ∧ ∃ i, y = x + u i ∨ x = y + u i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ h1 ↦ h1.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in a step graph is decidable. -/
instance p2G_stepGraph_decidableRel [DecidableEq H] [Fintype ι] (u : ι → H) :
    DecidableRel (p2G_stepGraph u).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ ∃ i, y = x + u i ∨ x = y + u i))

/-- The edge weight that is `c_i` for every bond in direction `i` joining the two ends: the
factor `c_i` for `y = x + u_i` and for `x = y + u_i`. When no two steps are equal or opposite
(tori of side at least three, the lattices) the edge `{x, x + u_i}` has weight `c_i`
(`p2G_stepW_step`). On a torus of side two it is `c_i²`, the weight of the double bond. -/
def p2G_stepW [DecidableEq H] [Fintype ι] {R : Type*} [CommRing R] (u : ι → H) (c : ι → R) :
    Sym2 H → R :=
  Sym2.lift ⟨fun x y ↦ ∏ i, ((if y = x + u i then c i else 1) * if x = y + u i then c i else 1),
    fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _⟩

/-- The bonds `(x, i) = {x, x + u_i}` with both ends in `S`. For the three unit vectors of `ℤ³`
these are the `bonds S` of the library, for those of the torus `exAH_torusBonds L S`. -/
def p2G_stepBonds [DecidableEq H] [Fintype ι] (u : ι → H) (S : Finset H) : Finset (H × ι) :=
  (S ×ˢ Finset.univ).filter fun b ↦ b.1 + u b.2 ∈ S

/-- The nearest-neighbour graph of the torus `Λ_L = (ℤ/L)³` (§2 l.37-45). -/
abbrev p2G_torusGraph (L : ℕ) : SimpleGraph (InfraSite L) := p2G_stepGraph (infraUnit L)

/-- The nearest-neighbour graph of `ℤ³`. -/
abbrev p2G_siteGraph : SimpleGraph Site := p2G_stepGraph unitVec

end Steps

/-! ### The paper's activities and ratios over `E = ℚ(y)` -/

/-- The activity `λ = t y³` of a vertex without shifts, in `E⟦t⟧`, `E = ℚ(y)`. -/
def p2G_lam : (RatFunc ℚ)⟦X⟧ := PowerSeries.X * PowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ 3)

/-- The pair weight `q = y⁻¹`, a constant of `E⟦t⟧`, `E = ℚ(y)`. -/
def p2G_q : (RatFunc ℚ)⟦X⟧ := PowerSeries.C (RatFunc.X : RatFunc ℚ)⁻¹

/-- The occupation ratio `𝓡_o ∈ E⟦t⟧` of the vertex `o` of the torus `Λ_L`, for the activities
`t y³` and the pair weight `1/y`. -/
def p2G_torusR (L : ℕ) [NeZero L] (o : InfraSite L) : (RatFunc ℚ)⟦X⟧ :=
  p2G_ratio (p2G_torusGraph L) (fun _ ↦ p2G_q) Finset.univ (fun _ ↦ p2G_lam) o

/-- The occupation ratio `𝓡_o ∈ E⟦t⟧` of the site `o` of a finite `V ⊆ ℤ³` with plus boundary
conditions, for the activities `t y³` and the pair weight `1/y`. -/
def p2G_siteR (V : Finset Site) (o : Site) : (RatFunc ℚ)⟦X⟧ :=
  p2G_ratio p2G_siteGraph (fun _ ↦ p2G_q) V (fun _ ↦ p2G_lam) o

/-- `Q_{V,o}(t, y) = Σ_{S ∋ o} t^{|S|} y^{3|S| - e_G(S)}` on the torus `Λ_L` (§3 l.641-646), a
polynomial in `t` with coefficients in `ℤ[y]`; same conventions as `exAH_Q`. -/
def p2G_QVo (L : ℕ) [NeZero L] (o : InfraSite L) : (ℤ[X])[X] :=
  ∑ S ∈ (Finset.univ : Finset (Finset (InfraSite L))).filter (fun S ↦ o ∈ S),
    monomial S.card ((X : ℤ[X]) ^ (3 * S.card - (exAH_torusBonds L S).card))

end

end Ising3D
