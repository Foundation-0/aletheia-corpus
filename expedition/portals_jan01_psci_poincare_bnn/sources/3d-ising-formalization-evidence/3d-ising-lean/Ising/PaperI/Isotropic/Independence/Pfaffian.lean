import Ising.Shared.Lattice.Determinants.Main

/-!
# The Pfaffian of the half-edge matrix (proof of `prop:det`, l.1393-1403)

For a finite graph `X` without loops, with half-edges (darts) `𝓗_X`, the manuscript puts
`M = B + z (Uᵗ U + I)` over `𝔽₂[z]` (`B` the flip of half-edges, `U` the vertex/half-edge
incidence matrix) and asserts (audit entry DTp2)

`Pf M = Σ_{∂A = 0} z^{|A|} Π_a (d_A(a) - 1)!! = Σ_{∂A = 0} z^{|A|} = D̄_X`.

Over a ring of characteristic two the Pfaffian of an alternating matrix is the sum over the
perfect matchings of the products of the entries, i.e. the hafnian `evenDetHaf`
(`EvenDetHaf.lean`), which is how the manuscript itself writes `Pf M` (l.1393-1396).

* `combQI_halfEdgeMat`: the matrix `M` (in the library's notation `J₀ + z (1 + U Uᵗ)`, the
  incidence matrix of the library being dart × vertex);
* `combQI_halfEdgeMat_isSymm`, `combQI_halfEdgeMat_diag`: `M` is alternating in
  characteristic two (symmetric with zero diagonal);
* `combQI_doubleFactorial_pred_odd`: `(d - 1)!!` is odd for even `d` (with `(-1)!! = 1`: in
  Lean `0 - 1 = 0` and `0‼ = 1`);
* `combQI_pfaffian_halfEdge`: the displayed chain of equalities, over a reduced ring of
  characteristic two (such as `𝔽₂[z]`, the setting of the manuscript).

Proof. `(Pf M)² = det M` (`evenDet_det_eq_haf_sq`), `det M = Σ_S z^{2|S|} Π_a (1 + deg_S a)`
(`evenDet_det_flip_add_smul`) `= (Σ_{S even} z^{|S|})²` (`evenDet_sq_sum_even`), and squaring is
injective in a reduced ring of characteristic two. The manuscript obtains the first equality
from the bijection between perfect matchings and pairs (even edge set, matchings of its
half-edges at every vertex), which is valid over every commutative ring; in characteristic two
the factors `(d - 1)!!` are `1`, so both routes prove the same displayed statement.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [CommRing A]

/-- `(2h + 1)!!` is odd. -/
theorem combQI_odd_doubleFactorial (h : ℕ) : Odd (Nat.doubleFactorial (2 * h + 1)) := by
  induction h with
  | zero => exact odd_one
  | succ h ih =>
    have e : 2 * (h + 1) + 1 = (2 * h + 1) + 2 := by ring
    rw [e, Nat.doubleFactorial_add_two]
    exact Odd.mul ⟨h + 1, by ring⟩ ih

/-- `(d - 1)!!` is odd for even `d`, with the convention `(-1)!! = 1` of the manuscript
(l.1397): for `d = 0` the natural number `d - 1` is `0` and `0‼ = 1`. -/
theorem combQI_doubleFactorial_pred_odd {d : ℕ} (hd : Even d) :
    Odd (Nat.doubleFactorial (d - 1)) := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact odd_one
  · obtain ⟨h, rfl⟩ : ∃ h, k = h + 1 := ⟨k - 1, by omega⟩
    have e : h + 1 + (h + 1) - 1 = 2 * h + 1 := by omega
    rw [e]
    exact combQI_odd_doubleFactorial h

/-- The half-edge matrix `M = B + z (Uᵗ U + I)` of the proof of `prop:det` (l.1389-1391): `B`
is the permutation matrix of the flip of half-edges and `Uᵗ U` has entry `1` at `(h, k)` iff
`h` and `k` are attached to the same vertex. -/
def combQI_halfEdgeMat (A : Type*) [CommRing A] (E : Finset (Sym2 V)) (z : A) :
    Matrix (evenDetDart E) (evenDetDart E) A :=
  evenDetPermMat A (evenDetFlip E) +
    z • (1 + evenDetInc A E univ * (evenDetInc A E univ).transpose)

/-- The half-edge matrix is symmetric. -/
theorem combQI_halfEdgeMat_isSymm (E : Finset (Sym2 V)) (z : A) :
    (combQI_halfEdgeMat A E z).IsSymm :=
  (evenDetPermMat_isSymm _ (evenDetFlip_invol E)).add
    ((Matrix.isSymm_one.add (Matrix.isSymm_mul_transpose_self _)).smul z)

/-- In characteristic two, for a graph without loops, the half-edge matrix has zero diagonal;
with `combQI_halfEdgeMat_isSymm` this is "`M` is alternating" (l.1392). -/
theorem combQI_halfEdgeMat_diag [CharP A 2] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (z : A) (h : evenDetDart E) :
    combQI_halfEdgeMat A E z h h = 0 := by
  have h1 : h ≠ evenDetFlip E h := (evenDetFlip_ne E hE h).symm
  have h2 : (2 : A) = 0 := CharTwo.two_eq_zero
  rw [combQI_halfEdgeMat, Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply_eq, evenDetInc_mul_transpose_apply]
  simp only [evenDetPermMat, Matrix.of_apply, h1, ↓reduceIte, Finset.mem_univ, and_self,
    smul_eq_mul, zero_add]
  linear_combination z * h2

/-- **The Pfaffian of the half-edge matrix** (l.1393-1403, audit DTp2). Let `A` be a reduced
ring of characteristic two (for instance `𝔽₂[z]`), `E` the edge set of a graph without loops and
`w` the weight on unordered pairs of half-edges given by the entries of
`M = B + z (Uᵗ U + I)`. Then the sum over the perfect matchings of the half-edges
(`evenDetHaf w`, the Pfaffian of `M` in characteristic two) is

`Pf M = Σ_{∂S = 0} z^{|S|} Π_a (d_S(a) - 1)!! = Σ_{∂S = 0} z^{|S|}`,

the sums running over the even edge sets `S ⊆ E` and `d_S(a)` being the degree of `a` in `S`.
The right-hand side is the reduction `D̄_X` of the even-subgraph polynomial. -/
theorem combQI_pfaffian_halfEdge [CharP A 2] [IsReduced A] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (z : A) (w : Sym2 (evenDetDart E) → A)
    (hw : ∀ h k, w s(h, k) = combQI_halfEdgeMat A E z h k) :
    evenDetHaf w =
        ∑ S ∈ E.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
          z ^ S.card *
            ∏ a : V, ((Nat.doubleFactorial ((S.filter (fun e ↦ a ∈ e)).card - 1) : ℕ) : A) ∧
      ∑ S ∈ E.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
          z ^ S.card *
            ∏ a : V, ((Nat.doubleFactorial ((S.filter (fun e ↦ a ∈ e)).card - 1) : ℕ) : A) =
        ∑ S ∈ E.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
          z ^ S.card := by
  have h2 : (2 : A) = 0 := CharTwo.two_eq_zero
  -- the double factorials are `1` in characteristic two
  have hsecond : ∑ S ∈ E.powerset.filter
        (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
        z ^ S.card *
          ∏ a : V, ((Nat.doubleFactorial ((S.filter (fun e ↦ a ∈ e)).card - 1) : ℕ) : A) =
      ∑ S ∈ E.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
        z ^ S.card := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hev := (Finset.mem_filter.mp hS).2
    rw [Finset.prod_eq_one, mul_one]
    intro a _
    obtain ⟨k, hk⟩ := combQI_doubleFactorial_pred_odd (hev a)
    rw [hk]
    push_cast
    linear_combination (k : A) * h2
  refine ⟨?_, hsecond⟩
  rw [hsecond]
  -- `(Pf M)² = det M = (Σ_{S even} z^{|S|})²`
  have hM : (Matrix.of fun i j ↦ w s(i, j)) = combQI_halfEdgeMat A E z := by
    ext i j
    rw [Matrix.of_apply, hw]
  have hdet := evenDet_det_eq_haf_sq w (fun i ↦ by rw [hw, combQI_halfEdgeMat_diag E hE])
  rw [hM, combQI_halfEdgeMat, evenDet_det_flip_add_smul E hE z, ← evenDet_sq_sum_even E z]
    at hdet
  have hfrob := frobenius_inj A 2
  apply hfrob
  rw [frobenius_def, frobenius_def]
  exact hdet.symm

end Ising3D
