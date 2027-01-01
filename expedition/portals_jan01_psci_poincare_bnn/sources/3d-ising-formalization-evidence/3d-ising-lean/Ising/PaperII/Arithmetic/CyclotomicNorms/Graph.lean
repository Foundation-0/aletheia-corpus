import Ising.PaperII.Arithmetic.CyclotomicNorms.Definitions

set_option autoImplicit false

/-!
# Paper II, stage P2B: vertex fugacities on an induced subgraph (Appendix A.1)

Source: `appendices/A-finite-lattice.tex`, l.46-60 of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`: "For the induced graph on `D ⊆ Λ`, let
`e_D(S)` count the edges of this graph with both endpoints in `S ⊆ D`. Put
`Q_D(𝐭, y) = Σ_{S ⊆ D} y^{3|S| - e_D(S)} ∏_{v ∈ S} t_v = Q_G(𝐭, y)|_{t_v = 0, v ∉ D}`. … Since
`e_D(S) = e_G(S)` for `S ⊆ D`, the weight of `S` relative to the all-plus configuration is
independent of the ambient box. With `Q_∅ = 1` …".

The statements are for an arbitrary graph `G` on a vertex type `W` (the paper's `G` is the
nearest-neighbour graph of a box `Λ ⊆ ℤ³`); `p2B_QD G D ∈ ℤ[y][t_v : v ∈ W]`.

* `p2B_edgesIn_induced`: `e_D(S) = e_G(S)` for `S ⊆ D`;
* `p2B_QD_restrict`: `Q_D = Q_Λ|_{t_v = 0, v ∉ D}` for `D ⊆ Λ`, the left side formed with the
  induced graph on `D`;
* `p2B_QD_induced`: the polynomial of `D` is the same in the induced graph and in the ambient
  graph ("independent of the ambient box");
* `p2B_QD_empty`: `Q_∅ = 1`.
-/

open Polynomial

namespace Ising3D

variable {W : Type*} [DecidableEq W]

/-- **"`e_D(S) = e_G(S)` for `S ⊆ D`."** -/
theorem p2B_edgesIn_induced (G : SimpleGraph W) [DecidableRel G.Adj] (D S : Finset W)
    (hS : S ⊆ D) : p2B_edgesIn (p2B_induced G D) S = p2B_edgesIn G S := by
  unfold p2B_edgesIn
  congr 1
  refine Finset.filter_congr fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [Finset.mk_mem_sym2_iff] at he
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hS he.1, hS he.2⟩⟩

/-- **"The weight of `S` relative to the all-plus configuration is independent of the ambient
box"**: the polynomial `Q_D` formed with the induced graph on `D` is the one formed with
`G`. -/
theorem p2B_QD_induced (G : SimpleGraph W) [DecidableRel G.Adj] (D : Finset W) :
    p2B_QD (p2B_induced G D) D = p2B_QD G D := by
  unfold p2B_QD
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [p2B_edgesIn_induced G D S (Finset.mem_powerset.mp hS)]

/-- **`Q_D(𝐭, y) = Q_G(𝐭, y)|_{t_v = 0, v ∉ D}`** for `D ⊆ Λ` (display of Appendix A.1). -/
theorem p2B_QD_restrict (G : SimpleGraph W) [DecidableRel G.Adj] (Λ D : Finset W)
    (hD : D ⊆ Λ) :
    MvPolynomial.aeval (fun v ↦ if v ∈ D then (MvPolynomial.X v : MvPolynomial W ℤ[X]) else 0)
      (p2B_QD G Λ) = p2B_QD (p2B_induced G D) D := by
  have hterm : ∀ S : Finset W, MvPolynomial.aeval
      (fun v ↦ if v ∈ D then (MvPolynomial.X v : MvPolynomial W ℤ[X]) else 0)
      (MvPolynomial.C ((X : ℤ[X]) ^ (3 * S.card - p2B_edgesIn G S)) *
        ∏ v ∈ S, MvPolynomial.X v) =
      if S ⊆ D then MvPolynomial.C ((X : ℤ[X]) ^ (3 * S.card - p2B_edgesIn G S)) *
        ∏ v ∈ S, MvPolynomial.X v else 0 := by
    intro S
    rw [map_mul, map_prod, MvPolynomial.aeval_C]
    simp only [MvPolynomial.aeval_X]
    split_ifs with h
    · have h1 : ∀ v ∈ S, (if v ∈ D then (MvPolynomial.X v : MvPolynomial W ℤ[X]) else 0) =
          MvPolynomial.X v := fun v hv ↦ by simp [h hv]
      rw [Finset.prod_congr rfl h1, MvPolynomial.algebraMap_eq]
    · obtain ⟨v, hv, hvD⟩ := Finset.not_subset.mp h
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hv (by simp [hvD]))
  rw [p2B_QD_induced, p2B_QD, p2B_QD, map_sum, Finset.sum_congr rfl fun S _ ↦ hterm S,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hD, h⟩⟩

/-- **"`Q_∅ = 1`."** -/
theorem p2B_QD_empty (G : SimpleGraph W) [DecidableRel G.Adj] : p2B_QD G ∅ = 1 := by
  simp [p2B_QD, p2B_edgesIn]

end Ising3D
