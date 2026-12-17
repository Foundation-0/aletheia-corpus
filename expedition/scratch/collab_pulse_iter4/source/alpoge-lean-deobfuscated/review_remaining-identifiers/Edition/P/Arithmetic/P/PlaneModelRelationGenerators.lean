/- Reading edition
Constructs generators of bounded scaled size for the linear relations among a finite
family of elements with bounded rational expressions on a plane model.
-/

module
public import P.Arithmetic.L.LinearRelationsViaSmallHeightMatrix
public import P.Arithmetic.B.BoundedMatrixKernelGenerators

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {E : F[X][Y]}
  (hE : IsPlaneModel x y E) (hSizeLe29 : (scaledHeightSize F J).bivariatePolySize.size E ≤ G^[i] b)
include hG hE hSizeLe29

theorem IsPlaneModel.exists_bounded_relation_generators3 {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, HasBoundedRationalExpression2 F J x y (G^[i] b) (u a)) :
    ∃ z : ι → ι → F, (∀ a l, (scaledHeightSize F J).size (z a l) ≤ G^[i + 22] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  obtain ⟨N, M, hMs, hM⟩ := IsPlaneModel.exists_small_matrix_for_relations hG hE hSizeLe29 hι hu
  obtain ⟨z, hzs, hz⟩ := exists_bounded_kernel_generators hG (hG.up hι (by omega)) hMs
  exact ⟨z, fun a l => hG.up (hzs a l) (by omega), fun c => (hM c).trans (hz c)⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
