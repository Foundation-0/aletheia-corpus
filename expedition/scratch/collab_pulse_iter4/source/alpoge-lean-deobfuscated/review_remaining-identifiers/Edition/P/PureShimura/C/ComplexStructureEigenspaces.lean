/- Reading edition
Relates fixed vectors of the upper and lower projections at a period point to the ±i
eigenspaces of the complex adjoint operator, and shows real parts of −i eigenvectors are
odd.
-/

import P.PureShimura.C.CayleyChartComplexProjectors
import P.PureShimura.C.ComplexStructureProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : Datum2} {y b : Vec2 D.n ℝ} {w : Vec2 D.n ℂ}

theorem upperProj_fixed_iff_eigen_I (h : y ∈ periodPoints2 D.L) : D.bracket2 y *ᵥ w = w ↔ D.complexAdjoint y *ᵥ w = I • w := ⟨fun e => by
  have := Upper.wt (tripotent_of_mem_period h) (v := w) (upperProj_eq D y ▸ e :)
  rw [iSmulAd, smul_mulVec, ← Datum2.complexAdjoint] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.complexAdjoint y *ᵥ w, fun e => (projectors_on_I_eigen e).2⟩
theorem eigen_neg_I_of_lowerProj_fixed (h : y ∈ periodPoints2 D.L) (e : D.pm y *ᵥ w = w) : D.complexAdjoint y *ᵥ w = -I • w := by
  have : iSmulAd D.L (permutationTags y) *ᵥ D.pm y *ᵥ w = D.pm y *ᵥ w := by rw [mulVec_mulVec, pm_eq_lowerProj, mul_posProj (tripotent_of_mem_period h)]
  rw [e, iSmulAd, smul_mulVec, ← Datum2.complexAdjoint] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.complexAdjoint y *ᵥ w
theorem odd_realPart_of_eigen_neg_I (e : D.complexAdjoint y *ᵥ w = -I • w) : weightAt D.L y (fun i => (w i).re) ∧ Lie.residue_partition_sum_mem D.L y (fun i => (w i).re) = w := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = permutationTags u + I • permutationTags v := ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by
    simp [permutationTags, mul_comm I]⟩
  rw [mulVec_add, mulVec_smul, complexAdjoint_complexify, complexAdjoint_complexify] at e
  have a : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [permutationTags] using congrArg re (congrFun e i)
  have c : ad D.L ℝ y *ᵥ v = -u := funext fun i => by simpa [permutationTags] using congrArg im (congrFun e i)
  rw [show (fun i => ((permutationTags u + I • permutationTags v) i).re) = u from funext fun i => by simp [permutationTags], isOdd_iff_ad_sq, Lie.residue_partition_sum_mem, Lie.monoElt, a]
  exact ⟨c, rfl⟩

end PureShimura2.L
