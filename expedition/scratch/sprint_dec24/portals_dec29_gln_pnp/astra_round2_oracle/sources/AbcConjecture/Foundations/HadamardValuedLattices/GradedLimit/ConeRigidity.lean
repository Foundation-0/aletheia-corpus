module

public import AbcConjecture.Foundations.HadamardValuedLattices.ConeOpposite

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations

namespace HCone
variable {X Y : Type*} [MetricSpace X] [HCone X] [Hadamard X] [MetricSpace Y] [HCone Y] [Hadamard Y]
open Hadamard

theorem product_mid_eq_half_coneSum (z x y : X) : ip z (mid x y) = ip z (x ⊞₂ y) / 2 := by
  rw [mid_eq_box, coneInner_smul_right]; push_cast; ring

theorem nrm_mid_sq (x y : X) : nrm (mid x y) ^ 2 = (nrm x ^ 2 + nrm y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [mid_eq_box, nrm_smul, mul_pow, nrm_box_sq, dist_sq_eq]; push_cast; ring

theorem dist_box_of_inner_add {z x y : X} (e : ip z (x ⊞₂ y) = ip z x + ip z y) : dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have half : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have cn : dist z (geo x y (1 / 2)) ^ 2 =
      (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2 - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    rw [← mid, dist_sq_eq z, product_mid_eq_half_coneSum, nrm_mid_sq, e, dist_sq_eq z x, dist_sq_eq z y]; ring
  have flat := flat_triangle (by norm_num) cn half half
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [box_comm x, box_comm y, box, box, dist_smul, mul_pow, mid, mid, flat]
  push_cast; ring

end HCone

end AbcFoundations
