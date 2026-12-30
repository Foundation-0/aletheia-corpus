module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
open HCone Hadamard
variable {L : Type*} [RkLat L] (hm : mass L = 1)
include hm

theorem mean_centered (x : Fil L) : x.ctr.mean = 0 := by rw [ctr, mean_addConst, hm]; ring

theorem centered_addConst (x : Fil L) (c : ℝ) : (x.addConst c).ctr = x.ctr := by
  rw [ctr, ctr, addConst_addConst, mean_addConst, hm]; congr 1; ring

theorem centered_centered (x : Fil L) : x.ctr.ctr = x.ctr := centered_addConst hm x _

theorem centered_const (c : ℝ) : (const c : Fil L).ctr = 0 := by
  rw [← zero_addConst, centered_addConst hm, ctr, mean_zero, neg_zero, addConst_zero]

theorem inner_centered_centered (x y : Fil L) : ip x.ctr y.ctr = ip x y - x.mean * y.mean := by
  rw [show y.ctr = y.addConst (-y.mean) from rfl, inner_addConst_right, mean_centered hm, ctr, inner_addConst_left]; ring

theorem norm_centered_sq (x : Fil L) : nrm x.ctr ^ 2 = nrm x ^ 2 - x.mean ^ 2 := by
  rw [← coneInner_self, ← coneInner_self, inner_centered_centered hm, sq]

theorem dist_sq_eq_dist_centered_sq_add (x y : Fil L) : dist x y ^ 2 = dist x.ctr y.ctr ^ 2 + (x.mean - y.mean) ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, norm_centered_sq hm, norm_centered_sq hm, inner_centered_centered hm]; ring

theorem dist_centered_le₂ (x y : Fil L) : dist x.ctr y.ctr ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_sq_eq_dist_centered_sq_add hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem norm_centered_le_dist_const (x : Fil L) (c : ℝ) : nrm x.ctr ≤ dist x (const c) := by
  have := dist_centered_le₂ hm x (const c)
  rwa [centered_const hm] at this

theorem norm_centered_le (x : Fil L) : nrm x.ctr ≤ nrm x := norm_centered_le_dist_const hm x 0

theorem dist_const_sq (x : Fil L) (c : ℝ) : dist x (const c) ^ 2 = nrm x.ctr ^ 2 + (x.mean - c) ^ 2 := by
  rw [dist_sq_eq_dist_centered_sq_add hm, centered_const hm, mean_const, hm, mul_one, nrm]

theorem norm_centered_midpoint_sq_le (x y : Fil L) :
    nrm (mid x y).ctr ^ 2 ≤ (nrm x.ctr ^ 2 + nrm y.ctr ^ 2) / 2 - dist x.ctr y.ctr ^ 2 / 4 := by
  have cn := dist_geodesic_sq_le x y (const ((x.mean + y.mean) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, dist_const_sq hm, dist_const_sq hm, dist_const_sq hm,
    dist_sq_eq_dist_centered_sq_add hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((geo x y (1 / 2)).mean - (x.mean + y.mean) / 2)]

end Fil
end AbcFoundations
