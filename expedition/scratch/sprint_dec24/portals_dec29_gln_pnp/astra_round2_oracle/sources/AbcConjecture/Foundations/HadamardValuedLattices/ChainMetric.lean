module

public import AbcConjecture.Foundations.HadamardValuedLattices.LatticeChains
import AbcConjecture.Foundations.HadamardValuedLattices.ChainDistance.JointLaw

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Chain
variable {L : Type*} [Lattice L] [ShiftLat L]
theorem cdist_self (F : Chain L) : cdist F F = 0 := le_antisymm (by
  simpa using le_of_ell_eq_zero le_rfl (ell_self_of_nonneg F le_rfl) (ell_self_of_nonneg F le_rfl))
  (chainDist_nonneg F F)
theorem cdist_comm (F G : Chain L) : cdist F G = cdist G F := by simp only [cdist, add_comm]
private theorem eq_of_cdist_le {F G : Chain L} (h : cdist F G ≤ 0) : F = G :=
  Chain.ext (ValLat.eq_of_d1 (le_antisymm
    ((d1_le_chainDist F G).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h)) (ValLat.d1_nonneg _ _)))
theorem cdist_triangle (F G H : Chain L) : cdist F H ≤ cdist F G + cdist G H := by
  rcases le_or_gt (cdist F G) 0 with h₁ | h₁
  · rw [eq_of_cdist_le h₁, cdist_self, zero_add]
  rcases le_or_gt (cdist G H) 0 with h₂ | h₂
  · rw [eq_of_cdist_le h₂, cdist_self, add_zero]
  exact le_add_of_pos F G H h₁ h₂
theorem eq_of_cdist {F G : Chain L} (h : cdist F G = 0) : F = G := eq_of_cdist_le h.le
instance instMetricSpace : MetricSpace (Chain L) where
  dist := cdist
  dist_self := cdist_self
  dist_comm := cdist_comm
  dist_triangle := cdist_triangle
  eq_of_dist_eq_zero := eq_of_cdist
theorem dist_def (F G : Chain L) : dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (ell F G r + ell G F r)) := rfl
theorem exists_law (F G : Chain L) : ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ShiftLat.rank L) ∧
    (∀ r, ell F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, ell G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ :=
  (exists_isLaw F G).imp fun _ h => ⟨h.mass, h.ell_eq, h.ell_eq', h.chainDist_sq⟩
theorem integrableOn_ell (F G : Chain L) : IntegrableOn (ell F G) (Set.Ioi 0) := integrableOn_ell_Ioi F G
theorem d1_le (F G : Chain L) : ValLat.d1 F.pt G.pt ≤ √(ShiftLat.rank L) * dist F G := d1_le_chainDist F G
theorem continuous_vol : Continuous (vol : Chain L → ℝ) :=
  (LipschitzWith.of_dist_le' (K := √(ShiftLat.rank L)) fun F G =>
    (ValLat.abs_val_sub_le F.pt G.pt).trans (d1_le F G)).continuous
theorem dist_shift_shift (s : ℝ) (F G : Chain L) : dist (F.shift s) (G.shift s) = dist F G := by
  simp only [dist_def, ell, shift_pt, ShiftLat.shift_comm _ s, ShiftLat.rel_shift]
theorem dist_shift_sq (s : ℝ) (F G : Chain L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.vol - G.vol) + s ^ 2 * ShiftLat.rank L :=
  shift_sq s F G
theorem half_dist_sq (F H : Chain L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ShiftLat.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftLat.shift β F.pt) - val (H.pt ⊓ ShiftLat.shift β F.pt)) := by
  have low : ∀ β, val (ShiftLat.shift β F.pt) - val (H.pt ⊓ ShiftLat.shift β F.pt) = ell F H (-β) := fun β => by
    rw [ell, ← ShiftLat.rel_shift β, ← ShiftLat.shift_add, add_neg_cancel, ShiftLat.shift_zero, ValLat.rel, inf_comm]
  simp only [low]
  rw [integral_comp_neg_Iic 0 (ell F H), neg_zero, show dist F H ^ 2 = _ from chainDist_sq F H,
    integral_add (integrableOn_ell F H) (integrableOn_ell H F), mul_div_cancel_left₀ _ two_ne_zero, add_comm]
  rfl
theorem dist_le_of_shift {F G : Chain L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ShiftLat.shift δ G.pt)
    (h₂ : G.pt ≤ ShiftLat.shift δ F.pt) : dist F G ≤ δ * √(ShiftLat.rank L) :=
  le_of_ell_eq_zero hδ (ValLat.rel_of_le h₁) (ValLat.rel_of_le h₂)
variable {L' : Type*} [Lattice L'] [ShiftLat L']
theorem isometry_mapFun (f : L → L') (hi hv hs hb) : Isometry (mapFun f hi hv hs hb) :=
  Isometry.of_dist_eq fun F G => by simp only [dist_def, ell, mapFun, ← hs, ValLat.rel, ← hi, hv]
end Chain

end AbcFoundations
