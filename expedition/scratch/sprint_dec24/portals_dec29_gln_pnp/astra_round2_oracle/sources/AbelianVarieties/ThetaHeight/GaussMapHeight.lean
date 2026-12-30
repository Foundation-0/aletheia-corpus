import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.ProductFormula.GaussMap
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.ProductFormula.NormalisedBound
import AbcConjecture.NumberFields.HeightInequalities.Effective.VojtaInequality.Homogenisation
import AbcConjecture.NumberFields.HeightInequalities.Effective.VojtaInequality.PlacesBound
import AbcConjecture.NumberFields.AlgebraicPoints.Main
import AbcConjecture.NumberFields.Vojta.GaussMap.BlockEulerRelation

set_option autoImplicit false

namespace ThetaHeightTheory
open NumberField Module AbcNumberFields AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcVojtaHyperbolicity (tower)

theorem le_iter {G : ℕ → ℕ} (h : Good G) (b : ℕ) : G b ≤ G^[99] b :=
  (Function.id_le_iterate_of_id_le (f := G) (fun a => ((Nat.le_add_right a 2).trans
    (Nat.le_self_pow (by omega) _)).trans (h.2 a)) 98 (G b)).trans_eq (Function.iterate_succ_apply G 98 b).symm

theorem good_iter {G : ℕ → ℕ} (h : Good G) : Good G^[99] := ⟨h.1.iterate 99, fun b => (h.2 b).trans (le_iter h b)⟩

theorem quot_mono {E G : ℕ → ℕ} (h : Points.QuotFrames E) (le : ∀ g, E g ≤ G g) : VojtaExplicitBounds.QuotFramesWith G :=
  fun g σ ν κ _ _ _ _ _ ρ p q h1 h2 h3 F _ _ x v u v' h4 h5 h6 =>
    have k : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
    (h g σ ν κ ρ p q h1 (fun i => ⟨(h2 i).1.trans k, (h2 i).2.trans (Nat.pow_le_pow_right two_pos k)⟩) h3 F x v u v'
      h4 h5 h6).imp
      (fun ⟨H, a, b, c⟩ => ⟨H, a, ⟨b.1.trans (le g), b.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, c⟩)
      fun e a b ha hb => (e a b ha hb).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((thresholdLaws F).2.1 _ _ (le g)) (Nat.cast_nonneg _)))

theorem gauss_of {E G : ℕ → ℕ} (h : Points.QuotFrames E) (hG : Good G) (le : ∀ g, E g ≤ G g) :
    VojtaExplicitBounds.GaussWith ((G^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99] :=
  VojtaExplicitBounds.gaussWithOf thresholdLaws _ _ ⟨good_iter (good_iter hG), fun _ => le_rfl⟩
    (VojtaExplicitBounds.normalBoundWithOf thresholdLaws Gauss.blocksWithoutFree _ _ ⟨good_iter hG, fun _ => le_rfl⟩
      (quot_mono h fun g => (le g).trans (le_iter hG g)) (FrameVojtaInequalities.placesBoundWithOf _ _ ⟨hG, fun _ => le_rfl⟩)
      (FrameVojtaInequalities.homogeniseOf _ _ ⟨hG, fun _ => le_rfl⟩))

def base (g : ℕ) : ℕ := tower 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 + (g + 2) ^ (g + 2)

def size : ℕ → ℕ := ((base^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99]

theorem tower_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : tower k a ≤ tower k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih

theorem good_base : Good base :=
  ⟨fun a b h => Nat.add_le_add (Nat.add_le_add_right (tower_mono 3 (by gcongr)) 1)
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun _ => Nat.le_add_left _ _⟩

theorem gaussAll : VojtaExplicitBounds.GaussWith size :=
  gauss_of (Points.quotFramesOf scaleLossLaws _ Points.framesTower) good_base fun _ => Nat.le_add_right _ _

theorem threshold_le (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * threshold B F ≤
    ((B * finrank ℚ F ^ (B + 1) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (one_le_pow₀ (n := B + 1) d1)
  have h3 : finrank ℚ F * logRootDisc F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [threshold, mul_left_comm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith

theorem poly_of {G : ℕ → ℕ} (h : VojtaExplicitBounds.GaussWith G) : GaussHyp.GaussWith G fun n d => G n * d ^ (G n + 1) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v k1 k2 k3 k4 => (h n σ ν B β ρ h1 h2 F x v ⟨k1, k2, k3, k4⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (threshold_le _ F))

theorem gaussPoly : GaussHyp.GaussWith size fun n d => size n * d ^ (size n + 1) := poly_of gaussAll

end ThetaHeightTheory
