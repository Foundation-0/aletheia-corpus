import PCurvature.Hull.Unit.Defs
import PCurvature.Hull.Unit.Line.Divided
import PCurvature.Hull.Unit.Line.Copy.Line.Main
import PCurvature.Hull.Unit.Line.Copy.Bubble.Main
import GaussianModel.Foundations.Sheaves.Reduction.Main

noncomputable section
namespace PCurvatureTheory.Hull.AnyWorld
open GaussianFoundations Maass Finset
variable {U : AnyUnit} {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓦 : Wide U.scale K L) (one : 𝓦.unit = 1) (s : Site)

def square (m : ℕ) : ℕ+ := (m ^ 2).toPNat'

theorem square_eq {m : ℕ} (h : m ≠ 0) : (square m : ℝ) = m ^ 2 := by rw [square, PNat.toPNat'_coe (by positivity), Nat.cast_pow]

def thin (m : ℕ) := dividedMatrices (d := square m) (𝓦.rescaleDegree (square m)) (by simp [one]) s

def responses : Thin.Responses K L :=
  let sections (pts : Finset K) (mark : K → L.Sub Unit) (m D : ℕ) := letI := divided (square m)
    pts.inf fun b => Theta.preimage (thin 𝓦 one s m) (Theta.taylor b m D) ((DegreeRescaled.of (square m) (mark b)).pow (Fin m))
  { __ := 𝓦
    divisorDegree_div v := (𝓦.divisorDegree_div v).trans one
    site := s
    sections pts mark m D := DegreeRescaled.val (sections pts mark m D)
    step pts mark m a D := letI := divided (square m)
      DegreeRescaled.val ((Theta.image (thin 𝓦 one s m) (Theta.taylor a 1 (D + 1)) (sections pts mark m (D + 1))).map (.pull fun _ => 0)) }

variable {𝓦 one s} in
def lift (X : Thin.Line (responses 𝓦 one s)) (m : ℕ) : letI := divided (square m); Theta.Line (thin 𝓦 one s m) :=
  letI := divided (square m)
  ⟨X.pts, X.mark, X.off, fun b => (DegreeRescaled.neutral_iff _).2 (X.neutral b), X.mark_eq_top⟩

theorem lines : Thin.Lines (responses 𝓦 one s) where
  step_mono X m := letI := divided (square m); Theta.Lines.step_mono (lift X m) m
  step_le_mark X m := letI := divided (square m); Theta.Lines.step_le_mark (lift X m)
  step_eq_top X m := letI := divided (square m); Theta.Lines.step_eq_top (lift X m)
  rk_sections X m := letI := divided (square m); Theta.Lines.rk_sections (lift X m)
  sum_rk_step X _ m := letI := divided (square m); Theta.Lines.sum_rk_step (lift X m) m
  sum_dist_step X X' _ m := letI := divided (square m); Theta.Lines.sum_dist_step (lift X m) (lift X' m) m
  sum_exc_step X _ _ m := letI := divided (square m); Theta.Lines.sum_exc_step (lift X m) m
  step_translate X X' _ m := letI := divided (square m); Theta.Lines.step_translate (lift X m) (lift X' m) m
  step_dilate X X' _ m := letI := divided (square m); Theta.Lines.step_dilate (lift X m) (lift X' m) m
  rk_sections_affine X X' _ _ m := letI := divided (square m); Theta.Lines.rk_sections_affine (lift X m) (lift X' m) m

theorem bubbles : Thin.Bubbles (responses 𝓦 one s) (2 * Module.finrank ℚ K + 10) := by
  have B m := letI := divided (square m); Theta.bubbles (thin 𝓦 one s m)
  refine ⟨by linarith, fun X ρ r m R p => ?_, fun X _ _ _ _ _ _ m _ R H => ?_, fun X _ _ _ _ _ _ g k R H => ?_, fun X _ _ _ _ _ g k S R r H => ?_,
    fun X _ _ p _ t _ h g k R H l near => ?_⟩
  · let _ := divided (square m)
    obtain ⟨Y, b, d, h⟩ := (B m).exists_low (lift X m) m R p
    refine ⟨fun a i => DegreeRescaled.val (Y a i), b, d, ?_⟩
    obtain rfl | n := eq_or_ne m 0
    · simp only [range_zero, sum_empty, sum_const_zero]; positivity
    simp only [DegreeRescaled.ht_eq, ← mul_sum, square_eq n] at h
    exact le_of_mul_le_mul_left (h.trans_eq (by simp only [lift]; ring)) (by positivity)
  · let _ := divided (square m)
    exact (B m).rk_le (lift X m) R ⟨H.1, H.2, H.3, H.4, H.5, H.6⟩
  · let _ := divided (square (g * k))
    exact (B (g * k)).drop_nonneg (lift X (g * k)) g k R ⟨H.1, H.2, H.3, H.4, H.5, H.6⟩
  · let _ := divided (square (g * k))
    exact (B (g * k)).sum_drop (lift X (g * k)) g k S R r fun p m => have H := H p m; ⟨H.1, H.2, H.3, H.4, H.5, H.6⟩
  · let _ := divided (square (g * k))
    refine le_of_eq_of_le ?_ ((B (g * k)).congruent (lift X (g * k)) R ⟨H.1, H.2, H.3, H.4, H.5, H.6⟩ l near)
    have n : g * k ≠ 0 := fun e => absurd H.one_le (by simp [e])
    have e : h / (g * k) * t * Real.log (Ideles.pnorm p) = h * (g * k) * t * Real.log (Ideles.pnorm p) * (square (g * k) : ℝ)⁻¹ := by
      rw [square_eq n, ← Nat.cast_mul]; field_simp
    rw [e, mul_smul]; simp only [DegreeRescaled.distAt_eq]; rfl

end PCurvatureTheory.Hull.AnyWorld
