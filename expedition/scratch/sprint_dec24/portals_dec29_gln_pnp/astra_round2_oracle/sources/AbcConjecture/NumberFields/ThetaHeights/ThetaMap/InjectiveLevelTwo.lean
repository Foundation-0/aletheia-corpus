import AbcConjecture.NumberFields.ThetaHeights.ThetaMap.EvenLevels
import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.InjectiveEven

namespace AbcNumberFields.ThetaHeights.TorusJoin

open Complex Matrix AnalyticThetaSeries.K ThetaBound

variable {g : ℕ}

theorem per_add_two_smul_lat (τ : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    per τ (a + (2 : ℝ) • lat l) = per τ a + (2 : ℂ) • AbcNumberFields.ThetaHeights.latticePoint τ l.1 l.2 := by
  funext i
  simp only [per, cx, lat, AbcNumberFields.ThetaHeights.latticePoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

theorem thetaMapInjectiveTwo : ThetaMapInjectiveTwo := by
  intro g τ z z' hτ hprop
  have h : InSiegelHalfSpace₂ τ := hτ
  obtain ⟨a, rfl⟩ := exists_per_eq h z
  obtain ⟨a', rfl⟩ := exists_per_eq h z'
  obtain ⟨κ, hκ, e⟩ := hprop
  have half (b : V (Fin g)) : vec 2 τ ((2 : ℝ)⁻¹ • b) = point 2 τ b := funext fun t => by
    rw [point_eq_tr h, AnalyticThetaSeries.K.vec, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have key : vec 2 τ ((2 : ℝ)⁻¹ • a') = (ex (cx a'.1 ⬝ᵥ per τ a') * κ *
      (ex (cx a.1 ⬝ᵥ per τ a))⁻¹) • vec 2 τ ((2 : ℝ)⁻¹ • a) := by
    rw [half, half]
    funext c
    have e' := congrFun e c
    simp only [AbcNumberFields.ThetaHeights.thetaFunctionVector, Pi.smul_apply, smul_eq_mul] at e' ⊢
    rw [point_eq h, point_eq h, e', sub_eq_add_neg, sub_eq_add_neg, ex_add₂, ex_add₂]
    field_simp [ex_ne_zero₂]
  obtain ⟨l, hl⟩ := h.vec_inj key
  refine ⟨l.1, l.2, ?_⟩
  have ha' : a' = a + (2 : ℝ) • lat l := by
    have := congrArg (fun v : V (Fin g) => (2 : ℝ) • v) hl
    simpa only [smul_add, smul_inv_smul₀ (two_ne_zero' ℝ)] using this
  rw [ha', per_add_two_smul_lat]

end AbcNumberFields.ThetaHeights.TorusJoin
