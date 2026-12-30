import AbcConjecture.NumberFields.CurveHeightBound.FieldStatements

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial

def integralModelConst (cm cq : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cm a N d + cq a N d * (cm a N d + 1)

section
variable {F : Type} [Field F] [NumberField F]

private theorem absHeight_nonneg (x : F) : 0 ≤ AbcVojtaHyperbolicity.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem polyHeight_nonneg {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP P :=
  Finset.sum_nonneg fun _ _ => absHeight_nonneg _

private theorem curveHeight_nonneg (G : (BinaryFormRing F)[X]) : 0 ≤ hG G :=
  Finset.sum_nonneg fun _ _ => polyHeight_nonneg _

private theorem logAbsDiscr_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private theorem one_add_log_discr_le_dataHt (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F) :
    1 + Real.log |(discr F : ℝ)| ≤ dataHt G α β lam := by
  unfold dataHt
  linarith [curveHeight_nonneg G, absHeight_nonneg α, absHeight_nonneg β, polyHeight_nonneg lam]

end

theorem integralModel_of {cm cq : ℕ → ℕ → ℕ → ℕ} (hm : ModelStage cm) (hq : PointStage cq) :
    IntegralModel (integralModelConst cm cq) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hX0 := one_add_log_discr_le_dataHt G α β lam
  have hL := logAbsDiscr_nonneg F
  have hd1 : 1 ≤ d := by
    rw [← hd]
    exact Module.finrank_pos
  refine ⟨hd1, by linarith, hX0, ?_⟩
  have hcm : (0 : ℝ) ≤ cm a N d := Nat.cast_nonneg _
  have hcq : (0 : ℝ) ≤ cq a N d := Nat.cast_nonneg _
  have hc1 : ((integralModelConst cm cq a N d : ℕ) : ℝ) = cm a N d + cq a N d * (cm a N d + 1) := by
    unfold integralModelConst
    push_cast
    ring
  rcases hm a N d F hd G α β lam hD s t hst with hsmall |
    ⟨Gi, α₁, β₁, lam₁, s', t', hFR, hDat, hcG, hcα, hcβ, hcl, h01, h1t, hroot, hlo, hup, hw⟩
  · left
    rw [hc1]
    nlinarith [mul_nonneg (mul_nonneg hcq (by linarith : (0 : ℝ) ≤ cm a N d + 1)) (by linarith : (0 : ℝ) ≤ dataHt G α β lam)]
  right
  generalize dataHt G α β lam = Xh at *
  have hXpos : 0 ≤ Xh := by linarith
  have hΛ : 0 ≤ (cm a N d : ℝ) * Xh := mul_nonneg hcm hXpos
  obtain ⟨m0, z, hrho, hm0, hz, hlo', hup', hm00, hz0, hxz⟩ :=
    hq a N d F hd Gi s' t' _ hΛ hD.a1 hD.N2 hFR hcG h01 h1t hroot hw
  have hK : ((integralModelConst cm cq a N d : ℕ) : ℝ) * Xh = cm a N d * Xh + cq a N d * (cm a N d + 1) * Xh := by
    rw [hc1]
    ring
  have hQ : (cq a N d : ℝ) * (1 + cm a N d * Xh + Real.log |(discr F : ℝ)|) ≤ cq a N d * (cm a N d + 1) * Xh := by
    have h : 1 + cm a N d * Xh + Real.log |(discr F : ℝ)| ≤ (cm a N d + 1) * Xh := by linarith
    calc (cq a N d : ℝ) * (1 + cm a N d * Xh + Real.log |(discr F : ℝ)|) ≤ cq a N d * ((cm a N d + 1) * Xh) :=
          mul_le_mul_of_nonneg_left h hcq
      _ = cq a N d * (cm a N d + 1) * Xh := by ring
  have hQ0 : 0 ≤ (cq a N d : ℝ) * (cm a N d + 1) * Xh := mul_nonneg (mul_nonneg hcq (by linarith)) hXpos
  have hcmK : (cm a N d : ℝ) * Xh ≤ ((integralModelConst cm cq a N d : ℕ) : ℝ) * Xh := by linarith
  have hQK : (cq a N d : ℝ) * (1 + cm a N d * Xh + Real.log |(discr F : ℝ)|) ≤
      ((integralModelConst cm cq a N d : ℕ) : ℝ) * Xh := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨Gi, α₁, β₁, lam₁, m0, z, hFR, hDat, fun i m => (hcG i m).trans hcmK, hcα.trans hcmK, hcβ.trans hcmK,
    fun m => (hcl m).trans hcmK, hm0.trans hQK, fun i => ⟨(hrho i).1, fun m => ((hrho i).2.1 m).trans hQK, (hrho i).2.2⟩,
    fun l => ?_, ?_, ?_, hm00, hz0, h01, hxz⟩
  · have hwt : 0 ≤ wt a l := by fin_cases l <;> simp [wt]
    refine (hz l).trans (mul_le_mul_of_nonneg_left ?_ hwt)
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hd0) hlo'
    linarith
  · refine hup'.trans (mul_le_mul_of_nonneg_left ?_ hd0)
    linarith

end AbcNumberFields.D
