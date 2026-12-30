import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone

namespace WordTop

theorem norm_center_indicator_sub_le_one (A : Host) (T : A.M.Sub Unit) : nrm (Fil.ind T).ctr ≤ 1 := by
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have h₁ := Fil.norm_centered_le hm (Fil.ind T)
  have h₂ : nrm (Fil.ind T) ^ 2 ≤ 1 := (Fil.nrm_ind_sq T).trans_le ((Fil.val_le_mass T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (nrm_nonneg _)).1 h₂)

theorem isAdmissibleNumerator_two_of_admissible {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : Anchor K dep τ) {z : ι → K.C → ℤ} (hz : a.Adm z) :
    IsAdmissibleNumerator K a.q a.Mx 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end WordTop

open WordTop

theorem wordTopOf : WordTopOf := by
  intro shapedFiltrationLawsOf mildClosure rowFacts wordShaped A n ι _ _ K dep τ a hK hS V z x hz hx hsz
  have laws := mildClosure K hK
  have shp := shapedFiltrationLawsOf K.S a.F
  obtain ⟨hword, hdeg, hshaped⟩ := wordShaped a hK hS V x hx hsz
  have hmid₀ : K.Mid (((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val)) :=
    (laws.ind 1 _ 0 hword hdeg hK.one_le_rho (laws.mono 0 1 0 laws.zero zero_le_one)).1
  have hmv := laws.mv (a.mv z)⁻¹ _ hmid₀.1
  have hmid := hmv.2.2.2.2 hmid₀
  have hinv := ((rowFacts K).2 dep z 0).2.2.1
  have honto := ((rowFacts K).2 dep (-z) 0).2.2.2.1.1
  have hsh₁ : K.S.Shaped a.F (((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    shp.mono _ _ _ _ _ _ _ (hshaped 1) le_rfl (by linarith [hK.prob.1])
      (mul_le_mul_of_nonneg_right (hK.pow_le_pow (by norm_num)) hK.mu_nonneg)
  have hsh := shp.move (frV K dep z) (frV K dep (-z)) (a.mv z) _ _ _ _ _ a.conf.1
    (a.mv_off z (isAdmissibleNumerator_two_of_admissible a hz)) honto hinv hsh₁
  have htop := a.top _ _ hmid (by positivity) hsh
  have hvol : (A.pl a.q).vol (a.mv z • a.Λ) = 0 := (A.vol_smul a.q (a.mv z) a.Λ).1.trans a.vol
  have h₃ := K.S.laws.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.laws.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.Ψ z (x.eval V.val) =
      -A.TwistedHeight a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val)) := by
    rw [← h₁]
    simp [Anchor.Ψ]
  have hn : nrm ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val)).ctr ≤ 1 := by
    rw [hmv.2.1, Fil.centering_smul, nrm_smul]
    simpa using norm_center_indicator_sub_le_one A (x.eval V.val)
  have hJ := hK.J_pos
  have e₁ : K.er 10 * K.J * nrm ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val)).ctr ≤
      K.er 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.geomScale_pos 10).le hJ.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.er 4 * K.J := by
    have := hK.pow_pos' 15
    have := hK.pow_pos' 4
    simp only [Ctx.er, Ctx.lam, Nat.cast_one]
    field_simp
  have e₃ : K.er 10 + K.er 4 + K.er 40 ≤ K.er 2 := by
    linarith [hK.geomScale_antitone (i := 3) (j := 10) (by norm_num), hK.geomScale_antitone (i := 3) (j := 4) (by norm_num),
      hK.geomScale_antitone (i := 3) (j := 40) (by norm_num), hK.hundred_mul_geomScale_le (i := 2) (j := 3) (by norm_num),
      hK.geomScale_pos 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJ.le
  rw [hΨ]
  linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
