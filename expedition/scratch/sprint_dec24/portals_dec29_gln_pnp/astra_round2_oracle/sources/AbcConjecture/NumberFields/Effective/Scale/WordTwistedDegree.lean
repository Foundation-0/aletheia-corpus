import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

private theorem norm_center_indicator_fil_le_one (A : Arith) (q : Nat.Primes) (T : A.M.Sub Unit) :
    nrm (Fil.ind T).ctr ≤ 1 := by
  have hm := (A.pl q).mass_one
  have h₁ := Fil.norm_centered_le hm (Fil.ind T)
  have h₂ : nrm (Fil.ind T) ^ 2 ≤ 1 := (Fil.nrm_ind_sq T).trans_le ((Fil.val_le_mass T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (nrm_nonneg _)).1 h₂)

theorem wordTopOf : WordTopOf := by
  intro kits mildClosure shapedMove wordShaped
  intro A d n ι _ _ K dep τ a hK hS V z x hz hx hsz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, shapedMono, -⟩ := kits.spread
  have laws := mildClosure K hK
  obtain ⟨hword, hdeg, hshaped⟩ := wordShaped a hK hS V x hx hsz
  have hmid₀ : K.Mid (((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val)) :=
    (laws.ind 1 _ 0 hword hdeg hK.one_le_rho (laws.mono 0 1 0 laws.zero zero_le_one)).1
  have hmv := laws.mv (a.mv z)⁻¹ _ hmid₀.1
  have hmid := hmv.2.2.2.2 hmid₀
  have hsh₁ : Spread.Shaped K.S a.F (((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    shapedMono K.S a.F _ _ _ _ _ _ _ (hshaped 1) le_rfl (by linarith [hK.prob.1])
      (mul_le_mul_of_nonneg_right (hK.pow_le_pow (by norm_num)) hK.mu_nonneg)
  have hsh := shapedMove K.S a.F z (a.mv z) _ _ _ _ _ a.conf.1 (a.mv_off z hz) hsh₁
  have htop := a.top _ _ hmid (by positivity) hsh
  have hvol : (A.pl a.q).vol (a.mv z • a.Λ) = 0 := (A.vol_smul a.q (a.mv z) a.Λ).1.trans a.vol
  have h₃ := (kits.exact.t3 A d a.q (a.mv z • a.Λ) hvol).1 (x.eval V.val) ((1 : ℕ) : ℝ≥0)
  have h₁ := (kits.exact.t1 A d a.q (a.mv z) a.Λ).2.2.1 _ hmid.1
  have hgy : A.toLeveledPartitionPartyModel.mv (a.mv z) ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val)) =
      ((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val) := smul_inv_smul (a.mv z) _
  rw [hgy, h₃] at h₁
  have hΨ : a.Ψ z (x.eval V.val) =
      -TwistedHeight₂ d a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val)) := by
    rw [← h₁]
    simp [Anchor.Ψ]
  have hn : nrm ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val)).ctr ≤ 1 := by
    rw [hmv.2.1, Fil.centering_smul, nrm_smul]
    simpa using norm_center_indicator_fil_le_one A a.q (x.eval V.val)
  have hJ := hK.J_pos
  have e₁ : K.er 10 * K.J * nrm ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Fil.ind (x.eval V.val)).ctr ≤
      K.er 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.errorUnit_pos₂ 10).le hJ.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.er 4 * K.J := by
    have := hK.pow_pos' 15
    have := hK.pow_pos' 4
    simp only [Ctx.er, Ctx.lam, Nat.cast_one]
    field_simp
  have e₃ : K.er 10 + K.er 4 + K.er 40 ≤ K.er 2 := by
    linarith [hK.er_anti_of_le (i := 3) (j := 10) (by norm_num), hK.er_anti_of_le (i := 3) (j := 4) (by norm_num),
      hK.er_anti_of_le (i := 3) (j := 40) (by norm_num), hK.hundred_mul_er_le_of_lt (i := 2) (j := 3) (by norm_num), hK.errorUnit_pos₂ 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJ.le
  rw [hΨ]
  linarith
end AbcNumberFields.E.Scale
