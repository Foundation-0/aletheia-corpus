import AbcConjecture.NumberFields.Effective.FreeScale.Statement

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.FreeScale.FreeScaleData.KappaBounds
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum

theorem kap_numeral {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have e3 : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem kapNum : KapNum := by
  intro A d n W
  have hB := W.hBig
  have t20 : (20 : ℝ) ≤ W.t := by
    have h := hB.t_ge.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < W.t := by linarith
  have b1 : 1 ≤ W.b := by have := hB.b_ge; omega
  have hη : eta W.t = (W.t ^ 2)⁻¹ := by
    show W.t⁻¹ ^ 2 = _
    rw [inv_pow]
  have ηpos : 0 < eta W.t := by rw [hη]; positivity
  have ηt : eta W.t * W.t ^ 2 = 1 := by rw [hη]; field_simp
  have hsqLowerBound : (400 : ℝ) ≤ W.t ^ 2 := by nlinarith
  have η400 : eta W.t ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left hsqLowerBound ηpos.le]
  have ηlt : eta W.t < 1 / 4 := by linarith
  have L20 : (20 : ℝ) ≤ W.t ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ W.t) b1
    rw [pow_one] at this
    linarith
  have Lpos : 0 < W.t ^ W.b := by linarith
  have hs := windows_sum_sq (θ := 1 / 2) (η := eta W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    ηpos ηlt Lpos
  have hmem := windows_mem (θ := 1 / 2) (η := eta W.t) (L := W.t ^ W.b) (by norm_num) (by norm_num)
    ηpos ηlt Lpos
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := WittJets.ExactSetup.windowFirstMoment_bounds ηpos ηlt hΛ
  have hk : kap W.t W.Λ = ∑ l ∈ windows (1 / 2) (eta W.t) (W.t ^ W.b),
      JetTheory.lo (eta W.t) l ^ 2 * JetTheory.wd (eta W.t) := rfl
  have hkX : WittJets.windowFirstMoment (eta W.t) W.Λ = WittJets.windowFirstMoment (eta W.t)
      (windows (1 / 2) (eta W.t) (W.t ^ W.b)) := rfl
  rw [← hk] at hs
  replace hX : kap W.t W.Λ ≤ WittJets.windowFirstMoment (eta W.t) W.Λ ∧
      WittJets.windowFirstMoment (eta W.t) W.Λ ≤ (1 + eta W.t) ^ 2 * kap W.t W.Λ := hX
  have hlam₁ : W.t ^ W.b ≤ ((lamOf W.b W.t : ℕ) : ℝ) := le_lamOf
  have hlam₂ : ((lamOf W.b W.t : ℕ) : ℝ) < W.t ^ W.b + 1 := Nat.ceil_lt_add_one Lpos.le
  set L := W.t ^ W.b with hL
  set K := kap W.t W.Λ with hK
  set X := WittJets.windowFirstMoment (eta W.t) W.Λ with hXdef
  set η := eta W.t with hηdef
  set lam := ((lamOf W.b W.t : ℕ) : ℝ) with hlam
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have ηL : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have Klow : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have Kup : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have lam0 : 0 ≤ lam := by positivity
  have lamsq : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have sq3 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / W.t ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right sq3 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left Kup (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (kap_numeral ηpos.le η400) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul hlam₁ hlam₁ Lpos.le lam0
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end AbcNumberFields.E.FreeScale.FreeScaleData.KappaBounds
