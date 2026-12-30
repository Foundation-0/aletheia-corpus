import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.ScaleData
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum

theorem one_add_sq_mul_le_two_fifths {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have e3 : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith

theorem kapNum : KapNum := by
  intro A d n W
  have hB := W.hBig
  have t20 : (20 : ℝ) ≤ Real.log W.J := by
    have h := hB.t_ge.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < Real.log W.J := by linarith
  have b1 : 1 ≤ W.b := by have := hB.b_ge; omega
  have hη : eta W.J = (Real.log W.J ^ 2)⁻¹ := by
    show (Real.log W.J)⁻¹ ^ 2 = _
    rw [inv_pow]
  have ηpos : 0 < eta W.J := by rw [hη]; positivity
  have ηt : eta W.J * Real.log W.J ^ 2 = 1 := by rw [hη]; field_simp
  have hsqLowerBound : (400 : ℝ) ≤ Real.log W.J ^ 2 := by nlinarith
  have η400 : eta W.J ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left hsqLowerBound ηpos.le]
  have ηlt : eta W.J < 1 / 4 := by linarith
  have L20 : (20 : ℝ) ≤ Real.log W.J ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log W.J) b1
    rw [pow_one] at this
    linarith
  have Lpos : 0 < Real.log W.J ^ W.b := by linarith
  have hs := windows_sum_sq (θ := 1 / 2) (η := eta W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    ηpos ηlt Lpos
  have hmem := windows_mem (θ := 1 / 2) (η := eta W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    ηpos ηlt Lpos
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := WittJets.ExactSetup.windowFirstMoment_bounds ηpos ηlt hΛ
  have hk : kap W.J W.Λ = ∑ l ∈ windows (1 / 2) (eta W.J) (Real.log W.J ^ W.b),
      JetTheory.lo (eta W.J) l ^ 2 * JetTheory.wd (eta W.J) := rfl
  rw [← hk] at hs
  replace hX : kap W.J W.Λ ≤ WittJets.windowFirstMoment (eta W.J) W.Λ ∧
      WittJets.windowFirstMoment (eta W.J) W.Λ ≤ (1 + eta W.J) ^ 2 * kap W.J W.Λ := hX
  have hlam₁ : Real.log W.J ^ W.b ≤ ((lamOf W.b W.J : ℕ) : ℝ) := le_lamOf
  have hlam₂ : ((lamOf W.b W.J : ℕ) : ℝ) < Real.log W.J ^ W.b + 1 := Nat.ceil_lt_add_one Lpos.le
  set L := Real.log W.J ^ W.b with hL
  set K := kap W.J W.Λ with hK
  set X := WittJets.windowFirstMoment (eta W.J) W.Λ with hXdef
  set η := eta W.J with hηdef
  set lam := ((lamOf W.b W.J : ℕ) : ℝ) with hlam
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
      show 3 / Real.log W.J ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right sq3 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left Kup (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (one_add_sq_mul_le_two_fifths ηpos.le η400) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul hlam₁ hlam₁ Lpos.le lam0
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩

end AbcNumberFields.E.ScaleData
