import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Field.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (kH scH gam')

namespace PlaceLogNormBounds

variable {F : Type} [Field F] [NumberField F]

theorem logNorm_zero (hH : HouseLaws) : logNorm (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : lh (0 : 𝓞 F) = 0 := by simp [AbcNumberFields.UniformInequality.lh, NumberField.house]
  linarith

theorem logNorm_mul_prod_le (hH : HouseLaws) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    logNorm (M * ∏ i ∈ Finset.range t, f i) ≤ logNorm M + ∑ i ∈ Finset.range t, logNorm (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end PlaceLogNormBounds

open PlaceLogNormBounds in
theorem prePlaces : PrePlaces := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M hJ hz hg hM hMJ
  have hk0 : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkpos : (0 : ℝ) < k := by linarith
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr hkpos
  have hL : ∀ j, 0 ≤ logNorm (z (u j)) ∧ logNorm (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have hne : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, logNorm_zero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : mulProdPlaceValues s z u M ≠ 0 := by
    unfold mulProdPlaceValues
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hne j j.isLt
  have hsc : ((scH k : ℕ) : ℝ) = 4 * k := by simp [scH]
  have hkH : ((kH k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [kH]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨hgj, hγ0, hγ'⟩ := hg j hj
    have h4k : (0 : ℝ) < 4 * k := by linarith
    have e1 : gam' k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [gam', hsc]
    refine ⟨?_, hne j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans hgj (le_trans (Nat.le_self_pow (by norm_num) k) (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold mulProdPlaceValues
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i)) (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [hsc]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) h4k.le
    · have e2 : (g j : ℝ) * (logNorm (z (u j)) / ((scH k : ℕ) * J)) = (g j * (logNorm (z (u j)) / J)) / (4 * k) := by
        rw [hsc]; field_simp
      rw [e1, e2, hkH]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) = (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have hsmall : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hdiv : (γ j + 1 / k) / (4 * k) ≤ (g j * (logNorm (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have hLJ : logNorm (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ hJ]; linarith [(hL j).2]
      have hLJ0 : 0 ≤ logNorm (z (u j)) / J := div_nonneg (hL j).1 hJ.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast hgj
      have := mul_le_mul hgk hLJ hLJ0 (by linarith)
      nlinarith
  · have hBL : logNorm (mulProdPlaceValues s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold mulProdPlaceValues
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (logNorm_mul_prod_le hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, logNorm (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [hkH, hsc]
    have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right hk8 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end AbcNumberFields.DegreeFree.Homog
