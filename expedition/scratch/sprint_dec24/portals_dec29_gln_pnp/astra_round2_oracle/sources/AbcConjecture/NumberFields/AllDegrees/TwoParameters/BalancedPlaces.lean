import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.Main
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Two
open AbcFoundations MvPolynomial NumberField UniformInequality Module Homog.Balance

private theorem map_balancedLetterPoint {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (balancedLetterPoint z U V l)) = balancedLetterPoint (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem map_balancedRelation {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (balancedRelation ρ u m i)) = balancedRelation (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [balancedRelation, map_rename]
  · simp [balancedRelation]

private theorem isUnit_of_isUnit_prod {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open Homog.Balance.Threshold in
theorem levelNumbers :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    level e₀ (balanceBound B k) F ≤ J →
    2 ≤ placeRadius F ∧ 0 < J ∧ level e₀ (B (balancedDegreeBound k)) F ≤ 2 * J ∧
    (B (balancedDegreeBound k) : ℝ) * Real.log (9 * placeRadius F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * placeRadius F ^ 2) ≤ J ∧ Real.log (9 * placeRadius F) ≤ J / 4 := by
  intro F _ _ B k J hk hJ
  obtain ⟨hb, hmono, -, hlow, -⟩ := levelLaws e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (balancedDegreeBound k) := Nat.cast_nonneg _
  have hq : (balanceBound B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (balancedDegreeBound k) + 1) := by
    simp only [balanceBound, balancedDegreeBound]
    push_cast
    ring
  have hq1 : 100 * ((B (balancedDegreeBound k) : ℝ) + 1) ≤ balanceBound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (balancedDegreeBound k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have hq2 : 100 * (k : ℝ) ≤ balanceBound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have hlowQ := hlow (balanceBound B k) 1 he
  rw [pow_one] at hlowQ
  have hab : 0 ≤ Real.log (finrank ℚ F) * logRootDisc F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + logRootDisc F ≤ (1 + Real.log (finrank ℚ F) + logRootDisc F) := by
    nlinarith
  have hqP : (balanceBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) ≤ J := by
    linarith
  have hPq : 100 * (1 + Real.log (finrank ℚ F) + logRootDisc F) ≤
      (balanceBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ0 : 0 < J := by linarith
  have hμ := placeRadius_pos F
  have hlogμ := log_placeRadius F
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog9 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * placeRadius F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + logRootDisc F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hL1 : Real.log (9 * placeRadius F) ≤ 9 * (1 + Real.log (finrank ℚ F) + logRootDisc F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, hJ0, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (logRootDisc F) := Real.one_le_exp hb
    unfold placeRadius
    nlinarith
  · have hle : B (balancedDegreeBound k) ≤ balanceBound B k := by
      have : (B (balancedDegreeBound k) : ℝ) ≤ balanceBound B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (balancedDegreeBound k) : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) ≤
        (balanceBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) ≤
        (balanceBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDisc F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem calcOneBelow (hE : BalancedElement) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : HoldsBelow (fun F _ _ ι κ _ _ => CalcBalanced F ι κ) e₀ n (3 * a) B) :
    HoldsBelow (fun F _ _ ι κ _ _ => CalcOne F ι κ) e₀ n a (balanceBound B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak hJ
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM hMJ
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hJ0, hthr, hB', hkL, hL9⟩ := levelNumbers he F B k J hk hJ
  have hpick : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm (z (u j)) ≤ logNorm U ∧
      lh U ≤ lh (z (u j)) + Real.log (9 * placeRadius F) ∧ lh V ≤ lh (z (u j)) + Real.log (9 * placeRadius F) ∧
      lh m ≤ Real.log (9 * placeRadius F ^ 2) ∧ logNorm m ≤ Real.log (9 * placeRadius F ^ 2) :=
    fun j => balancedPick (balancedMultiple hE) balancedLaws F (z (u j)) (hu j j.2).2.1
  choose U V m hUVm using hpick
  have hkK : k ≤ balancedDegreeBound k := by unfold balancedDegreeBound; nlinarith
  have h3k : 3 * k ≤ balancedDegreeBound k := by unfold balancedDegreeBound; nlinarith
  have hcardι : Fintype.card (BalancedLetter ι s) ≤ 3 * a := by
    simp only [BalancedLetter, Fintype.card_sum, Fintype.card_fin]
    omega
  have hcardκ : Fintype.card (BalancedRelationIndex κ s) ≤ 3 * a := by
    simp only [BalancedRelationIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (balancedDegreeBound k) ≤ balanceBound B k := by
    unfold balanceBound balancedDegreeBound
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have hsz := balanceSizes F ι s J z u τ U V hJ0 hL9 hz fun j => ⟨(hUVm j).2.2.2.2.1, (hUVm j).2.2.2.2.2.1⟩
  have hsl := balanceSlow F ι κ s k (balanceBound B k) (B (balancedDegreeBound k)) J z ρ u U V m hk hQ hJ0 hρ fun j =>
    ⟨(hUVm j).1, (mul_le_mul_of_nonneg_left (hUVm j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hM'J⟩ := balanceStages F ι s k J z u g γ M U V m hk hs hJ0 hkL
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hMJ
    fun j => ⟨(hUVm j).2.1, (hUVm j).2.2.1, (hUVm j).2.2.2.1, (hUVm j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hkill⟩ := hB F (BalancedLetter ι s) (BalancedRelationIndex κ s) s (balancedDegreeBound k) (2 * J) hcardι hcardκ
    (by omega) (by omega) hthr (balancedLetterPoint z U V) (balancedRelation ρ u m) (balancedPlace u s) g (balancedWeight τ)
    (fun j => γ j / 2) (M * ∏ j, m j) hsz hsl hst hM' hM'J
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hkK hkp, ?_⟩
  rw [map_balancedLetterPoint, map_balancedRelation] at hkill
  refine balanceKills nullMapOfCofactor renameCuts (relationCuts renameCuts mapOEv) placeCofactor mapOEv mapOBar
    relPointRename p ι κ n s k (balancedDegreeBound k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn h3k ?_ (fun j hj => (hu j hj).1) hkill
  have hprod : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact isUnit_of_isUnit_prod _ hprod

end AbcNumberFields.DegreeFree.Two
