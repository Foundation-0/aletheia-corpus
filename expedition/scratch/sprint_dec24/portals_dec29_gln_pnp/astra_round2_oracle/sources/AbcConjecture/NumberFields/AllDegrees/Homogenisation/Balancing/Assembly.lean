import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.FieldStatement
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.NullSpaceStatement
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.HypothesesStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations MvPolynomial NumberField UniformInequality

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

theorem calcOneOf_of (hP : BalancedPick) (hN : ThresholdNumbers) (hSz : BalanceSizes) (hSl : BalanceSlow)
    (hSt : BalanceStages) (hK : BalanceKills) : CalcOneOf := by
  intro B hB F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hJ
  intro z ρ u g τ γ M hz hρ hu hM hMJ
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hJ0, hthr, hB', hkL, hL9⟩ := hN F B k J hk hJ
  have hpick : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm (z (u j)) ≤ logNorm U ∧
      lh U ≤ lh (z (u j)) + Real.log (9 * placeRadius F) ∧ lh V ≤ lh (z (u j)) + Real.log (9 * placeRadius F) ∧
      lh m ≤ Real.log (9 * placeRadius F ^ 2) ∧ logNorm m ≤ Real.log (9 * placeRadius F ^ 2) :=
    fun j => hP F (z (u j)) (hu j j.2).2.1
  choose U V m hUVm using hpick
  have hkK : k ≤ balancedDegreeBound k := by unfold balancedDegreeBound; nlinarith
  have h3k : 3 * k ≤ balancedDegreeBound k := by unfold balancedDegreeBound; nlinarith
  have hcardι : Fintype.card (BalancedLetter ι s) ≤ balancedDegreeBound k := by
    simp only [BalancedLetter, Fintype.card_sum, Fintype.card_fin]
    omega
  have hcardκ : Fintype.card (BalancedRelationIndex κ s) ≤ balancedDegreeBound k := by
    simp only [BalancedRelationIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (balancedDegreeBound k) ≤ balanceBound B k := by
    unfold balanceBound balancedDegreeBound
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have hsz := hSz F ι s J z u τ U V hJ0 hL9 hz fun j => ⟨(hUVm j).2.2.2.2.1, (hUVm j).2.2.2.2.2.1⟩
  have hsl := hSl F ι κ s k (balanceBound B k) (B (balancedDegreeBound k)) J z ρ u U V m hk hQ hJ0 hρ fun j =>
    ⟨(hUVm j).1, (mul_le_mul_of_nonneg_left (hUVm j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hM'J⟩ := hSt F ι s k J z u g γ M U V m hk hs hJ0 hkL
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hMJ
    fun j => ⟨(hUVm j).2.1, (hUVm j).2.2.1, (hUVm j).2.2.2.1, (hUVm j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hkill⟩ := hB F (BalancedLetter ι s) (BalancedRelationIndex κ s) n s (balancedDegreeBound k) (2 * J) hcardι hcardκ hn
    (hnk.trans hkK) (hs.trans hkK) hthr (balancedLetterPoint z U V) (balancedRelation ρ u m) (balancedPlace u s) g (balancedWeight τ)
    (fun j => γ j / 2) (M * ∏ j, m j) hsz hsl hst hM' hM'J
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hkK hkp, ?_⟩
  rw [map_balancedLetterPoint, map_balancedRelation] at hkill
  refine hK p ι κ n s k (balancedDegreeBound k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn h3k ?_ (fun j hj => (hu j hj).1) hkill
  have hprod : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact isUnit_of_isUnit_prod _ hprod

end AbcNumberFields.DegreeFree.Homog.Balance
