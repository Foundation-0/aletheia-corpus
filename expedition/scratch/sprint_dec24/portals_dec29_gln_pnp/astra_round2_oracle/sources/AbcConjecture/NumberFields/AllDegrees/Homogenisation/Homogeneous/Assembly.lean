import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.FieldStatement
import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.AnnihilationStatement
import AbcConjecture.NumberFields.AllDegrees.Lattice
import AbcConjecture.NumberFields.Effective.Homogenization.ShapeSize

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree kap kH scH homogenisingTowerWeight tau' gam' pl' iQ)

theorem divisionWithSmallRemainder_of (h : SmallRemainder) : DivisionWithSmallRemainder :=
  fun F _ _ a u hu => h F a u hu

theorem calcBalancedOf_of (hT : ThresholdLaws) (hR : SmallRemainder) (hP : HomogenisedHypotheses) (hV : HomogenisedPointBounds) (hRl : HomogenisedRelationsVanish₂)
    (hMap : MapRel) (hK : HomogenisedVanishingTransfer) (hU : CastUnit) : CalcBalancedOf := by
  intro B hA F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hJ z ρ u g τ γ M hz hρ hu hM0 hMJ
  classical
  obtain ⟨-, hmono, hge, -, -⟩ := hT F
  obtain ⟨hι', hκ', -, hn', hs', hkk, hk1⟩ :=
    AbcNumberFields.E.Homog.hShape ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have hBle : B (kH k) + 1 ≤ E.hgF B k := by
    unfold E.hgF kH
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJpos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hBle) ((hge _).trans hJ)
  have hsc : (1 : ℝ) ≤ scH k := by exact_mod_cast (show 1 ≤ scH k by unfold scH; omega)
  have hJ' : threshold (B (kH k)) F ≤ scH k * J :=
    ((hmono _ _ (Nat.le_of_succ_le hBle)).trans hJ).trans (le_mul_of_one_le_left hJpos.le hsc)
  obtain ⟨hτ0, hτ', hpl, hM'0, hM'J⟩ := hP F ι n s k hι hn hnk hs J z u g τ γ M hJpos hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM0 hMJ
  obtain ⟨q, hq, hq2, hall⟩ := hA F (Tw' ι Unit s) (Rl' κ Unit s) n s (kH k) (scH k * J) hι' hκ' hn hn' hs' hJ'
    (placeTower s) (fun j => z (u j)) g (homogenisedWeights n k τ u) (gam' k γ) (mulProdPlaceValues s z u M) hτ'
    (fun j hj => ⟨(hpl j hj).1, (hpl j hj).2.2.1, (hpl j hj).2.2.2.1, (hpl j hj).2.2.2.2.1, (hpl j hj).2.2.2.2.2.1⟩)
    hM'0 hM'J
  have hDiv := divisionWithSmallRemainder_of hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (iQ n k q J + expo q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (iQ n k q J + expo q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ radius F * w (z (u j) : F) := by
    intro j hj w
    have h := (hpl j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have hthr : threshold ((10 ^ 4 * k ^ 8 * (B (kH k) + 1)) ^ 2) F ≤ J := hJ
  obtain ⟨hadm, -⟩ := hV hT F ι n s k hι hn hnk hs (B (kH k)) J z u τ q c hthr hz
    (fun j hj => ⟨(hpl j hj).2.1, (hu j hj).2.1⟩) hq hq2 hc
  have hτb : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨hτ0 l, (hz l).2⟩
  obtain ⟨hrel, hplv⟩ := hRl F ι κ n s k hι hκ hn hnk hs (E.hgF B k) (B (kH k)) J z ρ u τ q c hJpos hBle hτb hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, hkill⟩ := hall (homogenisedNumerators n k q J z u c) (homogenisedDenominatorExp n k q J τ z u)
    (relH n k τ (relWeight n k τ ρ) ρ u) hadm hrel hplv
  obtain ⟨qu, hqu⟩ := hU p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : Tw' ι Unit s → Witt p := fun l => (↑qu⁻¹ : Witt p) ^ homogenisedDenominatorExp n k q J τ z u l * σ (homogenisedNumerators n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : Witt p) ^ homogenisedDenominatorExp n k q J τ z u l * z' l = σ (homogenisedNumerators n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← hqu, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hmap := hMap F ι κ n s k τ ρ u (Witt p) σ hτb (fun i => (hρ i).1.1)
  have hK2 : KillsAt p n s (kH k) z' (relH n k τ (relWeight n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (placeTower s) g (homogenisedWeights n k τ u) (gam' k γ) := by
    have e : (fun i => MvPolynomial.map σ (relH (s := s) n k τ (relWeight n k τ ρ) ρ u i)) =
        relH n k τ (relWeight n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext hmap.1
    rw [← e]
    exact hkill z' hz'
  have hmt : ((q : ℕ) : Witt p) ^ iQ n k q J * z' tT = 1 := (hz' tT).trans (map_one σ)
  have hK3 := hK ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (relWeight n k τ ρ) hτb
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hpl j hj).2.2.2.2.2.2⟩) hmap.2 _ z' hmt hK2
  have hpt : (fun l => (((q : ℕ) : Witt p) ^ iQ n k q J) ^ kap n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [hpt] at hK3
  refine ⟨p, hp, σ, ?_, hkk.trans hkp, hK3⟩
  have e : σ (mulProdPlaceValues s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [mulProdPlaceValues, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end AbcNumberFields.DegreeFree.Homog
