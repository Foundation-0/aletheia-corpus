import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Main
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Defs
import AbcConjecture.NumberFields.TowerBound.Homogenization

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Two
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree kap kH scH homogenisingTowerWeight tau' gam' pl' iQ)
open AbcNumberFields.E.Homog (homogenisationEta)
open Module Homog
variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open HomogenisationLogBounds in
theorem valNumbers : ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  level e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (scH k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (kH k : ℝ) * (Q' + 1) * Real.log q ≤ scH k * J ∧ Real.log q ≤ homogenisationEta k * J ∧
    Q' * Real.log q ≤ scH k * J ∧ Q' * Real.log (3 + radius F) ≤ scH k * J := by
  intro F _ _ k Q' q J hk hJ hq hqJ
  obtain ⟨hL0, -, hB, hBc, -⟩ := levelLaws e₀ F
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hQ0 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  set a : ℝ := 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) with ha
  have hBa : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) = a ^ 2 := by rw [ha]; push_cast; ring
  have ha1 : 10 ^ 4 * (Q' + 1) ≤ a := by rw [ha]; nlinarith
  have hJa : a ^ 2 ≤ J := hBa ▸ (hB _).trans hJ
  have hJ0 : 0 < J := by nlinarith
  have hsc : ((scH k : ℕ) : ℝ) = 4 * k := by simp [scH]
  have hkH : ((kH k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [kH]
  have hXk : (scH k : ℝ) * J = 4 * k * J := by rw [hsc]
  have hXJ : J ≤ (scH k : ℝ) * J := by rw [hXk]; nlinarith
  have hX4 : 4 * a ^ 2 ≤ (scH k : ℝ) * J := by rw [hXk]; nlinarith
  have hq1 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hmain := div_ten_mul_log_le a ((scH k : ℝ) * J) q (by nlinarith) hX4 hq hqJ
  have hkHa : (kH k : ℝ) * (Q' + 1) = a / 10 := by rw [hkH, ha]; ring
  refine ⟨hJ0, hq1, by rw [hkHa]; exact hmain, ?_, ?_, ?_⟩
  · have h1 : 1000 * (k : ℝ) ^ 8 * Real.log q ≤ 4 * k * J := by
      have hle : 1000 * (k : ℝ) ^ 8 ≤ a / 10 := by rw [ha]; nlinarith
      calc 1000 * (k : ℝ) ^ 8 * Real.log q ≤ a / 10 * Real.log q :=
            mul_le_mul_of_nonneg_right hle hq1.le
        _ ≤ (scH k : ℝ) * J := hmain
        _ = 4 * k * J := hXk
    have h2 : 4 * (k : ℝ) * J ≤ 25 * (k : ℝ) ^ 2 * J := by nlinarith
    have h3 : 40 * (k : ℝ) ^ 6 * Real.log q ≤ J := by
      have hpos : 0 < 25 * (k : ℝ) ^ 2 := by positivity
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul_of_pos_left hc hpos
      nlinarith
    rw [homogenisationEta, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  · have hle : (Q' : ℝ) ≤ a / 10 := by rw [ha]; nlinarith
    calc (Q' : ℝ) * Real.log q ≤ a / 10 * Real.log q := mul_le_mul_of_nonneg_right hle hq1.le
      _ ≤ (scH k : ℝ) * J := hmain
  · have hr := log_three_add_radius_le F hL0
    have hc := hBc ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) 1 he
    rw [hBa, pow_one] at hc
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hlog : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
    have hprod : 1 + Real.log (finrank ℚ F) + logRootDisc F ≤
        (1 + Real.log (finrank ℚ F) + logRootDisc F) := by nlinarith
    have h4Q : 4 * (Q' : ℝ) ≤ a ^ 2 := by nlinarith
    have hS : 0 ≤ 1 + Real.log (finrank ℚ F) + logRootDisc F := by linarith
    calc (Q' : ℝ) * Real.log (3 + radius F)
          ≤ Q' * (4 * (1 + Real.log (finrank ℚ F) + logRootDisc F)) :=
          mul_le_mul_of_nonneg_left hr hQ0
      _ = 4 * Q' * (1 + Real.log (finrank ℚ F) + logRootDisc F) := by ring
      _ ≤ a ^ 2 * (1 + Real.log (finrank ℚ F) + logRootDisc F) :=
          mul_le_mul h4Q hprod hS (by positivity)
      _ ≤ level e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F := hc
      _ ≤ J := hJ
      _ ≤ (scH k : ℝ) * J := hXJ

omit he in
private theorem weight_nonneg {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (hJ : 0 < J)
    (h : lh x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ lh x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 hJ
  linarith

theorem hVal : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    level e₀ ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (scH k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (iQ n k q J + expo q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ radius F * w (z (u j) : F)) →
  (∀ l : Tw' ι Unit s, homogenisedDenominatorExp n k q J τ z u l * Real.log q ≤ homogenisedWeights n k τ u l * (scH k * J) ∧
    Q' * (lh (homogenisedNumerators n k q J z u c l) - homogenisedDenominatorExp n k q J τ z u l * Real.log q) ≤ scH k * J) ∧
  (kH k : ℝ) * (Q' + 1) * Real.log q ≤ scH k * J := by
  intro F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c hJ hz hbal hq hq2 hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨hJ0, -, hkey, heta, hQq, hQr⟩ := valNumbers he F k Q' q J hk hJ hq hq2
  have hz' : ∀ l, lh (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, weight_nonneg hJ0 (hz l).1, (hz l).2⟩
  have hO' := valOld F ι n s k hn hnk Q' J z u τ q c hJ0 hq heta hz'
  have hVE' := quotientTowerValuesSmall_holds houseLaws F ι n s k hn hnk Q' J z u τ q c hJ0 hq heta hQq hz' (fun j => (hbal j j.2).1)
  have hSC' := remainderTowerValuesSmall_holds houseLaws F ι n s k hn hnk Q' J z u τ q c hJ0 hq heta hQq hQr hz' (fun j => hbal j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hkey⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hO'.1 l
  · exact hO'.2
  · fin_cases a
    · exact hVE' j 0 (Or.inl rfl)
    · exact hVE' j 1 (Or.inr rfl)
    · exact hSC' j 2 (Or.inl rfl)
    · exact hSC' j 3 (Or.inr rfl)

theorem calcBalancedBelow (hR : SmallRemainder) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hA : HoldsBelow (fun F _ _ ι κ _ _ => CalcAdic F ι κ) e₀ n (6 * a ^ 2) B) :
    HoldsBelow (fun F _ _ ι κ _ _ => CalcBalanced F ι κ) e₀ n a (E.hgF B) := by
  intro F _ _ ι κ _ _ s k J hιa hκa hsa hak hJ z ρ u g τ γ M hz hρ hu hM0 hMJ
  have hι := hιa.trans hak
  have hκ := hκa.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  obtain ⟨hι', hκ', -, -, hs', hak'⟩ := Tower.card_homog_le (φ := Unit) hιa hκa (by simp only [Fintype.card_unit]; omega) hn hna hsa hak
  classical
  obtain ⟨-, hmono, hge, -, -⟩ := levelLaws e₀ F
  obtain ⟨-, -, -, -, -, hkk, hk1⟩ :=
    AbcNumberFields.E.Homog.hShape ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have hBle : B (kH k) + 1 ≤ E.hgF B k := by
    unfold E.hgF kH
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJpos : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hBle) ((hge _).trans hJ)
  have hsc : (1 : ℝ) ≤ scH k := by exact_mod_cast (show 1 ≤ scH k by unfold scH; omega)
  have hJ' : level e₀ (B (kH k)) F ≤ scH k * J :=
    ((hmono _ _ (Nat.le_of_succ_le hBle)).trans hJ).trans (le_mul_of_one_le_left hJpos.le hsc)
  obtain ⟨hτ0, hτ', hpl, hM'0, hM'J⟩ := hPre F ι n s k hι hn hnk hs J z u g τ γ M hJpos hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM0 hMJ
  obtain ⟨q, hq, hq2, hall⟩ := hA F (Tw' ι Unit s) (Rl' κ Unit s) s (kH k) (scH k * J) hι' hκ' hs' hak' hJ'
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
  have hthr : level e₀ ((10 ^ 4 * k ^ 8 * (B (kH k) + 1)) ^ 2) F ≤ J := hJ
  obtain ⟨hadm, -⟩ := hVal he F ι n s k hι hn hnk hs (B (kH k)) J z u τ q c hthr hz
    (fun j hj => ⟨(hpl j hj).2.1, (hu j hj).2.1⟩) hq hq2 hc
  have hτb : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨hτ0 l, (hz l).2⟩
  obtain ⟨hrel, hplv⟩ := hRel F ι κ n s k hι hκ hn hnk hs (E.hgF B k) (B (kH k)) J z ρ u τ q c hJpos hBle hτb hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, hkill⟩ := hall (homogenisedNumerators n k q J z u c) (homogenisedDenominatorExp n k q J τ z u)
    (relH n k τ (relWeight n k τ ρ) ρ u) hadm hrel hplv
  obtain ⟨qu, hqu⟩ := castUnit p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : Tw' ι Unit s → Witt p := fun l => (↑qu⁻¹ : Witt p) ^ homogenisedDenominatorExp n k q J τ z u l * σ (homogenisedNumerators n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : Witt p) ^ homogenisedDenominatorExp n k q J τ z u l * z' l = σ (homogenisedNumerators n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← hqu, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hmap := mapRel F ι κ n s k τ ρ u (Witt p) σ hτb (fun i => (hρ i).1.1)
  have hK2 : KillsAt p n s (kH k) z' (relH n k τ (relWeight n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (placeTower s) g (homogenisedWeights n k τ u) (gam' k γ) := by
    have e : (fun i => MvPolynomial.map σ (relH (s := s) n k τ (relWeight n k τ ρ) ρ u i)) =
        relH n k τ (relWeight n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext hmap.1
    rw [← e]
    exact hkill z' hz'
  have hmt : ((q : ℕ) : Witt p) ^ iQ n k q J * z' tT = 1 := (hz' tT).trans (map_one σ)
  have hK3 := hKill ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (relWeight n k τ ρ) hτb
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

end AbcNumberFields.DegreeFree.Two
