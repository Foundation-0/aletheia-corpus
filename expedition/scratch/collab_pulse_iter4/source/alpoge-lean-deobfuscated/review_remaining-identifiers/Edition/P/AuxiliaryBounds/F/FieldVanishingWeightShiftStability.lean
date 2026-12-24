/- Reading edition
Establishes auxiliary growth bounds and controls changes in number field approximants
under transvections with bounded integral coordinates or lifted smaller residues.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.P.PathApproximationScalingBounds
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.AuxiliaryBounds.N.NumberFieldReductionDistanceTransfer
public import P.AuxiliaryBounds.G.GaloisTransvectionApproximation
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.L.LayeredDigitSumIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L}

private theorem constant_mul_sqrt_add_one_nonneg {G : ℝ} (hOneLeCardD3 : (1 : ℝ) ≤ Fintype.card w.D) (hsq : 1 ≤ √G) :
    0 ≤ w.supportedSet * (√G + 1) :=
  mul_nonneg (le_trans (by norm_num) (le_trans hOneLeCardD3 w.card_index_le_scale)) (by linarith)

private theorem constant_mul_sqrt_add_one_le {G : ℝ} (hOneLeCardD3 : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    w.supportedSet * (√G + 1) ≤ 3000 * w.supportedSet * G := by
  have hCNonneg : 0 ≤ w.supportedSet := le_trans (by norm_num) (le_trans hOneLeCardD3 w.card_index_le_scale)
  have hsG : √G ≤ G := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hb : √G + 1 ≤ 3000 * G := by linarith
  have := mul_le_mul_of_nonneg_left hb hCNonneg
  linarith

private theorem growth_le_scaled_growth {G : ℝ} (hOneLeCardD3 : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    G ≤ 3000 * w.supportedSet * G := by
  have hOneLeC : 1 ≤ w.supportedSet := le_trans hOneLeCardD3 w.card_index_le_scale
  nlinarith

theorem Setup2.VanishingWeights.dist_transvection_box_partition_le {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q a)
    (hc : w.supportedSet ≤ sc.T) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (integerShift : Δ → 𝓞 L)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * maxCoordAbs (w.galoisConjugateBasis β) (integerShift c) ≤ sc.τ * q / 4) :
    dist (J.Y (w.shiftByIntegralVector β X (integerShift ∘ Z)) ⊞₂ partitionValue w.W Z) (J.Y X ⊞₂ partitionValue w.W Z) ≤ 50 * sc.e := by
  have hω : w.Support2 sc.ω := J.supported4
  have hX' : Uniform2 (w.shiftByIntegralVector β X (integerShift ∘ Z)) :=
    (Indep.shearMatrix hX hXZ fun c => Equiv.addRight (coordReduce (w.galoisConjugateBasis β) q (integerShift c))).1
  have hτ : 0 < sc.τ := sc.eps_pos
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hOneLeCardD3 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hMostPrimesDist2 : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.reduce2 P (J.Y (w.shiftByIntegralVector β X (integerShift ∘ Z))) ⊞₂ w.reduce2 P (partitionValue w.W Z))
        (w.reduce2 P (J.Y X) ⊞₂ w.reduce2 P (partitionValue w.W Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.SubFamily := hω hP
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    obtain ⟨E, hECondition2, hIndepPairZ, hE, hRenamed⟩ := exists_gather_transvection_bound w hX hXZ integerShift hκ hSp sc.n
    have hPowDivQLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hQNonneg2]
      push_cast
      have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      have hYPowLeCardMul : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) hPPowLeYPow) hOneLeCardD3
      linarith only [hPPowLeYPow, J.hat, hYPowLeCardMul]
    have hEApprox : w.nearResidues P sc.n sc.τ E (fun o => lift2 (w.galoisConjugateBasis β) (X o)) := ⟨hECondition2, by linarith⟩
    have hSumApprox : w.nearResidues P sc.n sc.τ (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o)))
        (fun o => lift2 (w.galoisConjugateBasis β) (w.shiftByIntegralVector β X (integerShift ∘ Z) o)) := by
      refine ⟨(Indep.shearMatrix hECondition2 hIndepPairZ fun c => Equiv.addRight (w.primePowerReduction P sc.n (integerShift c))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ hSumApprox
    have d₂ := h₂ _ hEApprox
    have hcone : w.toBase5.cone2 P sc.n a (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o))) ⊞₂
        partitionValue (w.A.res P) Z = w.toBase5.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) Z := by
      simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
      simp only [Setup2.toBase5]
      rw [← (w.core P).pushforward_partition_element hDataZ]
      erw [← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box]
      congr 1
      have := ZeroEstimates.Cone.layeredDigitSum_shift_absorbed (w.sys P h7) (fun c => w.primePowerReduction P sc.n (integerShift c)) J.toBoundedStep
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hECondition2 hIndepPairZ
      simpa only [one_smul] using this
    rw [w.reduceAt_partitionElement hSp hDataZ]
    calc dist (w.reduce2 P (J.Y (w.shiftByIntegralVector β X (integerShift ∘ Z))) ⊞₂ partitionValue (w.A.res P) Z) (w.reduce2 P (J.Y X) ⊞₂ partitionValue (w.A.res P) Z)
        ≤ dist (w.reduce2 P (J.Y (w.shiftByIntegralVector β X (integerShift ∘ Z))) ⊞₂ partitionValue (w.A.res P) Z)
            (w.toBase5.cone2 P sc.n a (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o))) ⊞₂ partitionValue (w.A.res P) Z) +
          dist (w.toBase5.cone2 P sc.n a (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o))) ⊞₂ partitionValue (w.A.res P) Z)
            (w.reduce2 P (J.Y X) ⊞₂ partitionValue (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hF0 : (partitionValue w.W Z).mean2 = 0 := (w.W.degree_norm_embed (partitionPath_isAdapted hDataZ)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqrtGSq : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := pathApprox_partitionElement w hDataZ hsq he he1 (by rw [hSqrtGSq]; exact hH)
  rw [hSqrtGSq] at hFa
  have key := w.dist_boxAdd_le_of_most_reductions sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (constant_mul_sqrt_add_one_nonneg w hOneLeCardD3 hsq) (constant_mul_sqrt_add_one_le w hOneLeCardD3 hG) hMostPrimesDist2
  linarith

theorem Setup2.VanishingWeights.dist_transvection_box_weights_le {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q a)
    (hc : w.supportedSet ≤ sc.T) (J' : w.VanishingWeights sc β q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : SampleDomain → ResidueVector w.D q}
    {Y' : SampleDomain → ResidueVector w.D q'} (hXY : Uniform2 (pair2 X Y')) (hq : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 4) :
    dist (J.Y (w.shiftByIntegralVector β X (w.galoisIntegerLift β Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  have hω : w.Support2 sc.ω := J.supported4
  obtain ⟨hX, hY, hIndepXY⟩ := nondegenerate_pair_iff.1 hXY
  have hX' : Uniform2 (w.shiftByIntegralVector β X (w.galoisIntegerLift β Y')) :=
    (Indep.shearMatrix hX hIndepXY fun c => Equiv.addRight (coordReduce (w.galoisConjugateBasis β) q (lift2 (w.galoisConjugateBasis β) c))).1
  have hτ : 0 < sc.τ := sc.eps_pos
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hOneLeCardD3 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hMostPrimesDist2 : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.reduce2 P (J.Y (w.shiftByIntegralVector β X (w.galoisIntegerLift β Y'))) ⊞₂ w.reduce2 P (J'.Y Y'))
        (w.reduce2 P (J.Y X) ⊞₂ w.reduce2 P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    have n₃ : sc.ω.ForMostGoodPrimes sc.e _ := J'.names Y' hY
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hSp : P ∈ w.SubFamily := hω hP
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
    have hYPowLeCardMul : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      le_mul_of_one_le_left (le_trans (by positivity) hPPowLeYPow) hOneLeCardD3
    obtain ⟨E, eHat, hExpMul, hE, hIndepE, hsum⟩ := exists_pair_gather_transvection_bound w (β := β) hXY hSp sc.n
    obtain ⟨hECondition2, hEHatNondeg, hIndepEEHat⟩ := nondegenerate_pair_iff.1 hExpMul
    have hPowDivQLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hQNonneg2]; push_cast; linarith only [hPPowLeYPow, J.hat, hYPowLeCardMul]
    have hRatioLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hqPrimePos]; push_cast; linarith only [hPPowLeYPow, J'.hat, hYPowLeCardMul]
    have hCardRatioLeQuarterTau : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 4 := by rw [div_le_iff₀ hQNonneg2]; linarith
    have d₁ := h₁ (fun o => E o + eHat o)
      ⟨(Indep.shearMatrix hEHatNondeg hIndepEEHat.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨hECondition2, by linarith⟩
    have d₃ := h₃ eHat ⟨hEHatNondeg, by linarith⟩
    have hcone : w.toBase5.cone2 P sc.n a (fun o => E o + eHat o) ⊞₂ w.toBase5.cone2 P sc.n a' eHat =
        w.toBase5.cone2 P sc.n a E ⊞₂ w.toBase5.cone2 P sc.n a' eHat := by
      simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
      simp only [Setup2.toBase5]
      erw [← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box]
      congr 1
      have := ZeroEstimates.Cone.layeredDigitSum_shear_invariant (w.sys P h7) J.toBoundedStep J'.toBoundedStep 0 (fun m μ _ => by simpa using ha m μ) 1 1 hExpMul
      simpa using this
    calc dist (w.reduce2 P (J.Y (w.shiftByIntegralVector β X (w.galoisIntegerLift β Y'))) ⊞₂ w.reduce2 P (J'.Y Y'))
          (w.reduce2 P (J.Y X) ⊞₂ w.reduce2 P (J'.Y Y'))
        ≤ dist (w.reduce2 P (J.Y (w.shiftByIntegralVector β X (w.galoisIntegerLift β Y'))) ⊞₂ w.reduce2 P (J'.Y Y'))
            (w.toBase5.cone2 P sc.n a (fun o => E o + eHat o) ⊞₂ w.toBase5.cone2 P sc.n a' eHat) +
          dist (w.toBase5.cone2 P sc.n a (fun o => E o + eHat o) ⊞₂ w.toBase5.cone2 P sc.n a' eHat)
            (w.reduce2 P (J.Y X) ⊞₂ w.reduce2 P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
          exact add_le_add ((dist_comm _ _).trans_le d₂) ((dist_comm _ _).trans_le d₃)
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hGLeGDivE : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.dist_boxAdd_le_of_most_reductions sc hω hc (J.approx _ hX') (J.approx X hX) (J'.outputNode Y' hY).mean2
    (J'.approx Y' hY) (by linarith) (by linarith) (by linarith) (growth_le_scaled_growth w hOneLeCardD3 hG) hMostPrimesDist2
  linarith

theorem Setup2.VanishingWeights.dist_transvection_le_add_entropy_error {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q a)
    (hc : w.supportedSet ≤ sc.T) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (integerShift : Δ → 𝓞 L) {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * maxCoordAbs (w.galoisConjugateBasis β) (integerShift c) ≤ τ₀ * q) :
    dist (J.Y (w.shiftByIntegralVector β X (integerShift ∘ Z)) ⊞₂ partitionValue w.W Z) (J.Y X ⊞₂ partitionValue w.W Z) ≤
      50 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hω : w.Support2 sc.ω := J.supported4
  have hX' : Uniform2 (w.shiftByIntegralVector β X (integerShift ∘ Z)) :=
    (Indep.shearMatrix hX hXZ fun c => Equiv.addRight (coordReduce (w.galoisConjugateBasis β) q (integerShift c))).1
  have hτ : 0 < sc.τ := sc.eps_pos
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hOneLeCardD3 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.tLe]
  have hSqrtTermNonneg : 0 ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := Setup2.VanishingWeights.norm_le_of_boundedBy w J hX'
    have hn₂ := Setup2.VanishingWeights.norm_le_of_boundedBy w J hX
    have hd : dist (J.Y (w.shiftByIntegralVector β X (integerShift ∘ Z)) ⊞₂ partitionValue w.W Z) (J.Y X ⊞₂ partitionValue w.W Z) ≤ 4 * √sc.T := by
      refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
      erw [dist_self]; rw [add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change norm2 _ + norm2 _ ≤ _
      linarith
    have hEntropyArgLeOne : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have hEntropyBound6 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) hEntropyArgLeOne
    have hs : √(sc.T / 4) ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [hEntropyBound6, hε, hT])
    have hSqrtQuarterEqHalf : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hSqrtTNonneg : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have hMostPrimesDist2 : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.reduce2 P (J.Y (w.shiftByIntegralVector β X (integerShift ∘ Z))) ⊞₂ w.reduce2 P (partitionValue w.W Z))
        (w.reduce2 P (J.Y X) ⊞₂ w.reduce2 P (partitionValue w.W Z)) ≤
          2 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.SubFamily := hω hP
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    obtain ⟨E, hECondition2, hIndepPairZ, hE, hRenamed⟩ := exists_gather_transvection_bound w hX hXZ integerShift hκ hSp sc.n
    obtain ⟨E'', hEDoubleSpec⟩ := w.exists_nondegenerate_mod_approx2 hSp (n := sc.n) hX'
    have hPowDivQLe : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hQNonneg2]; push_cast
      have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      have hYPowLeCardMul : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) hPPowLeYPow) hOneLeCardD3
      linarith only [hPPowLeYPow, J.hat, hYPowLeCardMul]
    have hTauZeroMulQDivQ : τ₀ * q / q = τ₀ := by field_simp
    rw [hTauZeroMulQDivQ] at hRenamed
    have hSumNondeg : Uniform2 (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o))) :=
      (Indep.shearMatrix hECondition2 hIndepPairZ fun c => Equiv.addRight (w.primePowerReduction P sc.n (integerShift c))).1
    have d₁ := h₁ E'' ⟨hEDoubleSpec.1, by linarith [hEDoubleSpec.2]⟩
    have d₂ := h₂ E ⟨hECondition2, by linarith⟩
    have hcone : w.toBase5.cone2 P sc.n a (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o))) ⊞₂
        partitionValue (w.A.res P) Z = w.toBase5.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) Z := by
      simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
      simp only [Setup2.toBase5]
      rw [← (w.core P).pushforward_partition_element hDataZ]
      erw [← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box]
      congr 1
      have := ZeroEstimates.Cone.layeredDigitSum_shift_absorbed (w.sys P h7) (fun c => w.primePowerReduction P sc.n (integerShift c)) J.toBoundedStep
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hECondition2 hIndepPairZ
      simpa only [one_smul] using this
    have hp : prob (fun o => E'' o - (E o + w.primePowerReduction P sc.n (integerShift (Z o))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := FiniteProbability.prob_nonneg (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o)) ≠
        w.primePowerReduction P sc.n (w.galoisIntegerLift β (w.shiftByIntegralVector β X (integerShift ∘ Z)) o))
      have : prob (fun o => E'' o - (E o + w.primePowerReduction P sc.n (integerShift (Z o))) ≠ 0) ≤
          prob (fun o => E'' o ≠ w.primePowerReduction P sc.n (w.galoisIntegerLift β (w.shiftByIntegralVector β X (integerShift ∘ Z)) o)) +
            prob (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o)) ≠ w.primePowerReduction P sc.n (w.galoisIntegerLift β (w.shiftByIntegralVector β X (integerShift ∘ Z)) o)) :=
        FiniteProbability.event_measure_le_add_of_imp_or (fun o h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [hEDoubleSpec.2]
    have hMismatchBound : prob (fun o => E'' o ≠ w.primePowerReduction P sc.n (w.galoisIntegerLift β (w.shiftByIntegralVector β X (integerShift ∘ Z)) o)) ≤
        (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q := hEDoubleSpec.2
    have hLogCardZModLeT : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hLogPLeLogY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) hPLeY
      have hNCastNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.depthBound2, mul_le_mul_of_nonneg_left hLogPLeLogY hNCastNonneg]
    have hLogCardZModNonneg : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun o => E'' o - (E o + w.primePowerReduction P sc.n (integerShift (Z o)))) ≤
        Real.binEntropy (prob fun o => E'' o - (E o + w.primePowerReduction P sc.n (integerShift (Z o))) ≠ 0) +
          (prob fun o => E'' o - (E o + w.primePowerReduction P sc.n (integerShift (Z o))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_le_fano_const (FiniteProbability.loc_comp_binary hEDoubleSpec.1.1 hSumNondeg.1 (fun a b => a - b)) 0
    have hp0 := FiniteProbability.prob_nonneg (fun o => E'' o - (E o + w.primePowerReduction P sc.n (integerShift (Z o))) ≠ 0)
    have hEntropyBound6 : Real.binEntropy (prob fun o => E'' o - (E o + w.primePowerReduction P sc.n (integerShift (Z o))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp hLogCardZModLeT hLogCardZModNonneg (by linarith)
    have hConeDistBound : dist (w.toBase5.cone2 P sc.n a E'')
        (w.toBase5.cone2 P sc.n a (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o)))) ≤
        4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [ZeroEstimates.Setup2.cone2, dif_pos h7]
      simp only [Setup2.toBase5]
      erw [(w.core P).isometry_shift_increment.dist_eq]
      refine le_trans (ZeroEstimates.Cone.dist_layeredDigitSum_le_entropy (w.sys P h7) J.toBoundedStep (ϱ := 1) (fun μ _ => J.le_one 0 μ)
        hEDoubleSpec.1 hSumNondeg) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [w.reduceAt_partitionElement hSp hDataZ]
    calc dist (w.reduce2 P (J.Y (w.shiftByIntegralVector β X (integerShift ∘ Z))) ⊞₂ partitionValue (w.A.res P) Z) (w.reduce2 P (J.Y X) ⊞₂ partitionValue (w.A.res P) Z)
        ≤ dist (w.reduce2 P (J.Y (w.shiftByIntegralVector β X (integerShift ∘ Z))) ⊞₂ partitionValue (w.A.res P) Z)
            (w.toBase5.cone2 P sc.n a E'' ⊞₂ partitionValue (w.A.res P) Z) +
          dist (w.toBase5.cone2 P sc.n a E'' ⊞₂ partitionValue (w.A.res P) Z)
            (w.toBase5.cone2 P sc.n a (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o))) ⊞₂ partitionValue (w.A.res P) Z) +
          dist (w.toBase5.cone2 P sc.n a (fun o => E o + w.primePowerReduction P sc.n (integerShift (Z o))) ⊞₂ partitionValue (w.A.res P) Z)
            (w.reduce2 P (J.Y X) ⊞₂ partitionValue (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_) (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_)) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · erw [dist_self]; exact add_le_add hConeDistBound le_rfl
          · rw [hcone]
            refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have hF0 : (partitionValue w.W Z).mean2 = 0 := (w.W.degree_norm_embed (partitionPath_isAdapted hDataZ)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqrtGSq : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := pathApprox_partitionElement w hDataZ hsq he he1 (by rw [hSqrtGSq]; exact hH)
  rw [hSqrtGSq] at hFa
  have key := w.dist_boxAdd_le_of_most_reductions sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (constant_mul_sqrt_add_one_nonneg w hOneLeCardD3 hsq) (constant_mul_sqrt_add_one_le w hOneLeCardD3 hG) hMostPrimesDist2
  linarith

end ZeroEstimates.Field.Quantitative2
