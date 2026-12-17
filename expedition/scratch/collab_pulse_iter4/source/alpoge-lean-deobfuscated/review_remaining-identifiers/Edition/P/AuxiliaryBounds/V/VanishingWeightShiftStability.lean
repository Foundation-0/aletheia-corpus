/- Reading edition
Bounds changes in vanishing-weight approximants under bounded integer shifts from
independent local variables or lifts of smaller residues, including an entropy correction
for larger shifts.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.R.RationalPathApproximationBounds
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
public import P.AuxiliaryBounds.R.ReductionDistanceTransfer
public import P.AuxiliaryBounds.M.ModularShiftApproximation
public import P.AuxiliaryBounds.L.LayeredDigitSumIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2) {sc : InfiniteDepthScaling}

theorem Setup2.VanishingWeights.dist_shift_box_partition_le {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a) {X : SampleDomain → ZMod q}
    (hX : Uniform2 X) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hXZ : Indep X Z) (hH : H Z ≤ sc.G)
    (integerShift : Δ → ℤ) (hκ : ∀ c, |(integerShift c : ℝ)| ≤ sc.τ * q / 4) :
    dist (J.Y (shift2 X (integerShift ∘ Z)) ⊞₂ partitionValue w.A.toEquivariantModel Z) (J.Y X ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤ 50 * sc.e := by
  have hX' : Uniform2 (shift2 X (integerShift ∘ Z)) :=
    (Indep.shearMatrix hX hXZ fun c => Equiv.addRight ((integerShift c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.eps_pos
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hMostPrimesDist : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y (shift2 X (integerShift ∘ Z))) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel Z))
        (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    obtain ⟨E, hEAux14, hIndepPairZ, hE, hRenamed⟩ := exists_indep_approximate_shift_reduction hX hXZ integerShift hκ ((P : ℕ) ^ sc.n)
    have hPrimePowDivQLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hQNonneg2]
      push_cast
      have hPowLe48 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      linarith only [hPowLe48, J.hat]
    have hEModApprox : IsApproximateReduction sc.τ E (lift2 X) := ⟨hEAux14, by linarith⟩
    have hShiftedEModApprox : IsApproximateReduction sc.τ (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) (lift2 (shift2 X (integerShift ∘ Z))) := by
      refine ⟨(Indep.shearMatrix hEAux14 hIndepPairZ fun c => Equiv.addRight ((integerShift c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ hShiftedEModApprox
    have d₂ := h₂ _ hEModApprox
    have hcone : w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        partitionValue (w.A.res P) Z = w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) Z := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [← (w.core P).pushforward_partition_element hDataZ, ← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box]
      congr 1
      have := ZeroEstimates.Cone.layeredDigitSum_shift_absorbed (w.sys P h7) (fun c => ((integerShift c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.toBoundedStep
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hEAux14 hIndepPairZ
      simpa only [one_smul] using this
    rw [reduce_partitionElement P hDataZ]
    calc dist (w.A.restrictValue P (J.Y (shift2 X (integerShift ∘ Z))) ⊞₂ partitionValue (w.A.res P) Z) (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) Z)
        ≤ dist (w.A.restrictValue P (J.Y (shift2 X (integerShift ∘ Z))) ⊞₂ partitionValue (w.A.res P) Z)
            (w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ partitionValue (w.A.res P) Z) +
          dist (w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ partitionValue (w.A.res P) Z)
            (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hF0 : (partitionValue w.A.toEquivariantModel Z).mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hDataZ)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqrtGSq : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := pathApprox_partitionElement w hDataZ hsq he he1 (by rw [hSqrtGSq]; exact hH)
  rw [hSqrtGSq] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.dist_boxAdd_le_of_most_reductions sc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hMostPrimesDist
  linarith

theorem Setup2.VanishingWeights.dist_shift_lift_box_approximant_le {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    (J' : w.VanishingWeights sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : SampleDomain → ZMod q} {Y' : SampleDomain → ZMod q'}
    (hXY : Uniform2 (pair2 X Y')) (hq : (q' : ℝ) ≤ sc.τ * q / 4) :
    dist (J.Y (shift2 X (lift2 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  obtain ⟨hX, hY, hIndepXY⟩ := nondegenerate_pair_iff.1 hXY
  have hX' : Uniform2 (shift2 X (lift2 Y')) :=
    (Indep.shearMatrix hX hIndepXY fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.eps_pos
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hMostPrimesDist : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y (shift2 X (lift2 Y'))) ⊞₂ w.A.restrictValue P (J'.Y Y'))
        (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    have n₃ : sc.ω.ForMostGoodPrimes sc.e _ := J'.names Y' hY
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hPowLe48 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
    obtain ⟨E, eHat, hPairNondeg, hE, hIndep, hsum⟩ := exists_pair_shift_approximation hXY ((P : ℕ) ^ sc.n)
    obtain ⟨hEAux14, hEHatNondeg, hIndepEEHat⟩ := nondegenerate_pair_iff.1 hPairNondeg
    have hPrimePowDivQLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hQNonneg2]; push_cast; linarith only [hPowLe48, J.hat]
    have hRatioLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hqPrimePos]; push_cast; linarith only [hPowLe48, J'.hat]
    have hQPrimeDivQLeTauQuarter : (q' : ℝ) / q ≤ sc.τ / 4 := by rw [div_le_iff₀ hQNonneg2]; linarith
    have d₁ := h₁ (fun ω => E ω + eHat ω)
      ⟨(Indep.shearMatrix hEHatNondeg hIndepEEHat.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨hEAux14, by linarith⟩
    have d₃ := h₃ eHat ⟨hEHatNondeg, by linarith⟩
    have hcone : w.cone2 P sc.n a (fun ω => E ω + eHat ω) ⊞₂ w.cone2 P sc.n a' eHat =
        w.cone2 P sc.n a E ⊞₂ w.cone2 P sc.n a' eHat := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box]
      congr 1
      have := ZeroEstimates.Cone.layeredDigitSum_shear_invariant (w.sys P h7) J.toBoundedStep J'.toBoundedStep 0 (fun m μ _ => by simpa using ha m μ) 1 1 hPairNondeg
      simpa using this
    calc dist (w.A.restrictValue P (J.Y (shift2 X (lift2 Y'))) ⊞₂ w.A.restrictValue P (J'.Y Y'))
          (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (J'.Y Y'))
        ≤ dist (w.A.restrictValue P (J.Y (shift2 X (lift2 Y'))) ⊞₂ w.A.restrictValue P (J'.Y Y'))
            (w.cone2 P sc.n a (fun ω => E ω + eHat ω) ⊞₂ w.cone2 P sc.n a' eHat) +
          dist (w.cone2 P sc.n a (fun ω => E ω + eHat ω) ⊞₂ w.cone2 P sc.n a' eHat)
            (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
          rw [dist_comm (w.cone2 P sc.n a E), dist_comm (w.cone2 P sc.n a' eHat)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 := le_trans sc.power_bound (by rw [div_le_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])
  have hGLeGDivE : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.dist_boxAdd_le_of_most_reductions sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) hMostPrimesDist
  linarith

theorem Setup2.VanishingWeights.dist_shift_box_le_with_entropy {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (integerShift : Δ → ℤ) {τ₀ : ℝ} (hTauBound7 : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(integerShift c : ℝ)| ≤ τ₀ * q) :
    dist (J.Y (shift2 X (integerShift ∘ Z)) ⊞₂ partitionValue w.A.toEquivariantModel Z) (J.Y X ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤
      50 * sc.e + 20 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : Uniform2 (shift2 X (integerShift ∘ Z)) :=
    (Indep.shearMatrix hX hXZ fun c => Equiv.addRight ((integerShift c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.eps_pos
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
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
    have hd : dist (J.Y (shift2 X (integerShift ∘ Z)) ⊞₂ partitionValue w.A.toEquivariantModel Z) (J.Y X ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤
        4 * √sc.T := by
      refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
      rw [dist_self, add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change norm2 _ + norm2 _ ≤ _
      linarith
    have hEntropyArgLeOne : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have hEntropyBound5 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) hEntropyArgLeOne
    have hs : √(sc.T / 4) ≤ entropyScale (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [hEntropyBound5, hε, hT])
    have hSqrtQuarterEqHalf : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hSqrtTNonneg : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have hMostPrimesDist : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y (shift2 X (integerShift ∘ Z))) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel Z))
        (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (partitionValue w.A.toEquivariantModel Z)) ≤
          2 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂)
      (by linarith [le_trans sc.power_bound (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    obtain ⟨E, hEAux14, hIndepPairZ, hE, hRenamed⟩ := exists_indep_approximate_shift_reduction hX hXZ integerShift hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', hEApprox⟩ := exists_nondegenerate_mod_approx2 (m := ((P : ℕ) ^ sc.n)) hX'
    have hPrimePowDivQLe : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hQNonneg2]; push_cast
      have hPowLe48 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      linarith only [hPowLe48, J.hat]
    have hTauZeroMulQDivQ : τ₀ * q / q = τ₀ := by field_simp
    rw [hTauZeroMulQDivQ] at hRenamed
    have hShiftedENondeg : Uniform2 (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.shearMatrix hEAux14 hIndepPairZ fun c => Equiv.addRight ((integerShift c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨hEApprox.1, by linarith [hEApprox.2]⟩
    have d₂ := h₂ E ⟨hEAux14, by linarith⟩
    have hcone : w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        partitionValue (w.A.res P) Z = w.cone2 P sc.n a E ⊞₂ partitionValue (w.A.res P) Z := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [← (w.core P).pushforward_partition_element hDataZ, ← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box]
      congr 1
      have := ZeroEstimates.Cone.layeredDigitSum_shift_absorbed (w.sys P h7) (fun c => ((integerShift c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.toBoundedStep
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) hEAux14 hIndepPairZ
      simpa only [one_smul] using this
    have hp : prob (fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := FiniteProbability.prob_nonneg (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        project2 ((P : ℕ) ^ sc.n) (lift2 (shift2 X (integerShift ∘ Z))) ω)
      have : prob (fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          prob (fun ω => E'' ω ≠ project2 ((P : ℕ) ^ sc.n) (lift2 (shift2 X (integerShift ∘ Z))) ω) +
            prob (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ project2 ((P : ℕ) ^ sc.n) (lift2 (shift2 X (integerShift ∘ Z))) ω) :=
        FiniteProbability.event_measure_le_add_of_imp_or (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [hEApprox.2]
    have hLogCardZModLeT : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hLogPLeLogY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) hPLeY
      have hNCastNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.depthBound2, mul_le_mul_of_nonneg_left hLogPLeLogY hNCastNonneg]
    have hLogCardZModNonneg : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (prob fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (prob fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_le_fano_const (FiniteProbability.loc_comp_binary hEApprox.1.1 hShiftedENondeg.1 (fun a b => a - b)) 0
    have hp0 := FiniteProbability.prob_nonneg (fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have hEntropyBound5 : Real.binEntropy (prob fun ω => E'' ω - (E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp hLogCardZModLeT hLogCardZModNonneg (by linarith)
    have hConeDistBound : dist (w.cone2 P sc.n a E'') (w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [(w.core P).isometry_shift_increment.dist_eq]
      refine le_trans (ZeroEstimates.Cone.dist_layeredDigitSum_le_entropy (w.sys P h7) J.toBoundedStep (ϱ := 1) (fun μ _ => J.le_one 0 μ) hEApprox.1 hShiftedENondeg) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [reduce_partitionElement P hDataZ]
    calc dist (w.A.restrictValue P (J.Y (shift2 X (integerShift ∘ Z))) ⊞₂ partitionValue (w.A.res P) Z) (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) Z)
        ≤ dist (w.A.restrictValue P (J.Y (shift2 X (integerShift ∘ Z))) ⊞₂ partitionValue (w.A.res P) Z) (w.cone2 P sc.n a E'' ⊞₂ partitionValue (w.A.res P) Z) +
          dist (w.cone2 P sc.n a E'' ⊞₂ partitionValue (w.A.res P) Z)
            (w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ partitionValue (w.A.res P) Z) +
          dist (w.cone2 P sc.n a (fun ω => E ω + ((integerShift (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ partitionValue (w.A.res P) Z)
            (w.A.restrictValue P (J.Y X) ⊞₂ partitionValue (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_) (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add hConeDistBound le_rfl
          · rw [hcone]
            refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * entropyScale (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have hF0 : (partitionValue w.A.toEquivariantModel Z).mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hDataZ)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSqrtGSq : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := pathApprox_partitionElement w hDataZ hsq he he1 (by rw [hSqrtGSq]; exact hH)
  rw [hSqrtGSq] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.dist_boxAdd_le_of_most_reductions sc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hMostPrimesDist
  linarith

end ZeroEstimates
