/- Reading edition
Pairs residues with digit quotients and bounds the resulting mixture's norm, its local
pairing from below by logarithms of moduli, and from above via scaling and centered
pairings.
-/

module
public import P.AuxiliaryBounds.W.WeightedGramBoundsForModularDigits
public import P.AuxiliaryBounds.R.RationalPathApproximationBounds
public import P.AuxiliaryBounds.C.ConePairingUpperBound
public import P.AuxiliaryBounds.C.CenteredPartitionsAndIndependentGram

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

def residueQuotientPair {q : ℕ} (P Ω v : ℕ) (X : SampleDomain → ZMod q) : SampleDomain → ZMod P × ZMod v :=
  pair2 (project2 P (lift2 X)) (digitQuotient Ω v X)

variable (w : Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

theorem dist_mixture_sq_le (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, SampleDomain → ZMod (q α)}
    (hX : Uniform2 fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) {radius7 z : ℝ} (hs : ∀ α, (s α : ℝ) ≤ radius7)
    (hz : ∀ α, Real.log (q α) ≤ z) :
    dist ((w.A.pl P).nu2 (mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) s)) ImportedChain.o ^ 2 ≤
      radius7 ^ 2 * Fintype.card σ * z := by
  have hI : mutuallyIndep fun α => residueQuotientPair P (Ω α) (v α) (X α) := mutuallyIndep_residue_digit_pairs (P : ℕ) hX
  have hXNondeg7 : ∀ α, Uniform2 (X α) := (nondegenerate_family_iff.1 hX).1
  rw [(w.A.pl P).dist_center_origin, center_eq_self_of_firstMoment_zero (firstMoment_mixRows (A := w.A) hI.1 s), ← inner_self,
    gram_mixed_rows w.A.toEquivariantModel ⟨2, by norm_num, by norm_num⟩ hI hI.1]
  have hH : ∀ α, H (residueQuotientPair P (Ω α) (v α) (X α)) ≤ z := by
    intro α
    have h1 : H (residueQuotientPair P (Ω α) (v α) (X α)) ≤ H (X α) :=
      entropy_le_of_measurable (hXNondeg7 α).1 (fun ω ω' h => by simp [residueQuotientPair, pair2, project2, lift2, digitQuotient, h])
    have h2 : H (X α) ≤ Real.log (q α) := by
      have h3 := entropy_le_log_card (hXNondeg7 α).1
      rwa [ZMod.card] at h3
    exact h1.trans (h2.trans (hz α))
  calc ∑ α, (s α : ℝ) * s α * H (residueQuotientPair P (Ω α) (v α) (X α)) ≤ ∑ _α : σ, radius7 ^ 2 * z := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hs0 : (0 : ℝ) ≤ s α := (s α).2
        have hPartitionAux := entropy_nonneg (residueQuotientPair P (Ω α) (v α) (X α))
        have hss : (s α : ℝ) * s α ≤ radius7 ^ 2 := by nlinarith [hs α]
        calc (s α : ℝ) * s α * H (residueQuotientPair P (Ω α) (v α) (X α))
            ≤ radius7 ^ 2 * H (residueQuotientPair P (Ω α) (v α) (X α)) := mul_le_mul_of_nonneg_right hss hPartitionAux
          _ ≤ radius7 ^ 2 * z := mul_le_mul_of_nonneg_left (hH α) (sq_nonneg _)
    _ = radius7 ^ 2 * Fintype.card σ * z := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem mul_sum_log_le_b (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, SampleDomain → ZMod (q α)}
    (hX : Uniform2 fun ω α => X α ω) (P : Nat.Primes) (s : σ → ℝ≥0) (r : ℝ≥0) :
    r * ∑ α, (s α : ℝ) * Real.log (v α) ≤
      (w.A.pl P).b (r • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω))
        ((w.A.pl P).nu2 (mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) s)) := by
  have hI : mutuallyIndep fun α => residueQuotientPair P (Ω α) (v α) (X α) := mutuallyIndep_residue_digit_pairs (P : ℕ) hX
  have hXNondeg7 : ∀ α, Uniform2 (X α) := (nondegenerate_family_iff.1 hX).1
  have hMutIndep : mutuallyIndep fun α => digitQuotient (Ω α) (v α) (X α) :=
    mutuallyIndep_comp hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have hPartitionEq : partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω) =
      coneSum Finset.univ fun β => (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω β) (v β) (X β)) :=
    (mix_rows_one_eq_partition_element w.A.toEquivariantModel hMutIndep hMutIndep.1).symm
  have hPartitionComponentZero : (partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)).mean2 = 0 := by
    rw [← mix_rows_one_eq_partition_element w.A.toEquivariantModel hMutIndep hMutIndep.1]
    exact firstMoment_mixRows hMutIndep.1 1
  have hLogVLeGram : ∀ α, Real.log (v α) ≤ pairing2 (partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω))
      (partitionValue w.A.toEquivariantModel (residueQuotientPair P (Ω α) (v α) (X α))) := by
    intro α
    rw [hPartitionEq, inner_comm]
    refine le_trans ?_ (sum_inner_le_inner_finset_box_sum _ Finset.univ _)
    rw [Finset.sum_eq_single α]
    · rw [one_smul, gram_partitionElement_of_coarser (Z' := digitQuotient (Ω α) (v α) (X α)) (hI.1 α) (fun ω ω' h => congrArg Prod.snd h),
        entropy_eq_log_card_of_uniform (quotient_digit_nondegenerate (hq α) (hXNondeg7 α)), ZMod.card]
    · intro β _ hβ
      rw [one_smul, inner_comm]
      exact gram_partition_comp_indep_eq_zero w.A.toEquivariantModel hI hβ Prod.snd
    · intro h
      exact absurd (Finset.mem_univ α) h
  have hb := (w.A.pl P).busemann_smul_shift r 0 (partitionValue w.A.toEquivariantModel fun ω α => digitQuotient (Ω α) (v α) (X α) ω)
    ((w.A.pl P).nu2 (mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) s))
  rw [Filtration2.translate_zero] at hb
  rw [hb]
  refine mul_le_mul_of_nonneg_left ?_ r.2
  have hPartitionEstimate := ((w.A.pl P).inner_le_busemann (partitionValue w.A.toEquivariantModel fun ω α => digitQuotient (Ω α) (v α) (X α) ω)
    (mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) s)).1
  rw [center_eq_self_of_firstMoment_zero hPartitionComponentZero, center_eq_self_of_firstMoment_zero (firstMoment_mixRows (A := w.A) hI.1 s)] at hPartitionEstimate
  refine le_trans ?_ hPartitionEstimate
  unfold mixRows
  refine le_trans ?_ (sum_inner_le_inner_finset_box_sum _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  rw [inner_smul_right2]
  exact mul_le_mul_of_nonneg_left (hLogVLeGram α) (s α).2

theorem b_mixture_le_scaled {X : ∀ α, SampleDomain → ZMod (q α)} (P : Nat.Primes) (s t : σ → ℝ≥0) (radius7 : ℝ≥0)
    (hst : s = radius7 • t) (y : w.A.M.F) {K : ℝ}
    (hK : pairing2 (w.A.restrictValue P y).center2 (w.A.restrictValue P (mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) t)).center2
      ≤ K) :
    (w.A.pl P).b y ((w.A.pl P).nu2 (mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) s)) ≤
      radius7 * K + 2 * norm2 y.center2 := by
  have hs : mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) s =
      radius7 • mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) t := by
    rw [hst, mix_rows_smul]
  rw [hs]
  calc _ ≤ radius7 * pairing2 (w.A.restrictValue P y).center2
          (w.A.restrictValue P (mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) t)).center2 + 2 * norm2 y.center2 :=
        pairing_nu_smul_le (place_bound_by_centered_reduction w.A) P y _ radius7
    _ ≤ radius7 * K + 2 * norm2 y.center2 := by gcongr

theorem b_mixture_combined_bound (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, Uniform2 X → (S α X).mean2 = 0) {X : ∀ α, SampleDomain → ZMod (q α)} (hX : Uniform2 fun ω α => X α ω)
    (P : Nat.Primes) (s t : σ → ℝ≥0) (radius7 : ℝ≥0) (hst : s = radius7 • t) (ht : ∀ α, t α ≤ 1) (r : ℕ) (hr : 1 ≤ r)
    {T τ σ₀ κ₁ κ₂ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (hTauLe18 : τ ≤ 1 / 4) (hnorm : ∀ α, norm2 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : SampleDomain → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (shift2 (X α) (κ ∘ Z)) ⊞₂ partitionValue w.A.toEquivariantModel Z) (S α (X α) ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : SampleDomain → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel Z))
    (hRemainderLe : ∀ α, pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) ≤ κ₂) :
    (w.A.pl P).b (coneSum Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω))
        ((w.A.pl P).nu2 (mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) s)) ≤
      ∑ α, (s α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        radius7 * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * entropyScale (2 * τ) T))) +
        2 * norm2 (coneSum Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)).center2 := by
  have hXNondeg7 : ∀ α, Uniform2 (X α) := (nondegenerate_family_iff.1 hX).1
  have hI : mutuallyIndep fun α => residueQuotientPair P (Ω α) (v α) (X α) := mutuallyIndep_residue_digit_pairs (P : ℕ) hX
  have hMutIndep : mutuallyIndep fun α => digitQuotient (Ω α) (v α) (X α) :=
    mutuallyIndep_comp hI (fun α (p : ZMod (P : ℕ) × ZMod (v α)) => p.2)
  have hcap := weighted_modular_digit_gram_bound w hq S hS hS0 hX P t ht (2 * r) (by omega) hT hτ hTauLe18 hnorm hshift hpos hRemainderLe
  have hy0 : (coneSum Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)).mean2 = 0 := by
    rw [Filtration2.degree_box, ZeroEstimates.firstMoment_finsetBoxSum, Filtration2.degree_smul, ← mix_rows_one_eq_partition_element w.A.toEquivariantModel hMutIndep hMutIndep.1,
      firstMoment_mixRows hMutIndep.1 1, Finset.sum_eq_zero fun α _ => hS0 α (X α) (hXNondeg7 α)]
    simp
  have hK := b_mixture_le_scaled w (X := X) P s t radius7 hst
    (coneSum Finset.univ (fun α => S α (X α)) ⊞₂
      ((2 * r : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω))
    (K := ∑ α, (t α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * entropyScale (2 * τ) T))) (by
      rw [← AuxiliaryTheory.PrimeCoordinates.Lift.reduce_centered, ← AuxiliaryTheory.PrimeCoordinates.Lift.reduce_centered, center_eq_self_of_firstMoment_zero hy0, center_eq_self_of_firstMoment_zero (firstMoment_mixRows (A := w.A) hI.1 t),
        reduceFiltration_mixRows_prime w P hI hI.1 t]
      exact hcap)
  refine hK.trans (le_of_eq ?_)
  have hs' : ∀ α, (s α : ℝ) = radius7 * t α := fun α => by rw [hst]; simp [Pi.smul_apply, smul_eq_mul]
  simp only [hs']
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]

end ZeroEstimates
