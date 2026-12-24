/- Reading edition
Bounds weighted partition sums of digit and residue pairs by √(card·T), proves a rename
invariant entropy bound, a mixing decomposition identity, and the exact squared norm of
the full mix.
-/

module
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.D.DigitQuotientCoordinate
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.AuxiliaryBounds.I.IndependentCenteredBoxSums
public import P.AuxiliaryBounds.M.MixedRowSumsAndSquaredDistance
public import P.ZeroEstimates.O.OrthogonalBoxSumsUnderReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.CoordinatePartitionSums
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates

variable {K : Type} [Field K] (W : EquivariantModel K) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]

theorem norm_mixed_sum_le (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, SampleDomain → ZMod (q α)} (hX : Uniform2 fun ω α => X α ω)
    (P : Nat.Primes) (weights8 : σ → ℝ≥0) (hsi : ∀ α, weights8 α ≤ 1) {T : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) :
    norm2 (coneSum Finset.univ fun α => weights8 α • partitionValue W (pair2 (project2 (P : ℕ) (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α)))) ≤
      √((Fintype.card σ : ℝ) * T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hI := mutuallyIndep_residue_digit_pairs (Ω := Ω) (v := v) (P : ℕ) hX
  have hBoxSumEq : (coneSum Finset.univ fun α => weights8 α • partitionValue W (pair2 (project2 (P : ℕ) (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α)))) =
      mixRows W (fun α => pair2 (project2 (P : ℕ) (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α))) weights8 := rfl
  have hsq : norm2 (mixRows W (fun α => pair2 (project2 (P : ℕ) (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α))) weights8) ^ 2 ≤
      (Fintype.card σ : ℝ) * T := by
    rw [← inner_self, gram_mixed_rows W hK hI hI.1]
    rw [show (Fintype.card σ : ℝ) * T = ∑ _α : σ, T by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have hOmegaLe : v α ≤ q α := by
      rw [hq α]
      have : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero this)
    have hH : H (pair2 (project2 (P : ℕ) (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α))) ≤ T := by
      refine (entropy_le_log_card (hI.1 α)).trans (le_trans ?_ (hT α))
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have : (v α : ℝ) ≤ q α := by exact_mod_cast hOmegaLe
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    have hTNonneg : 0 ≤ T := by
      refine le_trans (Real.log_nonneg ?_) (hT α)
      have := NeZero.pos (q α); have := P.2.pos
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hs0 : (0 : ℝ) ≤ weights8 α := (weights8 α).2
    have hs1 : (weights8 α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have : (weights8 α : ℝ) * weights8 α ≤ 1 := by nlinarith
    nlinarith
  rw [hBoxSumEq]
  exact Real.le_sqrt_of_sq_le hsq

theorem dist_mixed_rows_le (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, SampleDomain → ZMod (q α)} (P : Nat.Primes) {n : ℕ}
    {colors : SampleDomain → Fin n → σ → ZMod (P : ℕ)} (hNondeg21 : Uniform2 (pair2 (fun ω α => X α ω) colors)) (weights8 : σ → ℝ≥0)
    (hsi : ∀ α, weights8 α ≤ 1) {T τ : ℝ} (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ)
    (hTauLe18 : τ ≤ 1 / 4) (k : Fin n) (g : ↥RenamingGroup)
    (hg : (∀ α, rename2 g (X α) = shift2 (X α) fun ω => ((colors ω k α).val : ℤ)) ∧ rename2 g colors = colors) :
    dist (g • coneSum Finset.univ fun α => weights8 α • partitionValue W (pair2 (project2 (P : ℕ) (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α))))
      (coneSum Finset.univ fun α => weights8 α • partitionValue W (pair2 (shiftedResiduesAndDigits (P : ℕ) n Ω v X colors (.inl (k, α)))
        (shiftedResiduesAndDigits (P : ℕ) n Ω v X colors (.inr α)))) ≤ √(Fintype.card σ : ℝ) * (2 * entropyScale (2 * τ) T) := by
  have hP : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  classical
  obtain ⟨hNondeg3, hWNondeg, hXWIndep⟩ := nondegenerate_pair_iff.mp hNondeg21
  obtain ⟨hXStep, hXI⟩ := nondegenerate_family_iff.mp hNondeg3
  set shifted : σ → SampleDomain → ℤ := fun α ω => ((colors ω k α).val : ℤ) with hLevelEq2
  set Z : ∀ α, SampleDomain → ZMod (P : ℕ) × ZMod (v α) := fun α => pair2 (project2 (P : ℕ) (lift2 (shift2 (X α) (shifted α))))
    (digitQuotient (Ω α) (v α) (shift2 (X α) (shifted α))) with hDataZ
  set Z' : ∀ α, SampleDomain → ZMod (P : ℕ) × ZMod (v α) := fun α => pair2 (shiftedResiduesAndDigits (P : ℕ) n Ω v X colors (.inl (k, α)))
    (shiftedResiduesAndDigits (P : ℕ) n Ω v X colors (.inr α)) with hZ'
  have hPairApplied := mutuallyIndep_coordinate_noise_pairs hNondeg21
  have hMutIndep : mutuallyIndep fun α => pair2 (Z α) (Z' α) := by
    refine mutuallyIndep.of_determinedBy hPairApplied fun α => ?_
    intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : colors ω k α = colors ω' k α := congrFun h2 k
    simp only [hDataZ, hZ', hLevelEq2, pair2, shiftedResiduesAndDigits, shift2, project2, lift2, digitQuotient, h1, h3]
  have hL : ∀ α, Loc (Z α) := fun α => (hMutIndep.1 α).comp Prod.fst
  have hL' : ∀ α, Loc (Z' α) := fun α => (hMutIndep.1 α).comp Prod.snd
  have hActionEq : g • (coneSum Finset.univ fun α => weights8 α • partitionValue W (pair2 (project2 (P : ℕ) (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α)))) =
      mixRows W Z weights8 := by
    rw [smul_finset_box_sum]
    unfold mixRows
    refine congrArg _ (funext fun α => ?_)
    rw [smul_comm, smul_partitionElement g ((mutuallyIndep_residue_digit_pairs (Ω := Ω) (v := v) (P : ℕ) hNondeg3).1 α)]
    congr 2
    show pair2 (project2 (P : ℕ) (lift2 (rename2 g (X α)))) (digitQuotient (Ω α) (v α) (rename2 g (X α))) = _
    rw [hg.1 α]
  rw [hActionEq]
  have hd := dist_sq_mixRows_le_sum W hK hMutIndep hL hL' weights8
  have hOmegaLe : ∀ α, (Ω α : ℝ) ≤ q α ∧ (0 : ℝ) < Ω α := fun α => by
    have hPos22 : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
    refine ⟨?_, by exact_mod_cast Nat.pos_of_ne_zero hPos22⟩
    rw [hq α]; push_cast
    have : (1 : ℝ) ≤ v α := by exact_mod_cast NeZero.one_le
    have : (0 : ℝ) ≤ Ω α := by positivity
    nlinarith
  have hper : ∀ α, dist (partitionValue W (Z α)) (partitionValue W (Z' α)) ≤ 2 * entropyScale (2 * τ) T := by
    intro α
    have hIndepShift : Indep (X α) (shifted α) :=
      Indep.mono hXWIndep (fun ω ω' h => congrFun h α) (fun ω ω' h => by simp only [hLevelEq2, h])
    have hB := shift_reduction_error_le (P := (P : ℕ)) (hXStep α) (shifted := shifted α)
      (fun ω => ⟨by positivity, by simp only [hLevelEq2]; exact_mod_cast (colors ω k α).val_lt⟩)
    have hC := prob_shift_quotient_ne_le (hq α) (hXStep α) hIndepShift (B := (P : ℕ))
      (fun ω => ⟨by positivity, by simp only [hLevelEq2]; exact_mod_cast (colors ω k α).val_lt⟩)
    have hpr : prob (fun ω => Z α ω ≠ Z' α ω) ≤ 2 * τ := by
      refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or fun ω h1 h2 h => ?_) (add_le_add hB hC) |>.trans ?_
      · apply h
        simp only [hDataZ, hZ', pair2, shiftedResiduesAndDigits, digitQuotient, Prod.mk.injEq]
        refine ⟨?_, not_not.mp h2⟩
        rw [not_not.mp h1]
        simp [hLevelEq2]
      · have h1 : (P : ℝ) / q α ≤ (P : ℝ) / Ω α :=
          div_le_div_of_nonneg_left (by positivity) (hOmegaLe α).2 (hOmegaLe α).1
        linarith [hτ α]
    have hLogCardLe : Real.log (Fintype.card (ZMod (P : ℕ) × ZMod (v α)) : ℝ) ≤ T := by
      refine le_trans ?_ (hT α)
      rw [Fintype.card_prod, ZMod.card, ZMod.card]
      have h0 : (0 : ℝ) < (P : ℕ) * v α := by
        have := NeZero.pos (v α); have := P.2.pos; positivity
      push_cast
      apply Real.log_le_log h0
      have hVLeQ : (v α : ℝ) ≤ q α := by
        rw [hq α]; push_cast
        have : (1 : ℝ) ≤ Ω α := by
          have := (hOmegaLe α).2
          have hPos22 : Ω α ≠ 0 := fun h => NeZero.ne (q α) (by rw [hq α, h, zero_mul])
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hPos22
        have : (0 : ℝ) ≤ v α := by positivity
        nlinarith
      have : (0 : ℝ) ≤ (P : ℕ) := by positivity
      nlinarith
    exact partition_dist_le_of_disagreement W (hL α) (hL' α) hpr (by linarith) hLogCardLe
  have hφ : 0 ≤ 2 * entropyScale (2 * τ) T := by unfold entropyScale; positivity
  have hsq : dist (mixRows W Z weights8) (mixRows W Z' weights8) ^ 2 ≤ (Fintype.card σ : ℝ) * (2 * entropyScale (2 * τ) T) ^ 2 := by
    refine hd.trans ?_
    rw [show (Fintype.card σ : ℝ) * (2 * entropyScale (2 * τ) T) ^ 2 = ∑ _α : σ, (2 * entropyScale (2 * τ) T) ^ 2 by simp]
    refine Finset.sum_le_sum fun α _ => ?_
    have hs0 : (0 : ℝ) ≤ weights8 α := (weights8 α).2
    have hs1 : (weights8 α : ℝ) ≤ 1 := by exact_mod_cast hsi α
    have hDistNonneg := dist_nonneg (x := partitionValue W (Z α)) (y := partitionValue W (Z' α))
    have h2 : dist (partitionValue W (Z α)) (partitionValue W (Z' α)) ^ 2 ≤ (2 * entropyScale (2 * τ) T) ^ 2 := pow_le_pow_left₀ hDistNonneg (hper α) 2
    have : (weights8 α : ℝ) ^ 2 ≤ 1 := by nlinarith
    have : (0 : ℝ) ≤ dist (partitionValue W (Z α)) (partitionValue W (Z' α)) ^ 2 := by positivity
    nlinarith
  show dist (mixRows W Z weights8) (mixRows W Z' weights8) ≤ _
  rw [← Real.sqrt_sq hφ, ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le hsq

theorem mix_rows_add_eq (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, SampleDomain → ZMod (q α)}
    {P n : ℕ} [NeZero P] {colors : SampleDomain → Fin n → σ → ZMod P} (hNondeg21 : Uniform2 (pair2 (fun ω α => X α ω) colors))
    (weights8 : σ → ℝ≥0) (hsi : ∀ α, weights8 α ≤ 1) :
    coneSum Finset.univ (fun k : Fin n => coneSum Finset.univ fun α => weights8 α • partitionValue W (pair2 (shiftedResiduesAndDigits P n Ω v X colors (.inl (k, α)))
        (shiftedResiduesAndDigits P n Ω v X colors (.inr α)))) ⊞₂
      mixRows W (shiftedResiduesAndDigits P n Ω v X colors) (Sum.elim (fun p => 1 - weights8 p.2) fun α => (n : ℝ≥0) * (1 - weights8 α)) =
      mixRows W (shiftedResiduesAndDigits P n Ω v X colors) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0)) := by
  classical
  obtain ⟨hI, -, -⟩ := shifted_digits_indep_nondegenerate hq hNondeg21
  have hL := hI.1
  have hTermEq : ∀ k α, weights8 α • partitionValue W (pair2 (shiftedResiduesAndDigits P n Ω v X colors (.inl (k, α))) (shiftedResiduesAndDigits P n Ω v X colors (.inr α))) =
      mixRows W (shiftedResiduesAndDigits P n Ω v X colors) (weights8 α • (Pi.single (.inl (k, α)) 1 + Pi.single (.inr α) 1)) := by
    intro k α
    rw [partition_pair_eq_mixRows W hI hL (by simp), mix_rows_smul]
  simp_rw [hTermEq, finsetBoxSum_mixRows_eq W hK hI hL, ← mix_rows_add W hK hI hL]
  congr 1
  funext i
  rcases i with ⟨k, α⟩ | α
  · simp [Finset.sum_apply, Pi.single_apply, ite_and, Finset.sum_ite_eq]
    exact add_tsub_cancel_of_le (hsi α)
  · simp [Finset.sum_apply, Pi.single_apply]
    rw [← mul_add, add_tsub_cancel_of_le (hsi α), mul_one]

theorem norm_sq_mix_rows_eq (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, SampleDomain → ZMod (q α)}
    {P n : ℕ} [NeZero P] {colors : SampleDomain → Fin n → σ → ZMod P} (hNondeg21 : Uniform2 (pair2 (fun ω α => X α ω) colors)) :
    norm2 (mixRows W (shiftedResiduesAndDigits P n Ω v X colors) (Sum.elim (fun _ => 1) fun _ => (n : ℝ≥0))) ^ 2 =
      ∑ α, ((n : ℝ) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α)) := by
  obtain ⟨hI, hu1, hu2⟩ := shifted_digits_indep_nondegenerate hq hNondeg21
  rw [← inner_self, gram_mixed_rows W hK hI hI.1, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : ∀ k, H (shiftedResiduesAndDigits P n Ω v X colors (.inl (k, α))) = Real.log P := fun k => by
    rw [(hu1 k α).H]; congr 1; exact_mod_cast ZMod.card P
  have h2 : H (shiftedResiduesAndDigits P n Ω v X colors (.inr α)) = Real.log (v α) := by
    rw [(hu2 α).H]; congr 1; exact_mod_cast ZMod.card (v α)
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2, NNReal.coe_one, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, NNReal.coe_natCast]
  ring

end ZeroEstimates.CoordinatePartitionSums
