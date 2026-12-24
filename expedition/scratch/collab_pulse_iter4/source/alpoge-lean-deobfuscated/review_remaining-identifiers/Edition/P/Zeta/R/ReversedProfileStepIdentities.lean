/- Reading edition
Relates the first-variable coefficient at reflected points to reversed integer profiles,
identifies bounded steps of reweighted reversed profiles with level indicators, and shows
box sums are invariant under casting weights.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.G.GatheredPointApproximantComparison
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.ZeroEstimates.R.ReductionAtPrimeProperties

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ReflectedProfiles

theorem first_variable_coeff_reflect_eq_reversed {K s : ℕ} {ψ : ℕ → ℕ} {η β₀ t : ℝ} (hη : 0 < η)
    (hs : (s : ℝ) * η + β₀ ≤ K * η) (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    shiftedStepFunction η (fun j => (ψ j : ℝ)) s (((K : ℝ) - t) * η) = (reversedProfile K s ψ (⌈t⌉ - 1) : ℝ) := by
  have hCeilSubOneLt : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by
    have := Int.ceil_lt_add_one t
    push_cast
    linarith
  have htLeCeilSubOneAddOne : t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1 := by
    have := Int.le_ceil t
    push_cast
    linarith
  set k : ℤ := ⌈t⌉ - 1 with hk
  have hDivEtaEq : (((K : ℝ) - t) * η - s * η) / η = (K : ℝ) - t - s := by
    rw [← sub_mul, mul_div_cancel_right₀ _ hη.ne']
  unfold shiftedStepFunction reversedProfile
  split_ifs with h1 h2 h2
  · rw [hDivEtaEq]
    have hm0 : 0 ≤ (K : ℤ) - 1 - s - k := by omega
    have hToNatCastEq : ((((K : ℤ) - 1 - s - k).toNat : ℕ) : ℝ) = (K : ℝ) - 1 - s - k := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
      push_cast
      ring
    have hfl : ⌊(K : ℝ) - t - s⌋₊ = ((K : ℤ) - 1 - s - k).toNat := by
      have hIndexDiffNonneg : (0 : ℝ) ≤ (K : ℝ) - 1 - s - k := by
        have := (Int.cast_le (R := ℝ)).mpr hm0
        push_cast at this
        linarith
      rw [Nat.floor_eq_iff (by linarith)]
      rw [hToNatCastEq]
      constructor <;> linarith
    rw [hfl]
  · have htLeKSubS : t ≤ (K : ℝ) - s := by
      have := (mul_le_mul_iff_of_pos_right hη).mp (by linarith [h1] : (s : ℝ) * η ≤ ((K : ℝ) - t) * η)
      linarith
    have hKLt : (k : ℝ) < (K : ℝ) - s := by linarith
    have hScaleAux15 : k < (K : ℤ) - s := by exact_mod_cast hKLt
    have hkNeg : k < 0 := by omega
    have hkLeNegOne : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have hpos : 0 ≤ (K : ℝ) - t - s := by linarith
    have hψ : ψ ⌊(((K : ℝ) - t) * η - s * η) / η⌋₊ = 0 := by
      apply hz
      rw [hDivEtaEq]
      have hlt := Nat.lt_floor_add_one ((K : ℝ) - t - s)
      have : ((K : ℝ) - s) * η < ((⌊(K : ℝ) - t - s⌋₊ : ℝ) + 1) * η :=
        (mul_lt_mul_iff_of_pos_right hη).mpr (by linarith)
      nlinarith
    simp [hψ]
  · exfalso
    apply h1
    have hScaleAux15 : k + 1 ≤ (K : ℤ) - s := by omega
    have hKLt : (k : ℝ) + 1 ≤ (K : ℝ) - s := by exact_mod_cast hScaleAux15
    nlinarith
  · simp

theorem toBoundedStep_reversed_eq_indicator {K s : ℕ} {ψ : ℕ → ℕ} {h η x β₀ : ℝ} (hh : 0 < h) (hx : 0 < x) (hη : 0 < η)
    (hK : (K : ℝ) * η = Real.log x) (hs : (s : ℝ) * η + β₀ ≤ Real.log x)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile K s ψ)) h η = levelIndicator2 (h * x) (shiftedStepFunction η (fun j => (ψ j : ℝ)) s) := by
  funext j μ
  unfold WeightSystem.toBoundedStep levelIndicator2 WeightSystem.indicatorBelow
  by_cases hμ : 0 < μ
  · have hu : Real.log (h * x / μ) = ((K : ℝ) - Real.log (μ / h) / η) * η := by
      have e : h * x / μ = x / (μ / h) := by field_simp
      rw [e, Real.log_div hx.ne' (div_pos hμ hh).ne', sub_mul, hK, div_mul_cancel₀ _ hη.ne']
    rw [hu, first_variable_coeff_reflect_eq_reversed hη (by rw [hK]; exact hs) hz]
    simp only [hμ, true_and, if_true, Nat.cast_lt]
  · simp [hμ]

theorem box_sum_cast_eq {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q]
    {a b : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (e : a = b) (J : w.VanishingWeightsFamily sc q a) (X : SampleDomain → ResidueVector w.D q) :
    w.sumVanishingWeights (e ▸ J : w.VanishingWeightsFamily sc q b) X = w.sumVanishingWeights J X := by
  subst e
  rfl

theorem nondegenerate_coord_family {N D : Type} [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q]
    (X : N → SampleDomain → ResidueVector D q) (hX : Uniform2 fun o ν => X ν o) (ν : N) : Uniform2 (X ν) := by
  have h₁ := ZetaTheory.TransferCertificate.nondegenerate_comp_balanced
    (ZetaTheory.TransferCertificate.uniform_fibers_equiv (Equiv.piSplitAt ν (fun _ => ResidueVector D q))) _ hX
  exact ZetaTheory.TransferCertificate.nondegenerate_comp_balanced ZetaTheory.TransferCertificate.fst_isBalanced _ h₁

theorem reflected_profile_assembly (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    haveI := Support2.qNeZero
    ∀ X : Fin Support2.N → SampleDomain → ResidueVector Support2.w.D Support2.q, Uniform2 (fun o ν => X ν o) → ∀ ν : Fin Support2.N,
      dist (Support2.w.sumVanishingWeights (Support2.J ν) (X ν)) (R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S (.inl ν))) Support2.q (X ν)) ≤
        R.sc'.e * R.sc'.T ^ 2 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF bound5 hc windowProfileFamily2 upperExponent c B
  refine ⟨max x₁ 3, fun Support2 R hx => ?_⟩
  haveI := Support2.qNeZero
  intro X hX ν
  obtain ⟨-, -, -, hRAux, hRSpec, -⟩ := hx₁ Support2 R (le_trans (le_max_left _ _) hx)
  have hx3 : 3 ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < Support2.x := by linarith
  have hScaleTBound := Support2.sc.hundred_le_T
  have hc1 : 1 ≤ c := le_trans R.hOneLeCH R.hCHLeC
  have hOneLeTPow : 1 ≤ Support2.sc.T ^ c := one_le_pow₀ (by linarith)
  have hOneLeH : 1 ≤ Support2.h := le_trans hOneLeTPow Support2.hSieve2.hPowLeH
  have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hTauMapEq : (fun τ' => WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile Support2.K (Support2.start ν) (Support2.ψ ν τ'))) Support2.h Support2.η) =
      indicatorProfile2 Support2.a₀ (R.S (.inl ν)) := by
    funext τ
    exact toBoundedStep_reversed_eq_indicator (by linarith) hx0 hη Support2.primeField (Support2.hStartLe ν) (fun j hj => Support2.ψ_zero ν τ j hj)
  have hOneLeLogX : 1 ≤ Real.log Support2.x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hm : Support2.sc.n ≤ Support2.exponentBound := by
    rw [Support2.hSieve2.n_eq]
    unfold ZeroDensityData.exponentBound
    exact Nat.ceil_mono (le_mul_of_one_le_right hx0.le (one_le_pow₀ hOneLeLogX))
  have hd : (Fintype.card Support2.w.D : ℝ) ≤ Support2.sc.τ * R.sc'.lo := by
    rw [R.hLoPrimeEq]
    have hD := Support2.w.card_index_le_scale
    have hD1 : (1 : ℝ) ≤ Fintype.card Support2.w.D := by exact_mod_cast Support2.w.card_slotIndex
    have hDLeDPowTen : Support2.w.supportedSet ≤ Support2.w.supportedSet ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    have hLogXLeSubOne := Real.log_le_sub_one_of_pos hx0
    have hxLeT : Support2.x ≤ Support2.sc.T :=
      le_trans (le_self_pow₀ (by linarith) (by omega)) Support2.hSieve2.hundred_le_T
    have hOneLeHT : 1 ≤ Support2.h * Support2.sc.T := by nlinarith
    have hlo : Support2.h * Support2.sc.T ≤ Support2.sc.lo :=
      le_trans (le_self_pow₀ hOneLeHT (by omega)) Support2.hSieve2.lamLower
    have hτ := Support2.hSieve2.hTauBound4
    have hHundredTSqLeTauLo : 100 * Support2.sc.T ^ 2 ≤ Support2.sc.τ * Support2.sc.lo := by
      have e : 100 * Support2.sc.T ^ 2 = 100 * Support2.sc.T * Support2.h⁻¹ * (Support2.h * Support2.sc.T) := by
        field_simp
      rw [e]
      exact mul_le_mul hτ hlo (by linarith) Support2.sc.tauPos.le
    nlinarith [Support2.hSieve2.scale_le_S]
  have key := ZetaTheory.RealizationSystem.dist_approximant_gather_le R.ℛ (scales2 := Support2.sc) R.hOmegaPrimeEq.symm R.hLoPrimeEq.symm R.Y'_eq.symm hm R.power_bound hd
    (hTauMapEq ▸ Support2.J ν : Support2.w.VanishingWeightsFamily Support2.sc Support2.q (indicatorProfile2 Support2.a₀ (R.S (.inl ν)))) (by have := R.hFourLeExponent; omega)
    (hRAux (.inl ν)) hRSpec (nondegenerate_coord_family X hX ν)
  rwa [box_sum_cast_eq] at key

end ReflectedProfiles

end ZetaTheory
