/- Reading edition
Combines regularity, cardinality and modulus bounds with vanishing weights for shifted
indicator profiles to conclude an approximation property for the scaled profile family.
-/

module

public import P.Zeta.C.CombinedBoundToWeightedApprox
public import P.Zeta.S.StageShiftExtensionOfWeights
public import P.Zeta.C.ControlledConeApproximationSetup
import P.Zeta.D.DecreasingStageWeightProfiles
import P.Zeta.S.ShiftedIndicatorProfileProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.GridApproximation.SliceAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000

open Classical in
theorem hasApprox_of_vanishing_weights {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {S G : ℝ} (hreg : GrowthScale sc.ω S G) (hST : S ≤ sc.T)
    (hELe10 : sc.e ≤ S⁻¹ ^ 14) (hTauLe13 : sc.τ ≤ tau2 S) {N k M r : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (hAdmissible22 : UnitIntervalModel sc.ω sc.n k f β₀ h η)
    {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (hcard : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) * 26 ≤ S)
    {q : ℕ} [NeZero q] (hq : Real.log q ≤ S) (hEventually17 : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ q)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = ((N * k * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (sc' : InfiniteDepthScaling) (hEq15 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (hOneLeE4 : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ tau2 S) {R termVal errTerm : ℝ} (hR : R ≤ S ^ 7) (hε : 0 ≤ errTerm) (hε₁ : errTerm ≤ 1) (hTermBound8 : 0 ≤ termVal)
    (hDescentLe : termVal ≤ G)
    (hB : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * termVal) + S ^ 30 ≤ G)
    (he : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (errTerm + 1 / S) ≤ 1)
    (hAllAdmissible : ∀ J : ∀ α : Fin N × Fin k × Fin M, w.VanishingWeights sc' q (profile2 f h η α), w.CombinedApproxBound J R termVal errTerm)
    (hNonzero : Nonempty (∀ α : Fin N × Fin k × Fin M, w.VanishingWeights sc' q (profile2 f h η α))) :
    w.Has2 sc.ω S sc.n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • profileMonomialTable (n := k) f h η r ν.1 ν.2.1) (fun _ => q)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * termVal) + S ^ 30)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (errTerm + 1 / S) + 1 / S) := by
  classical
  have hKPos : 0 < k := hk
  have hS1 : (1 : ℝ) ≤ S := by have := hreg.1; linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hOneLeCardD : 1 ≤ Fintype.card D := Fintype.card_pos
  have hOneLeNKM : 1 ≤ N * k * M := Nat.mul_pos (Nat.mul_pos hN hk) hM
  have hX : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) ≤ S := by
    have h0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hCastLeSOfBound : ∀ m : ℕ, m ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) → (m : ℝ) ≤ S := by
    intro m hm
    have := (Nat.cast_le (α := ℝ)).mpr hm
    push_cast at this hcard ⊢
    linarith
  have hKMulSuccLeProduct : k * (r + 1) ≤ N * k * M * (r + 1) * Fintype.card D := by
    calc k * (r + 1) = 1 * k * 1 * (r + 1) * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
  have hIndexCardLeS : (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ≤ S := by
    apply hCastLeSOfBound
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) = N * k * M * 1 * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr <;> omega
      _ ≤ _ := by omega
  have hσ : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × D) : ℝ) ≤ S := by
    apply hCastLeSOfBound
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) * ((r + 1) * Fintype.card D) = N * k * M * (r + 1) * Fintype.card D := by ring
      _ ≤ _ := by omega
  have hrk : ((r + k : ℕ) : ℝ) ≤ S := by
    apply hCastLeSOfBound
    have h2 : 2 ≤ r + 1 := by omega
    have : r + k ≤ 26 * (k * (r + 1)) := by nlinarith
    omega
  have hNLogPLeS : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := by
    intro P hP
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpn : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have hPPowNLeQ : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by
      have h4 := hEventually17 P hP
      have hOneLeSTwentieth : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      nlinarith
    have hPPowNPos : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := by positivity
    calc (sc.n : ℝ) * Real.log P = Real.log (((P : ℕ) : ℝ) ^ sc.n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log hPPowNPos hPPowNLeQ
      _ ≤ S := hq
  have hExtendedSizeParams : SizeParams sc.ω S sc.n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × D => q) :=
    fun _ => ⟨hq, hEventually17⟩
  have hSizeParams : SizeParams sc.ω S sc.n (fun _ : Fin N × Fin k × Fin M => q) := fun _ => ⟨hq, hEventually17⟩
  have hGeneralTermLeOne : ∀ (g : ℤ → ℕ) (j : ℕ) (μ : ℝ), WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η j μ ≤ 1 := by
    intro g j μ
    unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
    split_ifs <;> simp
  have hIndexedTermLeOne : ∀ (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ), profile2 f h η β j μ ≤ 1 :=
    fun β j μ => hGeneralTermLeOne _ j μ
  have hCountLeK : ∀ (t : Fin N) (j : ℕ) (μ : ℝ), totalIndicatorProfile (n := k) f h η t j μ ≤ k := by
    intro t j μ
    unfold totalIndicatorProfile
    simp only [Finset.sum_apply]
    exact (Finset.sum_le_sum fun c _ => hGeneralTermLeOne _ j μ).trans (by simp)
  have hCoeffLeOne : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hOneLeNKM) (by norm_num)
  have hIndexedComponentBound : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ),
      ((c₀ • profileMonomialTable (n := k) f h η r β i) j μ : ℝ) ≤ S := by
    intro β i j μ
    have e : (c₀ • profileMonomialTable (n := k) f h η r β i) j μ =
        c₀ * (((r - (i : ℕ) : ℕ) : ℝ≥0) * profile2 f h η β j μ + totalIndicatorProfile (n := k) f h η β.1 j μ) := rfl
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) * profile2 f h η β j μ + totalIndicatorProfile (n := k) f h η β.1 j μ ≤
        ((r + k : ℕ) : ℝ≥0) := by
      have h3 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
      calc _ ≤ (r : ℝ≥0) * 1 + k := add_le_add (mul_le_mul' h3 (hIndexedTermLeOne β j μ)) (hCountLeK β.1 j μ)
        _ = ((r + k : ℕ) : ℝ≥0) := by push_cast; ring
    rw [e, NNReal.coe_mul]
    have h4 : (((r - (i : ℕ) : ℕ) : ℝ≥0) * profile2 f h η β j μ + totalIndicatorProfile (n := k) f h η β.1 j μ : ℝ≥0) ≤
        ((r + k : ℕ) : ℝ) := by exact_mod_cast h1
    calc (c₀ : ℝ) * _ ≤ 1 * ((r + k : ℕ) : ℝ) :=
          mul_le_mul hCoeffLeOne h4 (NNReal.coe_nonneg _) zero_le_one
      _ ≤ S := by linarith
  have hScaledFamily : HasUniformProfileBounds sc.ω S sc.n (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => c₀ • profile2 f h η α) := by
    refine ⟨fun P _ => ⟨fun α => RenamingEquivariance.is_decreasing_profile_smul (RenamingEquivariance.shifted_indicator_decreasing hAdmissible22 α) c₀,
      fun α m μ => ?_⟩, hIndexCardLeS, hNLogPLeS⟩
    have e : ((c₀ • profile2 f h η α) m μ : ℝ) = c₀ * profile2 f h η α m μ := rfl
    have h1 : (profile2 f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast hIndexedTermLeOne α m μ
    rw [e]
    nlinarith [NNReal.coe_nonneg (profile2 f h η α m μ), NNReal.coe_nonneg c₀]
  have hSizeCondition : HasUniformProfileBounds sc.ω S sc.n
      (fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • profileMonomialTable (n := k) f h η r ν.1 ν.2.1) :=
    ⟨fun P _ => ⟨fun ν => RenamingEquivariance.is_decreasing_profile_smul (RenamingEquivariance.linear_stage_weights_decreasing
      (RenamingEquivariance.shifted_indicator_decreasing hAdmissible22 ν.1) (RenamingEquivariance.total_indicator_decreasing hAdmissible22 ν.1.1) ν.2.1) c₀,
      fun ν m μ => hIndexedComponentBound ν.1 ν.2.1 m μ⟩, hσ, hNLogPLeS⟩
  obtain ⟨J⟩ := hNonzero
  haveI : Nonempty (Fin N × Fin k × Fin M) := ⟨(⟨0, hN⟩, ⟨0, hk⟩, ⟨0, hM⟩)⟩
  have hCoeffEqCardRpow : (c₀ : ℝ) = (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hc₀, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      mul_assoc]
  have hst' : HasUniformProfileBounds sc'.ω S sc'.n
      (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => profile2 f h η α) := by
    rw [hEq15, hn']
    refine ⟨fun P _ => ⟨fun α => RenamingEquivariance.shifted_indicator_decreasing hAdmissible22 α, fun α m μ => ?_⟩, hIndexCardLeS, hNLogPLeS⟩
    have : (profile2 f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast hIndexedTermLeOne α m μ
    linarith
  have hSizeParamsNewScale : SizeParams sc'.ω S sc'.n (fun _ : Fin N × Fin k × Fin M => q) := by rw [hEq15, hn']; exact hSizeParams
  have hRegNewScale : GrowthScale sc'.ω S G := by rw [hEq15]; exact hreg
  have Hp := weightedApprox_of_combined_bound (w := w) (sc := sc') hRegNewScale hT' hOneLeE4 hτ' hSizeParamsNewScale hst' J hR hDescentLe hε hε₁ (hAllAdmissible J) hCoeffEqCardRpow
  rw [hEq15, hn'] at Hp
  set s : Finset (Σ _ : Fin (r + 1) × D, ℕ) :=
    Finset.univ.sigma fun x : Fin (r + 1) × D => Finset.range (r - (x.1 : ℕ) + k) with hsDef2
  set emb : (Σ _ : Fin (r + 1) × D, ℕ) → (Fin N × Fin k × Fin M) ↪ (Fin N × Fin k × Fin M) × Fin (r + 1) × D :=
    fun x => ⟨stageFactor x.1.1 x.1.2 x.2 hKPos, stage_factor_injective x.1.1 x.1.2 x.2 hKPos⟩ with hEmbedding
  have hG : ∑ i ∈ Finset.range (r + 1), (r - i) = r * (r + 1) / 2 := by
    have h1 := Finset.sum_range_reflect (fun j => j) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  have hCardS2 : s.card = Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) := by
    rw [hsDef2, Finset.card_sigma]
    simp only [Finset.card_range]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r - i + k) (r + 1), Finset.sum_add_distrib, hG]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsN : s.card ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
    rw [hCardS2]
    have h1 : r * (r + 1) / 2 ≤ 25 * k * (r + 1) :=
      Nat.div_le_of_le_mul (by rw [hr]; nlinarith)
    have h2 : r * (r + 1) / 2 + (r + 1) * k ≤ 26 * (k * (r + 1)) := by nlinarith
    calc Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) ≤ Fintype.card D * (26 * (k * (r + 1))) :=
          Nat.mul_le_mul_left _ h2
      _ = 26 * (k * (r + 1) * Fintype.card D) := by ring
      _ ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
          have h3 : k * (r + 1) * Fintype.card D ≤ N * k * M * (r + 1) * Fintype.card D := by
            calc k * (r + 1) * Fintype.card D = 1 * k * 1 * (r + 1) * Fintype.card D := by ring
              _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
          omega
  have hs : (s.card : ℝ) ≤ S := hCastLeSOfBound _ hsN
  have hcs : (s.card : ℝ) = ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by rw [hCardS2]
  have hc1 : (1 : ℝ) ≤ ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by
    have : 0 < (r + 1) * k := Nat.mul_pos (Nat.succ_pos r) hk
    exact_mod_cast Nat.mul_pos hOneLeCardD (Nat.lt_of_lt_of_le this (Nat.le_add_left _ _))
  have hBs : (s.card : ℝ) * (c₀ * termVal) ≤ G := by
    rw [hcs]; linarith [pow_nonneg hS0 30]
  have hS' : (0 : ℝ) ≤ 1 / S := by positivity
  have hErrAddInvSLeOne : errTerm + 1 / S ≤ 1 := by
    have h0 : (0 : ℝ) ≤ errTerm + 1 / S := by linarith
    have := mul_le_mul_of_nonneg_right hc1 h0
    linarith
  have key : (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • profile2 f h η α) 0) =
      fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • profileMonomialTable (n := k) f h η r ν.1 ν.2.1 := by
    funext P ν
    have hx : ∀ (y : Fin (r + 1) × D) (c : ℕ),
        Function.extend (stageFactor y.1 y.2 c hKPos) (fun α => c₀ • profile2 f h η α) 0 ν =
          c₀ • Function.extend (stageFactor y.1 y.2 c hKPos) (profile2 f h η) 0 ν := by
      intro y c
      simp only [Function.extend_def]
      split_ifs <;> simp
    rw [Finset.sum_apply, hsDef2, Finset.sum_sigma]
    simp only [hEmbedding, Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => hx y c]
    have hy : ∀ y : Fin (r + 1) × D, ∑ c ∈ Finset.range (r - (y.1 : ℕ) + k),
        c₀ • Function.extend (stageFactor y.1 y.2 c hKPos) (profile2 f h η) 0 ν =
          c₀ • (if ν.2 = (y.1, y.2) then profileMonomialTable (n := k) f h η r ν.1 y.1 else 0) := by
      intro y
      rw [← Finset.smul_sum, sum_extend_stage_factor_eq_ite]
    rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.smul_sum]
    congr 1
    simp only [Prod.mk.eta]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hsum : HasUniformProfileBounds sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • profile2 f h η α) 0) :=
    by rw [key]; exact hSizeCondition
  have hExtendedSum : w.Has2 sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • profile2 f h η α) 0)
      (fun _ => q) (s.card * (c₀ * termVal) + S ^ 30) (s.card * (errTerm + 1 / S) + 1 / S) :=
    ZetaTheory.GridApproximation.Has2.sum_extend_embeddings (q₀ := fun _ => q) (q := fun _ => q) hreg s hs emb (fun _ _ _ => rfl) hExtendedSizeParams hScaledFamily
      hsum hBs hErrAddInvSLeOne Hp
  rw [← hcs]
  rw [key] at hExtendedSum
  exact hExtendedSum

end ZetaTheory.GridApproximation.SliceAssembly
