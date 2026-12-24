/- Reading edition
States that for a primitive integral generator with distinct conjugates, a positive
constant gives uniform approximation of tilted profile cone points across compatible base
data and parameters.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup
public import P.Zeta.I.IntegralCoordinateClosenessCalculus
public import P.Zeta.S.SignedDigitResidueApproximation
public import P.Zeta.I.IndependentLocalEncodings
public import P.Zeta.U.UniformApproxFromWeightedApprox
public import P.Zeta.D.DigitJoinAndBasisLifting
public import P.Zeta.C.ConjugateDifferencesAreUnits
public import P.Zeta.B.BinomialMatrixInversionAndLiftProbability
public import P.Zeta.B.BinomialShiftInvariance
public import P.Zeta.A.AdmissibleTiltedWeightProperties
public import P.ZeroEstimates.S.ShiftChainRationalApproximationLift
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.G.GaloisIntegerLiftBounds
public import P.ZeroEstimates.W.WeightedApproximationTransport
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.Zeta.S.SignedDigitTopNormBound
public import P.Zeta.I.IntegralCoordinatePerturbation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem exists_uniform_primitive_element_bound (w₀ : Setup2 L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Setup2 L, w.toLocalExpansionData = w₀.toLocalExpansionData →
    ∀ {ω : PrimeWeights2} {S G : ℝ}, w.GrowthScale ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, UnitIntervalModel ω n k f β₀ h η →
    ∀ {q₁ q₂ m : ℕ} [NeZero q₁] [NeZero q₂], q₂ = q₁ * m → C ^ r * S ^ 30 ≤ m → PrimePowersSmallRelativeToModulus ω S n q₁ →
    w.SizeParams ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₁) →
    w.SizeParams ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    HasUniformProfileBounds ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • tiltedProfileWeights (n := k) f h η r h ν.1.1 ν.1.2) →
    ∀ {R B e δ : ℝ}, R ≤ S ^ 6 → B + S ^ 40 ≤ G → 0 ≤ e → e ≤ 1 → δ ≤ S⁻¹ ^ 10 →
    ∀ τ : L ≃ₐ[ℚ] L,
    ControlledApprox w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • tiltedProfileWeights (n := k) f h η r h β i) (fun P _ => w.evalOrZero P n (τ • ϖ)) R B e δ →
    HasUniformApprox w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • tiltedProfileWeights (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁) (B + S ^ 40) (e + 1 / S) := by
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨C₁, hC₁, hfr⟩ := DigitLifting.exists_uniform_realization w₀ ϖ
  obtain ⟨C₂, hC₂, hCTwoSpec⟩ := DigitLifting.conj_diff_isUnit_of_large_prime ϖ hconj
  refine ⟨max (max C₁ C₂) 8, by positivity, ?_⟩
  intro w hw ω S G hreg hTrans n N k M r f h η c₀ hc₀ hCZeroLeOne hcard hRAux β₀ hJoin q₁ q₂ m _ _ hq hm hPowLe hSystem hSizeBounds2
    hst R B e δ hR hGLarge2 he0 he1 hδ τ hControlledApprox
  subst hq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have hInvSNonneg : (0 : ℝ) ≤ S⁻¹ := by positivity
  have hInvSPowAntitone : ∀ a b : ℕ, a ≤ b → S⁻¹ ^ b ≤ S⁻¹ ^ a := fun a b hab =>
    pow_le_pow_of_le_one hInvSNonneg (by linarith) hab
  have hSMulInvSPowSucc : ∀ a : ℕ, S * S⁻¹ ^ (a + 1) = S⁻¹ ^ a := fun a => by
    rw [pow_succ, mul_comm (S⁻¹ ^ a), ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hω : w.Support2 ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.card_le_pow_two_of_fixed_squares
  have hOneLeAutCard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hIndexAutCardLeS : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have e1 : Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) =
        Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod]; ring
    rw [e1]; exact hcard
  have hIndexCardLeS : (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) ≤ S := by
    refine le_trans ?_ hIndexAutCardLeS
    rw [Fintype.card_prod (Fin (r + 1) × (Fin N × Fin k × Fin M))]
    exact_mod_cast Nat.le_mul_of_pos_right _ hOneLeAutCard
  set C := max (max C₁ C₂) 8 with hCEq
  have hCOneLeC : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCTwoLeC : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hEightLeC : (8 : ℝ) ≤ C := le_max_right _ _
  have hOneLeCPow : (1 : ℝ) ≤ C ^ r := one_le_pow₀ (by linarith)
  have hCPowMulSPowLeM : C ^ r * S ^ 30 ≤ (m : ℝ) := hm
  have hOneLeSPowThirty : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  haveI : NeZero m := ⟨by intro h0; rw [h0] at hm1; norm_num at hm1⟩
  have hrS : ∀ _ : (Fin N × Fin k × Fin M), ((r : ℝ) + 1) ≤ S := by
    intro idx
    have hf := (hSizeBounds2 (idx, 0)).1
    have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
      have : Nonempty w.D := (w.galoisConjugateBasis 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have hOneLeQ4 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
    have hMLeQOneMulM : (m : ℝ) ≤ ((q₁ * m : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_left (by positivity) hOneLeQ4
    have hLogMLeLogQOneMulM : Real.log m ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_le_log (by linarith) hMLeQOneMulM
    have hLogQOneMulMNonneg : 0 ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have hLogQOneMulMLeS : Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := le_trans (le_mul_of_one_le_left hLogQOneMulMNonneg hD1) hf
    have hEightPowLeM : (8 : ℝ) ^ r ≤ m := by
      have h1 : (8 : ℝ) ^ r ≤ C ^ r := pow_le_pow_left₀ (by norm_num) hEightLeC r
      exact h1.trans (le_trans (le_mul_of_one_le_right (by positivity) hOneLeSPowThirty) hCPowMulSPowLeM)
    have hRMulLogEightLeLogM : (r : ℝ) * Real.log 8 ≤ Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hEightPowLeM
    have hTwoLtLogEight : (2 : ℝ) < Real.log 8 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he := Real.exp_one_lt_d9
      have he0 := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hRMulTwoLeRMulLogEight : (r : ℝ) * 2 ≤ (r : ℝ) * Real.log 8 := mul_le_mul_of_nonneg_left hTwoLtLogEight.le hr0
    linarith
  obtain ⟨X₀, T, mappedB, J, -, -, hU, -, hMappedBSpec, hoff⟩ :=
    exists_independent_adapted_family (r := r) (ν := (Fin N × Fin k × Fin M)) (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → ResidueVector w.D m) (Γ := ResidueVector w.D q₁) ∅
  set a'' : Nat.Primes → (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ x => c₀ • tiltedProfileWeights (n := k) f h η r h x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1) with ha''
  have hADoublePrimeSpec : HasUniformProfileBounds ω S n a'' := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, hIndexAutCardLeS, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2)
    · exact (hst.1 P hP).2 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2) j μ
  have hXs : Uniform2 fun o (y : (Fin N × Fin k × Fin M) × Fin (r + 1)) => X₀ (y.2, y.1) o :=
    Uniform2.reindex3 (E := fun x o => X₀ x o) hU.toPaired (i := fun y : (Fin N × Fin k × Fin M) × Fin (r + 1) => (y.2, y.1))
      (fun y y' hPairEq => by
        simp only [Prod.mk.injEq] at hPairEq
        exact Prod.ext hPairEq.2 hPairEq.1)
  have hReindexedSpec : HasUniformProfileBounds ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • tiltedProfileWeights (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)) := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, hcard, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2)
    · exact (hst.1 P hP).2 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2) j μ
  refine DigitLifting.hasUniformApprox_of_weighted (X := fun y => X₀ (y.2, y.1)) hReindexedSpec hω hXs ?_
  let eqv : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) ≃ ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodComm _ _).prodCongr (Equiv.refl _)
  suffices hShiftCorrectionBound : w.HasWeightedApprox ω S n a'' (scaledComponent w X₀) (B + S ^ 40) (e + 1 / S) by
    exact Setup2.HasWeightedApprox.reindex3 hADoublePrimeSpec hShiftCorrectionBound eqv
  obtain ⟨Z, c, hZSpec, hCoeff7⟩ := hfr w hw X₀ T hU
  obtain ⟨y, hy, hYApprox⟩ := hControlledApprox Z (by convert hZSpec)
  have hH : H (pair2 (fun o x => X₀ x o) T) ≤ S ^ 2 := by
    have hQNonneg2 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have hm0 : (0 : ℝ) < m := by linarith
    have hqm : (1 : ℝ) ≤ (q₁ : ℝ) * m := by
      have hOneLeQ4 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
      nlinarith
    have hcd : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M) → ResidueVector w.D q₁) ×
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → ResidueVector w.D m)) : ℝ) =
        (((q₁ : ℝ) * m) ^ Fintype.card w.D) ^ Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, w.card_copy_sum]
      push_cast
      rw [mul_pow, mul_pow]
    rw [Uniform2.H hU, hcd, Real.log_pow, Real.log_pow]
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M))) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · obtain ⟨x₀⟩ : Nonempty (Fin (r + 1) × (Fin N × Fin k × Fin M)) := Fintype.card_pos_iff.1 hpos
      have hf : (Fintype.card w.D : ℝ) * Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := (hSizeBounds2 (x₀.2, 0)).1
      rw [Nat.cast_mul] at hf
      have hCardMulLogNonneg : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hqm)
      calc (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) *
            ((Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m)) ≤ S * S := mul_le_mul hIndexCardLeS hf hCardMulLogNonneg hS0.le
        _ = S ^ 2 := by ring
  have hExistsFForPrime : ∀ P : Nat.Primes, ∃ F : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      P ∈ ω.S →
      w.conjugatesNearResidues P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.galoisIntegerLift 1 (X₀ x)) ∧
      Indep (fun o i => F i o) T ∧
      ∀ (A : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, IsDecreasingProfile n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (Fin (r + 1) × (Fin N × Fin k × Fin M) → ResidueVector w.D m) →
          ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') →
        dist (contractChain (w.A.res P) mappedB ϱ (w.toBase5.coneSum2 P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o)))
          (w.toBase5.coneSum2 P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
    intro P
    by_cases hP : P ∈ ω.S
    · haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨F, Q, hF, hQSpec, hLift3⟩ := dist_signed_digit_correction_le w (hω hP) (ω.primeGe P hP) (n := n) (r := r) (ν := (Fin N × Fin k × Fin M))
        (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → ResidueVector w.D m) (S := S) hS (q₁ := q₁) (hPowLe P hP) hIndexAutCardLeS X₀ (T := T) hU hH mappedB hMappedBSpec hoff
      refine ⟨F, fun _ => ⟨hF, ?_, fun A hA ϱ hRho hANonneg3 u φ hφ => ?_⟩⟩
      · exact hQSpec.linear_independent_of_cover.mono (Locality.fst_factors_through_pair _ _) (Locality.factors_through_self T)
      · exact hLift3 A hA ϱ hRho hANonneg3 u (fun i t Y _ => φ i t Y)
          (fun i t Y Y' _ _ hY _ => hφ i t Y Y' hY)
    · exact ⟨fun _ _ => 0, fun h => absurd h hP⟩
  choose F hF using hExistsFForPrime
  have hε₁ : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ S⁻¹ ^ 30 := by
    intro P hP
    have hb := hPowLe P hP
    have hPrimePowPos : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have hQNonneg2 : (0 : ℝ) < q₁ := lt_of_lt_of_le (by positivity) hb
    rw [div_le_iff₀ hQNonneg2]
    push_cast
    have h31 : S ^ 31 ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
    have hs : S⁻¹ ^ 30 * S ^ 31 = S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := by gcongr
      _ = S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) := by
          rw [show S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) = (S⁻¹ ^ 30 * S ^ 31) * ((P : ℕ) : ℝ) ^ n by ring, hs]
      _ ≤ S⁻¹ ^ 30 * q₁ := by
          gcongr
          exact (mul_le_mul_of_nonneg_left h31 hPrimePowPos.le).trans hb
  have hε₂ : 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r / m ≤ 4 * S⁻¹ ^ 28 := by
    have hm0 : (0 : ℝ) < m := by linarith
    rw [div_le_iff₀ hm0]
    have hCOnePowLeCPow : C₁ ^ r ≤ C ^ r := pow_le_pow_left₀ (by linarith) hCOneLeC r
    have hs : S⁻¹ ^ 28 * S ^ 30 = S * S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r
        ≤ 4 * (S * S) * C ^ r := by gcongr
      _ = 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) := by
          rw [show 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) = 4 * (S⁻¹ ^ 28 * S ^ 30) * C ^ r by ring, hs]
      _ ≤ 4 * S⁻¹ ^ 28 * m := by gcongr
  have hPrimeTauSpec : ∀ P ∈ ω.S, w.conjugatesNearResidues P n (ZeroEstimates.tau2 S)
      (fun y o => ProjectiveLineShells.binomialMatrix (-w.evalOrZero P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.evalOrZero P n (y.2 • ((q₁ : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      (fun ν => w.galoisIntegerLift 1 (Z ν)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hNondegF3 : Uniform2 (fun o i => F P i o) := by convert (hF P hP).1.1
    have hPairNondegenerate5 := nondegenerate_pair_iff.2 ⟨hNondegF3, hU.snd, (hF P hP).2.1⟩
    have h1 := DigitLifting.liftCorrection_prob_bound w (hω hP) ϖ X₀ T Z c hCoeff7 (F P) (hF P hP).1 hPairNondegenerate5
    refine ⟨h1.1, fun α τ' => (h1.2 α τ').trans ?_⟩
    have hr : ((r : ℝ) + 1) ≤ S := hrS α.1
    have e1 := hε₁ P hP
    have e2 : ((r : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁) ≤ S⁻¹ ^ 29 := by
      rw [← hSMulInvSPowSucc 29]
      exact mul_le_mul hr e1 (by positivity) hS0.le
    have hInvSPowTwentyEightBound : S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 * (1 / 100) := by
      rw [show (28 : ℕ) = 20 + 8 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left ((hInvSPowAntitone 1 8 (by norm_num)).trans (by rw [pow_one]; exact hinv))
        (by positivity)
    have hInvSPowTwentyNineLe : S⁻¹ ^ 29 ≤ S⁻¹ ^ 28 := hInvSPowAntitone 28 29 (by norm_num)
    have hEpsilonTwoLe := hε₂
    refine le_trans (add_le_add hEpsilonTwoLe e2) ?_
    have hInvSPowTwentyNonneg : (0 : ℝ) ≤ S⁻¹ ^ 20 := by positivity
    unfold ZeroEstimates.tau2
    linarith
  obtain ⟨standardEnv, hStandardEnvSpec⟩ : ∃ standardEnv : ∀ P : Nat.Primes, ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain →
      ZMod ((P : ℕ) ^ n), ∀ P, standardEnv P = fun y o => ProjectiveLineShells.binomialMatrix (-w.evalOrZero P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.evalOrZero P n (y.2 • ((q₁ : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2 := ⟨_, fun _ => rfl⟩
  have hc0 := hYApprox standardEnv (fun P hP => by rw [hStandardEnvSpec P]; exact hPrimeTauSpec P hP)
  have hExistsUnits : ∀ P ∈ ω.S, ∃ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) →
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → ResidueVector w.D m) →
        ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      binomialConePoint w P n (fun β i => c₀ • tiltedProfileWeights (n := k) f h η r h β i) (fun _ => w.evalOrZero P n (τ • ϖ)) (standardEnv P) =
        w.toBase5.coneSum2 P n (a'' P) (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hNondegF3 : Uniform2 (fun o i => F P i o) := by convert (hF P hP).1.1
    have hPairNondegenerate5 := nondegenerate_pair_iff.2 ⟨hNondegF3, hU.snd, (hF P hP).2.1⟩
    rw [hStandardEnvSpec P]
    exact DigitLifting.conePoint_conjugate_twist w (ω.primeGe P hP) (fun β i => c₀ • tiltedProfileWeights (n := k) f h η r h β i)
      (fun κ i => (hst.1 P hP).1 ((κ, i), τ)) (fun κ => DigitLifting.tiltedWeights_moduliDominated hJoin c₀ r κ P)
      (fun τ' => w.evalOrZero P n (τ' • ϖ)) τ
      (fun τ' hTauPrimeNeTau => hCTwoSpec w P (hω hP) (hCTwoLeC.trans (hTrans P hP)) n τ τ' (Ne.symm hTauPrimeNeTau)) (F P) T
      (fun y t => w.evalOrZero P n (y.2 • ((q₁ : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (t y.1) - ((q₁ * m : ℕ) : 𝓞 L) * c t y.1))) hPairNondegenerate5
  have hInvSPowTenBound : S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 * (1 / 100) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hInvSPowElevenLeTen := hInvSPowAntitone 10 11 (by norm_num)
  have hInvSPowNineNonneg : (0 : ℝ) ≤ S⁻¹ ^ 9 := by positivity
  have h12 := hInvSPowAntitone 10 12 (by norm_num)
  have hInvSPowNineLeTwo := hInvSPowAntitone 2 9 (by norm_num)
  have hCoeToNNRealLeS : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0.le]
  have hSPowFortyNonneg : (0 : ℝ) ≤ S ^ 40 := by positivity
  have hSixLeSeven : S ^ 6 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  obtain ⟨y₂, hy₂, hc₂⟩ : ∃ y₂ : w.W.M.F, w.IsRat y₂ (S ^ 7) (B + S ^ 40) ∧
      HasWeightedReductionApproximation w ω y₂ (fun P => w.toBase5.coneSum2 P n (a'' P) (F P)) e (S⁻¹ ^ 9) := by
    rcases isEmpty_or_nonempty (Fin N × Fin k × Fin M) with hν | ⟨⟨idx⟩⟩
    · refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono (hR.trans hSixLeSeven), hy.ht.trans (le_add_of_nonneg_right hSPowFortyNonneg)⟩,
        CoordinatePerturbation.integral_coordinates_close_of_dist_le (η := 0) hc0 (fun P hP => ?_) le_rfl (by linarith)⟩
      obtain ⟨u, φ, -, heq⟩ := hExistsUnits P hP
      have hfe : (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) = F P :=
        funext fun x => isEmptyElim x.1.2
      dsimp only
      rw [heq, hfe]
      exact (dist_self _).le
    · have hr1 : ((r : ℝ) + 1) ≤ S := hrS idx
      have hMappedBTopNormSqLe : ∀ j, norm2 ((mappedB j).top w.W) ^ 2 ≤ S ^ 2 := fun j =>
        SignedDigitEstimates.norm_from_zero_top_sq_le w X₀ T hU hH (mappedB j) j (hMappedBSpec j)
      have hMappedBListSpec : ∀ b ∈ (List.finRange (r + 1)).map (fun j => (mappedB j, S.toNNReal)),
          norm2 (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S := by
        intro b hb
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
        exact ⟨hMappedBTopNormSqLe j, hCoeToNNRealLeS⟩
      have hlen : (((List.finRange (r + 1)).map fun j => (mappedB j, S.toNNReal)).length : ℝ) = (r : ℝ) + 1 := by
        simp
      have h31 : ((r : ℝ) + 1) * S ^ 30 ≤ S ^ 40 :=
        calc ((r : ℝ) + 1) * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 31 := by ring
          _ ≤ S ^ 40 := pow_le_pow_right₀ hS1 (by norm_num)
      have h5 : ((r : ℝ) + 1) * S ^ 4 ≤ S ^ 5 :=
        calc ((r : ℝ) + 1) * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 5 := by ring
      have hPowMono : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have hDoubleSixLeSeven : S ^ 6 + S ^ 6 ≤ S ^ 7 := by
        have : S ^ 7 = S * S ^ 6 := by ring
        have hSPowSixNonneg : 0 ≤ S ^ 6 := by positivity
        have h2 : 2 * S ^ 6 ≤ S * S ^ 6 := mul_le_mul_of_nonneg_right (by linarith) hSPowSixNonneg
        linarith
      obtain ⟨y', hy', hc'⟩ := HasWeightedReductionApproximation.foldr_contract hreg hy hR (by linarith) hc0
        ((List.finRange (r + 1)).map fun j => (mappedB j, S.toNNReal)) (by rw [hlen]; exact hr1) hMappedBListSpec
        (by rw [hlen]; linarith)
      have h13 : S ^ (-13 : ℝ) = S⁻¹ ^ 13 := by
        rw [Real.rpow_neg hS0.le, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      have hANonneg3 : ∀ P ∈ ω.S, ∀ i, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ), a'' P i 0 μ ≤ S.toNNReal :=
        fun P hP i μ _ => by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0.le]
          exact (hADoublePrimeSpec.1 P hP).2 i 0 μ
      have hLift3 : ∀ P ∈ ω.S, dist (((List.finRange (r + 1)).map fun j => (mappedB j, S.toNNReal)).foldr
            (fun b z => ZetaTheory.GridApproximation.addScaledSignedDigits (w.A.res P) b.1 b.2 z)
            (binomialConePoint w P n (fun β i => c₀ • tiltedProfileWeights (n := k) f h η r h β i) (fun _ => w.evalOrZero P n (τ • ϖ)) (standardEnv P)))
          (w.toBase5.coneSum2 P n (a'' P) (F P)) ≤ 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 := by
        intro P hP
        obtain ⟨u, φ, hφ, heq⟩ := hExistsUnits P hP
        rw [heq]
        have h1 := (hF P hP).2.2 (a'' P) (fun i => (hADoublePrimeSpec.1 P hP).1 i) S.toNNReal hCoeToNNRealLeS (hANonneg3 P hP) u φ hφ
        have h2 : ∀ z, ((List.finRange (r + 1)).map fun j => (mappedB j, S.toNNReal)).foldr
            (fun b z => ZetaTheory.GridApproximation.addScaledSignedDigits (w.A.res P) b.1 b.2 z) z = contractChain (w.A.res P) mappedB S.toNNReal z := by
          intro z
          simp only [contractChain, List.foldl_reverse, List.foldr_map]
        have h3 := h2 (w.toBase5.coneSum2 P n (a'' P) fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o)
        refine (le_of_eq (congrArg (fun z => dist z (w.toBase5.coneSum2 P n (a'' P) (F P))) h3)).trans ?_
        refine h1.trans (le_of_eq ?_)
        rw [h13]
      have hSixMulSuccInvPowLe : 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 ≤ 6 * S⁻¹ ^ 12 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 13 by positivity)
        rw [hSMulInvSPowSucc 12] at this
        linarith
      have hSuccMulInvPowLe : ((r : ℝ) + 1) * S⁻¹ ^ 12 ≤ S⁻¹ ^ 11 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 12 by positivity)
        rw [hSMulInvSPowSucc 11] at this
        exact this
      have hYPrimeIsRat : w.IsRat y' (S ^ 7) (B + S ^ 40) := ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩
      · refine ⟨y', hYPrimeIsRat, CoordinatePerturbation.integral_coordinates_close_of_dist_le hc' hLift3 (by positivity) ?_⟩
        rw [hlen]; linarith
      · rw [hlen]; linarith
      · rw [hlen]; linarith
  obtain ⟨g, hg0, hGSpec, hm⟩ := hc₂
  have hε : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ ZeroEstimates.tau2 S := fun P hP => by
    unfold ZeroEstimates.tau2; exact (hε₁ P hP).trans (hInvSPowAntitone 20 30 (by norm_num))
  have hShiftCorrectionLoc : ∀ α, Loc (scaledComponent w X₀ α) := fun α => (hU.toPaired).1.of_determined (fun o o' hPointAgreement => by
    have h' : X₀ α.1 o = X₀ α.1 o' := congrFun hPointAgreement α.1
    simp only [scaledComponent, Setup2.galoisIntegerLift, h'])
  have hExistsEForPrime : ∀ P ∈ ω.S, ∃ E : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.Bounds5 P n (ZeroEstimates.tau2 S) E (scaledComponent w X₀) := fun P hP =>
    ⟨F P, by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans (hε P hP)⟩
  have hShiftCorrectionPrimeSpec : ∀ P ∈ ω.S, w.Bounds5 P n (4 * ZeroEstimates.tau2 S) (F P) (scaledComponent w X₀) := fun P hP =>
    ⟨by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans ((hε P hP).trans (by unfold ZeroEstimates.tau2; linarith [show (0 : ℝ) ≤ S⁻¹ ^ 20 by positivity]))⟩
  exact w.rational_approx_of_local_closeness hreg ⟨hShiftCorrectionLoc, hADoublePrimeSpec.2.1, fun P hP => ⟨(hADoublePrimeSpec.1 P hP).1, (hADoublePrimeSpec.1 P hP).2, hADoublePrimeSpec.2.2 P hP, hExistsEForPrime P hP⟩⟩ hy₂ le_rfl F hShiftCorrectionPrimeSpec hg0 (by linarith) hGSpec
    (PrimeWeights2.ForMostGoodPrimes.mono (ω := ω) hm le_rfl fun P _ hd => hd.trans (by linarith))

end ZetaTheory.GridApproximation
