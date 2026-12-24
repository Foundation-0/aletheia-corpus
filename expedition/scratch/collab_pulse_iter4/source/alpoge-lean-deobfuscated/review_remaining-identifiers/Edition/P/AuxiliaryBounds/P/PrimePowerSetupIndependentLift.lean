/- Reading edition
Proves elementary bounds d·Pⁿ/Q ≤ τ/4 and Pⁿ ≤ Q from parameter inequalities, and that
good configurations admit, for each selected prime, digit data satisfying an approximation
property and independent of given coordinates.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.R.ResidueApproximationOfLatticeDigits
public import P.AuxiliaryBounds.G.GaloisReductionFrames
public import P.AuxiliaryBounds.B.BoxSumAndNondegeneratePairLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.PositionwiseLiftCorrection
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_power_ratio_le_quarter_tau {d : ℕ} {P n c cF : ℕ} {Y β T τ cardBound Q : ℝ} (hP2 : 2 ≤ P) (hPLeY : (P : ℝ) ≤ Y)
    (hc : 1 ≤ c) (hcF : 1 ≤ cF) (hCardBoundGe2 : 100 ≤ cardBound) (hT : T = cardBound ^ 30) (hβ : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ)
    (hQ : Y ^ n * (β * T) ^ (cF : ℝ) ≤ Q) (hLogBound28 : (d : ℝ) * Real.log Q ≤ cardBound) :
    (d : ℝ) * ((P : ℝ) ^ n) / Q ≤ τ / 4 ∧ (P : ℝ) ^ n ≤ Q := by
  have hCardBoundLe : 100 * cardBound ≤ T := by
    rw [hT]
    have h1 : (1 : ℝ) ≤ cardBound := by linarith
    have : cardBound ^ 2 ≤ cardBound ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hOneLeT : (1 : ℝ) ≤ T := by nlinarith
  have hTLeBeta : T ≤ β := by
    have : T ^ 1 ≤ T ^ c := pow_le_pow_right₀ hOneLeT hc
    simpa using this.trans hβ
  have hBetaPos : 0 < β := by linarith
  have hOneLeBetaT : 1 ≤ β * T := by nlinarith
  have hrp : β * T ≤ (β * T) ^ (cF : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeBetaT (show (1 : ℝ) ≤ cF by exact_mod_cast hcF)
    simpa using this
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hOneLePPow : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ P))
  have hPPowLe : (P : ℝ) ^ n ≤ Y ^ n := pow_le_pow_left₀ hP0 hPLeY n
  have hPPowBetaT : (P : ℝ) ^ n * (β * T) ≤ Q := by
    have h0 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
    calc (P : ℝ) ^ n * (β * T) ≤ Y ^ n * (β * T) ^ (cF : ℝ) :=
          mul_le_mul hPPowLe hrp (by linarith) (by linarith)
      _ ≤ Q := hQ
  have hBetaTLeQ : β * T ≤ Q := by nlinarith
  have hQPos : 0 < Q := by linarith
  have hOneLeLogQ : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le hQPos]
    have := Real.exp_one_lt_d9
    nlinarith
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd : (d : ℝ) ≤ cardBound := by nlinarith
  refine ⟨?_, by nlinarith⟩
  rw [div_le_iff₀ hQPos]
  have hOneLeTauBeta : 1 ≤ τ * β := by
    have := mul_le_mul_of_nonneg_right hτ hBetaPos.le
    rwa [inv_mul_cancel₀ hBetaPos.ne'] at this
  have hTauPos : 0 < τ := by
    by_contra h
    push_neg at h
    nlinarith
  have hPPowNonneg : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
  calc (d : ℝ) * (P : ℝ) ^ n ≤ cardBound * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right hd hPPowNonneg
    _ ≤ (T / 4) * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right (by linarith) hPPowNonneg
    _ ≤ (τ * β) * ((T / 4) * (P : ℝ) ^ n) := le_mul_of_one_le_left (mul_nonneg (by linarith) hPPowNonneg) hOneLeTauBeta
    _ = τ / 4 * ((P : ℝ) ^ n * (β * T)) := by ring
    _ ≤ τ / 4 * Q := mul_le_mul_of_nonneg_left hPPowBetaT (by linarith)

theorem exists_indep_digits_of_good_config : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
      (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω),
      GoodConfiguration K AlgNumbers a Λ X pos ω W →
    ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      w.conjugatesNearResidues P sc.n (sc.τ / 4) E (fun γ => w.galoisIntegerLift 1 (X γ)) ∧ Indep (fun t i => E i t) (fun o α => W α o) := by
  refine ⟨1, fun c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG P hP => ?_⟩
  classical
  have hSp : P ∈ w.SubFamily := K.hGood14.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  obtain ⟨hYNonneg, hEnergyNonneg, hAgreeMid, hnScale, -⟩ := K.scaleAgreement
  have hb : ∀ γ, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / AlgNumbers γ ≤ sc.τ / 4 ∧
      (P : ℕ) ^ sc.n ≤ AlgNumbers γ := by
    intro γ
    obtain ⟨-, hS, hLogBound28⟩ := hG.contextCondition.2 γ
    rw [hEnergyNonneg, hAgreeMid, hnScale] at hS
    have hBoundLemma := prime_power_ratio_le_quarter_tau (d := Fintype.card w.D) (P := (P : ℕ)) (n := sc.n) (c := c) (cF := cF)
      (Y := sc.Y) (β := g.β) (T := sc.T) (τ := sc.τ) (cardBound := cardBound) (Q := (AlgNumbers γ : ℝ)) P.prop.two_le
      (sc.bounded2 P hP).2 hc (hc.trans hcF) K.cardBound_ge_hundred K.T_eq K.hGood14.1.2.2.2.1 K.hGood14.1.1.2 hS hLogBound28
    refine ⟨by push_cast; exact hBoundLemma.1, ?_⟩
    exact_mod_cast hBoundLemma.2
  haveI hm0 : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n with hm
  have hIndep : Indep (fun o γ => X γ o) (fun o α => W α o) := EvalBounds.indep_of_nondegenerate_pair hG.nondegeneratePair
  have hLocW : Loc (fun o α => W α o) := hG.nondegeneratePair.1.comp Prod.snd
  obtain ⟨F, hFSpec, hNondegFQ, hIndependence, hpr⟩ := exists_digit_split_family (σ := ν) (m := m) (fun _ => w.galoisConjugateBasis 1)
    (q := AlgNumbers) (X := X) hG.hNondegenerate hLocW hIndep (fun γ => (hb γ).2)
  let e2 : ((γ : ν) → ResidueVector w.D m × (w.D → Fin (AlgNumbers γ / m))) ≃
      (ν → ResidueVector w.D m) × ((γ : ν) → (w.D → Fin (AlgNumbers γ / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hLocality := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hNondegFQ e2
  have hF : Uniform2 fun o (u : ν) => F u o :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_fst_of_pair (E' := fun o (u : ν) => hFSpec u o) hLocality
  let reductionMap : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.reduction_exists P hSp sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hbij : Function.Bijective (evalBasisCoords (w.galoisConjugateBasis 1) reductionMap) := w.conjugate_reduction_bijective hSp sc.n
  refine ⟨fun i o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert nondegenerate_frame_of_bijective (w.galoisConjugateBasis 1) reductionMap hbij hF
  · have hrd : ∀ a, w.primePowerReduction P sc.n a = w.reduction_exists P hSp sc.n a := fun a => by rw [Setup2.primePowerReduction, dif_pos hSp]; rfl
    have hg : ∀ a : 𝓞 L, w.primePowerReduction P sc.n (τ' • a) = reductionMap τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, lift2 (w.galoisConjugateBasis 1) (X α o) =
        lift2 (w.galoisConjugateBasis 1) (F α o) + (m : ℤ) • ∑ j, ((hFSpec α o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j →
        evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F α o) τ' = w.primePowerReduction P sc.n (τ' • w.galoisIntegerLift 1 (X α) o) := by
      intro o ho
      rw [hg, Setup2.galoisIntegerLift, ho, map_add, map_zsmul, residue_integerLift_eq_sum]
      simp only [evalBasisCoords, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc prob (fun o => evalBasisCoords (w.galoisConjugateBasis 1) reductionMap (F α o) τ' ≠ w.primePowerReduction P sc.n (τ' • w.galoisIntegerLift 1 (X α) o))
        ≤ prob (fun o => lift2 (w.galoisConjugateBasis 1) (X α o) ≠
            lift2 (w.galoisConjugateBasis 1) (F α o) + (m : ℤ) • ∑ j, ((hFSpec α o j : ℕ) : ℤ) • w.galoisConjugateBasis 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / AlgNumbers α := hpr α
      _ ≤ sc.τ / 4 := (hb α).1
  · refine Indep.mono hIndependence (fun o o' h => ?_) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self _)
    have hF' : (fun α => F α o) = fun α => F α o' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.PositionwiseLiftCorrection
