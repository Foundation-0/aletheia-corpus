/- Reading edition
Proves that regularity, coordinates, logarithmic derivative directions and spanning
properties of a scaled embedding commute with the residue map of a local point,
transferring them to the residue field.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds
import P.Vojta.E.EndpointWeightAndGermBasicsPart2
import P.Arithmetic.S.SpanningBySpecializedJacobianMinors

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties
open StatementData (ht)
open Fintype (card)

namespace ScaledSpecializationAssembly

theorem apply_eval_coeff_poly {R R' γ ι : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (c : γ → R) (x : ι → R) (Θ : R)
    (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (evalCoeffPoly c x Θ f) = evalCoeffPoly (φ ∘ c) (φ ∘ x) (φ Θ) f := by
  unfold evalCoeffPoly
  rw [Polynomial.hom_eval₂]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [evaluationHom2]) fun i => ?_
  cases i <;> simp [evaluationHom2]

section Point
variable {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)

theorem inv_mem_and_val_inv4 (hz : ArithmeticCore.V.Main7.InvMemOfValNeZero z) {y : K} (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    y⁻¹ ∈ z.A ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have hi := hz y hy h
  have hy0 : y ≠ 0 := fun h0 => h (by rw [h0]; exact val_zero2 z)
  have e := mem_and_val_mul z hy hi
  rw [mul_inv_cancel₀ hy0, val_one2] at e
  exact ⟨hi, (inv_eq_of_mul_eq_one_right e.symm).symm⟩

theorem div_mem_and_val_div2 (hz : ArithmeticCore.V.Main7.InvMemOfValNeZero z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, hWitness⟩ := inv_mem_and_val_inv4 z hz hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, mem_and_val_mul z hx hi, hWitness]
  exact ⟨z.A.mul_mem hx hi, rfl⟩

theorem ratCast_mem_and_val2 [CharZero K] [CharZero F] (hz : ArithmeticCore.V.Main7.InvMemOfValNeZero z) (q : ℚ) :
    algebraMap ℚ K q ∈ z.A ∧ z.val (algebraMap ℚ K q) = algebraMap ℚ F q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have hDenValNe : z.val ((q.den : ℕ) : K) ≠ 0 := by rw [val_natCast2]; exact Nat.cast_ne_zero.2 q.den_nz
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : algebraMap ℚ K q = (q.num : K) / (q.den : K) := by rw [← Rat.cast_def]; exact eq_ratCast _ q
  obtain ⟨h1, h2⟩ := div_mem_and_val_div2 z hz hn hd hDenValNe
  rw [e, h2, val_intCast2, val_natCast2, eq_ratCast (algebraMap ℚ F) q, Rat.cast_def]
  exact ⟨h1, rfl⟩

end Point

theorem evalCoeffPoly_mem_and_val {K F γ ι : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) (c : γ → K) (x : ι → K) (Θ : K)
    (hc : ∀ k, c k ∈ z.A) (hx : ∀ i, x i ∈ z.A) (hΘ : Θ ∈ z.A) (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalCoeffPoly c x Θ f ∈ z.A ∧ z.val (evalCoeffPoly c x Θ f) = evalCoeffPoly (z.val ∘ c) (z.val ∘ x) (z.val Θ) f := by
  have e : ((evalCoeffPoly (fun k => (⟨c k, hc k⟩ : z.A)) (fun i => ⟨x i, hx i⟩) ⟨Θ, hΘ⟩ f : z.A) : K) =
      evalCoeffPoly c x Θ f := apply_eval_coeff_poly z.A.subtype _ _ _ f
  refine ⟨by rw [← e]; exact Subtype.coe_prop _, ?_⟩
  rw [← e, val_coe, apply_eval_coeff_poly]
  congr 1
  · funext k; exact (val_coe z ⟨c k, hc k⟩).symm
  · funext i; exact (val_coe z ⟨x i, hx i⟩).symm
  · exact (val_coe z ⟨Θ, hΘ⟩).symm

def optionSumReindex {γ : Type} {s : ℕ} : Option (γ ⊕ Fin s) → γ ⊕ Option (Fin s) :=
  fun o => o.elim (.inr none) (Sum.map id some)

theorem evalCoeffPoly_eq_evalParamsVars {γ S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (Θ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : evalCoeffPoly c t Θ f =
      evaluationHom2 c (fun o : Option (Fin s) => o.elim Θ t) (rename optionSumReindex ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) := by
  have hWitness : Sum.elim c (fun o : Option (Fin s) => o.elim Θ t) ∘ optionSumReindex = fun o => o.elim Θ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | i <;> rfl
  rw [ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.DegreeBounds8.aeval_sum_elim_eq, aeval_rename, hWitness,
    ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.DegreeBounds8.eval_at_root_eq_aeval]

theorem size_add_three (L : ℕ) : size (L + 3) = size L ^ 8 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num

theorem le_size_add_three_of_le {L m : ℕ} (h : m ≤ 64 * size L ^ 2) : m ≤ size (L + 3) := by
  rw [size_add_three]
  have hSixtyFourLe : 64 ≤ size L ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ size L ^ 6 := Nat.pow_le_pow_left (two_le_size3 L) 6
  calc m ≤ 64 * size L ^ 2 := h
    _ ≤ size L ^ 6 * size L ^ 2 := Nat.mul_le_mul_right _ hSixtyFourLe
    _ = size L ^ 8 := by ring

theorem locally_realizable_of_weighted_level_le3 {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ} (h : 𝒢.Admissible4 a X L k) (ha : a ≤ L')
    (hL : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) : 𝒢.Admissible4 a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hs => h.2.2.2 H hH (small_mono10 (by have := h.2.2.1; omega) le_rfl (size_mono10 hL) hs)⟩

theorem val_evalCoeffPoly_ne_zero {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (germBasic : GermBasicProperties) (parameterEvalBound : RationalParameterEvaluationBound)
    {γ : Type} [Fintype γ] {a X L s N : ℕ} (j : Fin s ≃ Fin 𝒢.s) (c : γ → ℚ) (ϑ : 𝒢.K) (hr : 𝒢.Admissible4 a X L 3)
    (hγ : card γ ≤ size (L + 3)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (hTheta13 : 𝒢.weightedSimplex X L ϑ)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (hf : UnivariateCoefficientBound N f) (hN : 2 * N + 1 ≤ size (L + 3))
    (h0 : evalCoeffPoly (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ≠ 0) :
    𝒢.z.val (evalCoeffPoly (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have hX1 : 1 ≤ X := by omega
  have hALeL : a ≤ L := hr.2.1
  have hLogXNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hsj : s = 𝒢.s := by simpa using Fintype.card_congr j
  have hT := ((germBasic F 𝒢 a X L).2.1 hX).2
  have hP := parameterEvalBound F γ (Option (Fin s)) 𝒢 a X (L + 3) c (fun o => o.elim ϑ (𝒢.T ∘ j))
    (rename optionSumReindex ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) hr.1 (by omega) hX
    (by rw [Fintype.card_option, Fintype.card_fin]; have := hr.1; omega) hγ
    (fun k => (hc k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size_mono10 (by omega)) hLogXNonneg))
    (fun o => by
      rcases o with _ | i
      · exact 𝒢.weightedSimplex_mono2 hX1 le_rfl (by omega) hTheta13
      · exact 𝒢.weightedSimplex_mono2 hX1 le_rfl (by omega) (hT (j i)))
    (polynomial_bound_mono hN (bounded_rename25
      (ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.DegreeBounds8.aeval_of_bounded hf) _))
  rw [← evalCoeffPoly_eq_evalParamsVars] at hP
  have hGoodAux : 𝒢.Admissible4 a X (L + 3 + endpointCutWeight a 2) 0 := by
    refine locally_realizable_of_weighted_level_le3 𝒢 hr (by omega) ?_
    have h3 : endpointCutWeight a 3 = 1000 * (a + 1) * endpointCutWeight a 2 := endpointCutWeight_succ a 2
    have h1 := endpointCutWeight_pos a 2
    have h2 : endpointCutWeight a 2 ≤ (a + 1) * endpointCutWeight a 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [endpointCutWeight_zero, h3, mul_assoc]
    generalize (a + 1) * endpointCutWeight a 2 = Q at h2 ⊢
    omega
  exact ((germBasic F 𝒢 a X (L + 3 + endpointCutWeight a 2)).2.2.2.2.1 _ hGoodAux hP).1 h0

theorem logDeriv_coord_eq_logDerivDirection (derivationEvalFormula : ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.DerivationEvalFormula) {γ σ S : Type} [Fintype γ] [Fintype σ]
    [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S)
    (ϑ : S) (h : 𝒮.Regular2 c t ϑ) (l : σ ⊕ Fin r) :
    D (𝒮.coord2 c t ϑ l) / 𝒮.coord2 c t ϑ l = 𝒮.logDeriv4 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : evalCoeffPoly c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [ScaledEmbedding.coord2, h0])
  have hA : evalCoeffPoly c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [ScaledEmbedding.coord2, h0])
  have hxl := hx l
  have key : 𝒮.coord2 c t ϑ l * evalCoeffPoly c t ϑ 𝒮.B = evalCoeffPoly c t ϑ (𝒮.A l) := by
    simp [ScaledEmbedding.coord2, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [ScaledEmbedding.logDeriv4, ← derivationEvalFormula γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

theorem val_logDerivDirection {K F γ σ : Type} [Field K] [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (z : ArithmeticCore.V.RationalPoint2 K F) (hz : ArithmeticCore.V.Main7.InvMemOfValNeZero z) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K)
    (ϑ : K) (hc : ∀ k, c k ∈ z.A) (ht : ∀ i, t i ∈ z.A) (hTheta13 : ϑ ∈ z.A) (hK : 𝒮.Regular2 c t ϑ)
    (hF : 𝒮.Regular2 (z.val ∘ c) (z.val ∘ t) (z.val ϑ)) (w : γ ⊕ Fin s → K) (hw : ∀ k, w k ∈ z.A) (l : σ ⊕ Fin r) :
    z.val (𝒮.logDeriv4 c t ϑ w l) = 𝒮.logDeriv4 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) (z.val ∘ w) l := by
  have hWitness := evalCoeffPoly_mem_and_val z c t ϑ hc ht hTheta13
  rw [ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization.log_deriv_eq_sum_div_denominator 𝒮 hK,
    ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization.log_deriv_eq_sum_div_denominator 𝒮 hF]
  have hN := sum_mem_and_val_sum5 z Finset.univ
    (fun k => w k * evalCoeffPoly c t ϑ (ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization.logDerivPartialNumerator 𝒮 k l))
    fun k _ => z.A.mul_mem (hw k) (hWitness _).1
  have hm := z.A.mul_mem (hWitness (𝒮.A l)).1 (hWitness 𝒮.B).1
  have hMemA : ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization.logDerivDenominator 𝒮 c t ϑ l ∈ z.A ∧
      z.val (ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization.logDerivDenominator 𝒮 c t ϑ l) =
        ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization.logDerivDenominator 𝒮 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) l := by
    unfold ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization.logDerivDenominator
    refine ⟨z.A.mul_mem hm (hWitness _).1, ?_⟩
    rw [mem_and_val_mul z hm (hWitness _).1, mem_and_val_mul z (hWitness _).1 (hWitness _).1, (hWitness _).2, (hWitness _).2, (hWitness _).2]
  have hD0 : z.val (ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization.logDerivDenominator 𝒮 c t ϑ l) ≠ 0 := by
    rw [hMemA.2]
    exact ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization.log_deriv_denominator_ne_zero_of_regular 𝒮 hF l
  rw [(div_mem_and_val_div2 z hz hN.1 hMemA.1 hD0).2, hN.2, hMemA.2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [mem_and_val_mul z (hw k) (hWitness _).1, (hWitness _).2]; rfl

section Values
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem evalCoeffPoly_rat_mem_and_val (hTheta13 : ϑ ∈ 𝒢.z.A) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalCoeffPoly (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ∈ 𝒢.z.A ∧
      𝒢.z.val (evalCoeffPoly (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) =
      evalCoeffPoly (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) f := by
  have hq := fun q : ℚ => ratCast_mem_and_val2 (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h := evalCoeffPoly_mem_and_val 𝒢.z (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1) (fun i => 𝒢.mem (j i)) hTheta13 f
  have hCoordComp2 : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  rwa [hCoordComp2] at h

theorem regular_and_coord_specialize (germBasic : GermBasicProperties) (parameterEvalBound : RationalParameterEvaluationBound) (hr : 𝒢.Admissible4 a X L 3) (hu : 𝒢.NonexceptionalSUnitValuationBound a X L ξ)
    (hS : 𝒮.Size2 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (hTheta13 : 𝒢.weightedSimplex X L ϑ)
    (hgen : IsGenericScaledPresentation 𝒮 c (𝒢.T ∘ j) ϑ ξ) :
    𝒮.Regular2 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) ∧
      𝒮.coord2 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ := by
  obtain ⟨-, -, hreg, hGenLast2⟩ := hgen
  have hWitness := evalCoeffPoly_rat_mem_and_val 𝒢 j c ϑ hTheta13.1
  have hγ : card γ ≤ size (L + 3) := hS.1.trans (size_mono10 (by omega))
  have hg := two_le_size3 L
  have hValXi : ∀ l, 𝒮.coord2 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) l = 𝒢.z.val (ξ l) := by
    intro l
    have hx := hreg.2.2 l
    have hB : evalCoeffPoly (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ 𝒮.B ≠ 0 := fun h0 => hx (by simp [ScaledEmbedding.coord2, h0])
    have hAuxApplied := val_evalCoeffPoly_ne_zero 𝒢 germBasic parameterEvalBound j c ϑ hr hγ hc hTheta13 _ hS.2.2.1
      (le_size_add_three_of_le (by nlinarith)) hB
    rw [← hGenLast2]
    simp only [ScaledEmbedding.coord2]
    rw [(div_mem_and_val_div2 𝒢.z 𝒢.isLocal (hWitness (𝒮.A l)).1 (hWitness 𝒮.B).1 hAuxApplied).2, (hWitness (𝒮.A l)).2, (hWitness 𝒮.B).2]
  refine ⟨⟨?_, ?_, fun l => ?_⟩, funext hValXi⟩
  · rw [← (hWitness 𝒮.W).2, hreg.1, val_zero2]
  · rw [← (hWitness _).2]
    exact val_evalCoeffPoly_ne_zero 𝒢 germBasic parameterEvalBound j c ϑ hr hγ hc hTheta13 _
      (ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.DegreeBounds8.univariate_coefficient_bound_derivative5 hS.2.1) (le_size_add_three_of_le (by nlinarith))
      hreg.2.1
  · rw [hValXi]
    exact (hu.2 l).2

end Values

section GermRegularity
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem logDerivDirection_basis_eq (derivationEvalFormula : ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.DerivationEvalFormula) (hgen : IsGenericScaledPresentation 𝒮 c (𝒢.T ∘ j) ϑ ξ)
    (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (Sum.elim 0 (Pi.single i 1)) l = 𝒢.D (j i) (ξ l) / ξ l := by
  obtain ⟨-, -, hreg, hGenLast2⟩ := hgen
  have h := logDeriv_coord_eq_logDerivDirection derivationEvalFormula 𝒮 ((𝒢.D (j i)).restrictScalars ℤ) _ _ _ hreg l
  have hw : Sum.elim (((𝒢.D (j i)).restrictScalars ℤ) ∘ (algebraMap ℚ 𝒢.K ∘ c))
      (((𝒢.D (j i)).restrictScalars ℤ) ∘ (𝒢.T ∘ j)) = (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) := by
    funext k
    rcases k with k | i'
    · exact (𝒢.D (j i)).map_algebraMap (c k)
    · change 𝒢.D (j i) (𝒢.T (j i')) = (Pi.single i 1 : Fin s → 𝒢.K) i'
      rw [𝒢.dual, Pi.single_apply]
      by_cases h' : i' = i
      · subst h'
        simp
      · have hjNe : j i ≠ j i' := fun e => h' (j.injective e).symm
        simp [h', hjNe]
  rw [hw, hGenLast2] at h
  exact h.symm

theorem val_logDerivDirection_basis (derivationEvalFormula : ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.DerivationEvalFormula) (germBasic : GermBasicProperties) (parameterEvalBound : RationalParameterEvaluationBound)
    (hr : 𝒢.Admissible4 a X L 3) (hu : 𝒢.NonexceptionalSUnitValuationBound a X L ξ) (hS : 𝒮.Size2 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X)
    (hTheta13 : 𝒢.weightedSimplex X L ϑ) (hgen : IsGenericScaledPresentation 𝒮 c (𝒢.T ∘ j) ϑ ξ) (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l =
      𝒢.derivationEvalMatrix 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hq := fun q : ℚ => ratCast_mem_and_val2 (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have hCoordComp2 : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  have hComparison22 := (regular_and_coord_specialize 𝒢 j ξ 𝒮 c ϑ germBasic parameterEvalBound hr hu hS hc hTheta13 hgen).1
  have hBasisMem : ∀ k, (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k ∈ 𝒢.z.A ∧
      𝒢.z.val ((Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k) =
        (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) k := by
    intro k
    rcases k with k | i'
    · exact ⟨𝒢.z.A.zero_mem, val_zero2 𝒢.z⟩
    · by_cases h : i' = i
      · subst h
        simp [val_one2 𝒢.z]
      · simp [Pi.single_apply, h, val_zero2 𝒢.z]
  have hwv : 𝒢.z.val ∘ (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) =
      (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) := funext fun k => (hBasisMem k).2
  have hSizeFirst := (germBasic F 𝒢 a X L).2.1 hX
  have hD := (germBasic F 𝒢 a X L).2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (𝒢.locallyRealizable_mono_k (by norm_num) hr) (hu.2 l).1
    fun i' => hSizeFirst.1.2 (j i) i'
  rw [← hwv, ← hCoordComp2, ← val_logDerivDirection 𝒢.z 𝒢.isLocal 𝒮 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1)
    (fun i' => 𝒢.mem (j i')) hTheta13.1 hgen.2.2.1 (by rw [hCoordComp2]; exact hComparison22) (Sum.elim 0 (Pi.single i 1))
    (fun k => (hBasisMem k).1) l, logDerivDirection_basis_eq 𝒢 j ξ 𝒮 c ϑ derivationEvalFormula hgen,
    (div_mem_and_val_div2 𝒢.z 𝒢.isLocal hD.1 (hu.2 l).1.1 (hu.2 l).2).2]
  rfl

end GermRegularity

open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SpanningSpecialization in
theorem spanning_transfers_to_residue (hR : GermBasicProperties) (hP : RationalParameterEvaluationBound) {F γ σ : Type} [Field F] [CharZero F]
    [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s)
    (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K) :
    𝒢.Admissible4 a X L 3 → 𝒢.NonexceptionalSUnitValuationBound a X L ξ → 𝒮.Size2 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) →
      𝒢.weightedSimplex X L ϑ → IsGenericScaledPresentation 𝒮 c (𝒢.T ∘ j) ϑ ξ →
        ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
          (𝒮.TangentDirectionsSpan (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
            𝒮.TangentDirectionsSpan (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) fun b k => (z b k : F) := by
  intro hr hu hS hc hTheta13 hgen z hz hzSpec
  have hComparison22 := (regular_and_coord_specialize 𝒢 j ξ 𝒮 c ϑ hR hP hr hu hS hc hTheta13 hgen).1
  set combinedCoeffs : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hLe
  have hMapComp : ∀ (E : Type) [Field E] [CharZero E], algebraMap ℚ E ∘ combinedCoeffs =
      Sum.elim (algebraMap ℚ E ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : E) := by
    intro E _ _
    rw [hLe, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hJ⟩ := (spanning_iff_exists_nonzero_minor 𝒮 hgen.2.2.1 _).1 hzSpec
  have hK : evalCoeffPoly (algebraMap ℚ 𝒢.K ∘ combinedCoeffs) (𝒢.T ∘ j) ϑ (logDerivMinorPolynomial 𝒮 J) ≠ 0 := by
    rw [hMapComp 𝒢.K]
    exact (eval_minor_poly_eq_det 𝒮 _ (fun b k => (z b k : 𝒢.K)) _ ϑ J).trans_ne hJ
  have hg := two_le_size3 L
  have hσ : card σ ≤ size L := by
    have h1 := hu.1
    have h2 := hr.2.1
    have h3 := le_size L
    rw [Fintype.card_sum] at h1
    omega
  have hγ : card γ ≤ size L := hS.1
  have hCardMul := Nat.mul_le_mul hσ hγ
  have hσ2 := Nat.mul_le_mul_left (card σ) hσ
  have hCardLe : card (γ ⊕ (Fin (card σ) × γ)) ≤ size (L + 3) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact le_size_add_three_of_le (by nlinarith)
  have hN : 2 * (card σ * (13 * size L + 6 + card σ)) + 1 ≤ size (L + 3) :=
    le_size_add_three_of_le (by nlinarith)
  have hHeightBound21 : ∀ k, ht (combinedCoeffs k) ≤ size L * Real.log X := by
    rintro (k | p)
    · exact hc k
    · exact hz p.1 p.2
  have hWitness := val_evalCoeffPoly_ne_zero 𝒢 hR hP j combinedCoeffs ϑ hr hCardLe hHeightBound21 hTheta13 _
    (univariate_bound_minor_poly 𝒮 hS J) hN hK
  rw [(evalCoeffPoly_rat_mem_and_val 𝒢 j combinedCoeffs ϑ hTheta13.1 _).2, hMapComp F] at hWitness
  exact (spanning_iff_exists_nonzero_minor 𝒮 hComparison22 _).2 ⟨J, (eval_minor_poly_eq_det 𝒮 _ (fun b k => (z b k : F)) _ _ J).symm.trans_ne hWitness⟩


end ScaledSpecializationAssembly

theorem scaled_embedding_specialization : ScaledSpecializationAssembly := by
  intro derivationEvalFormula germBasic _ parameterEvalBound F γ σ _ _ _ _ _ 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc hTheta13 hgen c' t
  obtain ⟨hreg, hGenLast2⟩ := ScaledSpecializationAssembly.regular_and_coord_specialize 𝒢 j ξ 𝒮 c ϑ germBasic parameterEvalBound hr hu hS hc hTheta13 hgen
  exact ⟨hreg, hGenLast2, fun i l => ScaledSpecializationAssembly.val_logDerivDirection_basis 𝒢 j ξ 𝒮 c ϑ derivationEvalFormula germBasic parameterEvalBound hr hu hS hc hTheta13 hgen i l,
    ScaledSpecializationAssembly.spanning_transfers_to_residue germBasic parameterEvalBound 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc hTheta13 hgen⟩

end ArithmeticCore.V.AtlasAssembly
