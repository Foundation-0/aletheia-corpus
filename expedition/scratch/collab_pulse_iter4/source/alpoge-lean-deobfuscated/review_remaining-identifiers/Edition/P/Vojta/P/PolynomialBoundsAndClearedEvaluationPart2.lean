/- Reading edition
Establishes growth and derivative bounds, recovers polynomial bounds under injective
renaming, and evaluates substitutions after clearing an invertible common denominator.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatementsPart2
public import P.Vojta.G.GenericRootSpecializationPart2
public import P.Vojta.R.RationalTangentAndSpanningConditionsPart2
public import P.Vojta.C.CoordinateRelationsFromPolynomialKernelsPart4

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemExtension)
open Fintype (card)
open GenericSpecialization RationalTangentConditions
open ArithmeticCore.V.Main7.SubstMap (RegularPointHeightFromSmallSolutions.ht_nonneg)

namespace PolynomialTransfer

theorem add_two_sq_le_growth6 {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

theorem iterated_growth_bounds_of_forward_step {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (g : ℕ) :
    G (G (G (G g))) * (1 + G g * G g) ≤ G' g ∧ G (G (G g)) ≤ G' g ∧ G g ≤ G' g := by
  have hsq := add_two_sq_le_growth6 h.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have hmono := h.1.1
  have hGSpec := h.2 g
  have hGMonoOne : G g ≤ G (G g) := hle _
  have hGMonoTwo : G (G g) ≤ G (G (G g)) := hle _
  have hGMonoThree : G (G (G g)) ≤ G (G (G (G g))) := hle _
  have hGStep2 : G (G (G (G g))) * (1 + G g * G g) ≤ G (G (G (G (G g)))) := by
    refine le_trans ?_ (hsq _)
    have : 1 + G g * G g ≤ G (G (G (G g))) + 2 := by nlinarith [hsq (G g)]
    nlinarith
  have chain : ∀ n, G (G (G (G (G g)))) ≤ G^[n + 5] g := by
    intro n
    induction n with
    | zero => simp [Function.iterate_succ_apply']
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, Function.iterate_succ_apply']
      exact ih.trans (hle _)
  have h4 := chain 4
  refine ⟨le_trans hGStep2 (h4.trans hGSpec), le_trans (hGMonoThree.trans (le_trans ?_ hGStep2)) (h4.trans hGSpec),
    le_trans hGMonoOne (le_trans hGMonoTwo (le_trans ?_ hGStep2) |>.trans (h4.trans hGSpec))⟩
  · nlinarith
  · nlinarith

theorem univariate_coefficient_bound_mono {γ : Type} {n n' : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : UnivariateCoefficientBound n P) (hn : n ≤ n') :
    UnivariateCoefficientBound n' P :=
  ⟨h.1.trans hn, fun k => PolynomialBoundProperties.polynomial_bound_mono hn (h.2 k)⟩

theorem univariate_coefficient_bound_derivative2 {γ : Type} {n : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : UnivariateCoefficientBound n P) :
    UnivariateCoefficientBound (2 * n) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ n
  · have hC : Bounded2 n (MvPolynomial.C ((k : ℤ) + 1) : MvPolynomial γ ℤ) :=
      PolynomialBoundProperties.bounded_c_of_nat_abs_le (by
        have : k + 1 < 2 ^ n := Nat.lt_two_pow_self.trans_le' hk |>.trans_le le_rfl
        omega)
    have := PolynomialBoundProperties.bounded_mul44 (h.2 (k + 1)) hC
    rw [two_mul]
    convert this using 1
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega), zero_mul]
    exact PolynomialBoundProperties.bounded_zero _

theorem eval_coeff_poly_derivative_ne_zero {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hMonic24 : W.Monic) (hEvalZero38 : evalCoeffPoly c T ϑ W = 0)
    (hBelowFind : ArithmeticCore.V.Derivations2.IsMinimalForEvaluation c T ϑ W) : evalCoeffPoly c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have hWOne : W = 1 := hMonic24.natDegree_eq_zero.1 (by omega)
    subst hWOne
    simp [evalCoeffPoly] at hEvalZero38
  have := hBelowFind _ (Polynomial.degree_derivative_lt hMonic24.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hMonic24.coeff_natDegree, one_mul] at this
  simp only [evaluationHom2, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem bounded_of_rename_injective {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {Q : MvPolynomial σ ℤ}
    (h : Bounded2 g (rename f Q)) : Bounded2 g Q :=
  PolynomialBoundProperties.bounded_of_injective_coeff_degree_le (Finsupp.mapDomain f) (Finsupp.mapDomain_injective hf)
    (fun b => (coeff_rename_mapDomain f hf Q b).symm) (fun b => by rw [Finsupp.degree_mapDomain]) h

theorem eval_cleared_substitution2 {γ ι S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : IsUnit (evalCoeffPoly c t θ B)) :
    evalCoeffPoly c t θ (homogeneousSubstitution2 B A f) = evalCoeffPoly c t θ B ^ f.totalDegree *
      aeval (fun l => evalCoeffPoly c t θ (A l) * Ring.inverse (evalCoeffPoly c t θ B)) f := by
  set b := evalCoeffPoly c t θ B
  have hbv : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel _ hB
  simp only [homogeneousSubstitution2, evalCoeffPoly, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [evaluationHom2, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  have hSumDeg : ∑ i ∈ α.support, α i = α.degree := rfl
  rw [hSumDeg]
  have key : b ^ f.totalDegree * Ring.inverse b ^ α.degree = b ^ (f.totalDegree - α.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hbv, one_pow, mul_one]
  change _ * b ^ (f.totalDegree - α.degree) = _
  rw [← key]
  ring

theorem combine_polynomial_transfer_bounds (hIndexJ : RationalTangentRegularity) (hS : ScaledEmbeddingTangentIdentity) (hP : SpanningSpecializationAlternative2) : PointBoundReduction := by
  intro hSizeAux a G G' hStep hGrowth2 hESpec hRepr hInv σ _ _ r 𝓛 g x V A ρ ha hρ hsize hApprox t
  let z₀ : ArithmeticCore.V.RationalPoint2 ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  have hZValC : z₀.val ∘ 𝓛.c = 𝓛.c := funext fun k => by simp [ArithmeticCore.V.RationalPoint2.val, z₀]
  have het := hIndexJ σ r 𝓛 x V A hApprox
  obtain ⟨K', _, _, x', z', -, hF, hx', hq2, hind, -⟩ := hSizeAux ℚ ℚ 𝓛.γ (σ ⊕ Fin r) z₀ 𝓛.c
    (Finset.univ.map (leftIndexEmbedding 𝓛)) (jacobianMatrix 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [hZValC]; exact het)
  set T := Finset.univ.map (leftIndexEmbedding 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [ArithmeticCore.V.RationalPoint2.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : ℚ, algebraMap ℚ K' q ∈ z'.A ∧ z'.val (algebraMap ℚ K' q) = q := fun q => by
    have := hF q trivial; simpa [ArithmeticCore.V.RationalPoint2.val, z₀] using this
  let ratEmb : ℚ → z'.A := fun q => ⟨algebraMap ℚ K' q, (hq q).1⟩
  have hPhiEmb : ∀ q, z'.φ (ratEmb q) = q := fun q => by rw [hφ]; exact (hq q).2
  have hEvalJac : IsRegularSystemAt T (fun i => subst 𝓛.c (jacobianMatrix 𝓛 i)) x' := by
    refine regular_system_of_subring_specialization z'.A z'.φ 𝓛.c (ratEmb ∘ 𝓛.c) (fun k => rfl) (fun k => hPhiEmb _) T (jacobianMatrix 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← eval_params_vars_eq_aeval_subst2]
    exact hq2 i hi
  have hIndep : AlgebraicIndependent ℚ (x' ∘ leftIndexEmbedding 𝓛) :=
    hind.comp (fun j => ⟨leftIndexEmbedding 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (leftIndexEmbedding 𝓛).injective (congrArg Subtype.val h))
  have hJacDeg : ∀ i, Bounded2 g (jacobianMatrix 𝓛 i) := by
    rintro (i | i)
    · exact PolynomialBoundProperties.bounded_rename25 (hsize.2.1 i) _
    · exact hsize.2.2 i
  obtain ⟨γ', _, c', j, θ, W, B, A', hParamData, hθ, hFrame, hBb, hAStep, hMonic24, hgen⟩ := hRepr g 𝓛.s ℚ K' 𝓛.γ (σ ⊕ Fin r) 𝓛.c
    (leftIndexEmbedding 𝓛) (jacobianMatrix 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 hJacDeg hEvalJac hIndep
  obtain ⟨hEvalZero38, hBelowFind, hB0, hAx⟩ := hgen
  set evalMap := evaluationHom2 (algebraMap ℚ K' ∘ c') x' θ with hThetaAux9
  set ϑ : ℚ := evaluationHom2 c' x θ with hTheta13
  let combinedOffset : γ' → z'.A := fun k => ratEmb (c' k)
  let evalPoint : z'.A := evaluationHom2 combinedOffset xA θ
  have hsub : ∀ P, ((evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalPoint P : z'.A) : K') =
      evalCoeffPoly (algebraMap ℚ K' ∘ c') (x' ∘ leftIndexEmbedding 𝓛) evalMap P := fun P => by
    have h1 := map_evalCoeffPoly5 z'.A.subtype combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalPoint P
    have h2 := map_evalParamsVars4 z'.A.subtype combinedOffset xA θ
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2]; rfl
  have hPhiOffset : z'.φ ∘ combinedOffset = c' := funext fun k => hPhiEmb _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalPoint P) = evalCoeffPoly c' t ϑ P := fun P => by
    rw [map_evalCoeffPoly5, map_evalParamsVars4, hPhiOffset, ← Function.comp_assoc, hxφ]; rfl
  have hEvalZeroImp : ∀ P, evalCoeffPoly (algebraMap ℚ K' ∘ c') (x' ∘ leftIndexEmbedding 𝓛) evalMap P = 0 → evalCoeffPoly c' t ϑ P = 0 := by
    intro P h
    have : evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalPoint P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have hMulRel : ∀ l, evalCoeffPoly c' t ϑ B * x l = evalCoeffPoly c' t ϑ (A' l) := fun l => by
    have : evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalPoint B * xA l = evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalPoint (A' l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAx l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have hWZero : evalCoeffPoly c' t ϑ W = 0 := hEvalZeroImp W hEvalZero38
  have hCastEval : ∀ q, ((evaluationHom2 combinedOffset (xA ∘ leftIndexEmbedding 𝓛) q : z'.A) : K') = evaluationHom2 (algebraMap ℚ K' ∘ c') (x' ∘ leftIndexEmbedding 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, map_evalParamsVars4]; rfl
  have hPhiEval : ∀ q, z'.φ (evaluationHom2 combinedOffset (xA ∘ leftIndexEmbedding 𝓛) q) = evaluationHom2 c' t q := fun q => by
    rw [map_evalParamsVars4, hPhiOffset, ← Function.comp_assoc, hxφ]; rfl
  have hSPos : 1 ≤ 𝓛.height2 := by
    unfold RationalPolynomialData.height2
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => RegularPointHeightFromSmallSolutions.ht_nonneg (𝓛.c k)
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * 𝓛.height2 := hParamData.2.2
  have hsum' : 1 + ∑ k, ht (c' k) ≤ (1 + G g * G g) * 𝓛.height2 := by
    have h1 : ∑ k, ht (c' k) ≤ card γ' * (G g * 𝓛.height2) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hc' k
    have hcard : (card γ' : ℝ) ≤ G g := by exact_mod_cast hParamData.2.1
    have h0 : (0 : ℝ) ≤ G g * 𝓛.height2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have hb := iterated_growth_bounds_of_forward_step hStep g
  have hmono := hStep.1.1
  have hrel : ∀ n b, G g ≤ n → n ≤ G (G g) → UnivariateCoefficientBound n b →
      evalCoeffPoly (algebraMap ℚ K' ∘ c') (x' ∘ leftIndexEmbedding 𝓛) evalMap b ≠ 0 →
      evalCoeffPoly c' t ϑ b = 0 → HasBoundedRelation (G' g) (G' g * 𝓛.height2) t := by
    intro n b hn1 hn2 hb' hbNe hz
    obtain ⟨q, b'', hqb, -, hQbSpec, hQbEval⟩ := hInv n K' γ' (Fin 𝓛.s) _ _ evalMap W b hMonic24 (univariate_coefficient_bound_mono hFrame hn1) hb'
      hEvalZero38 hBelowFind hbNe
    have hqt : evaluationHom2 c' t q = 0 := by
      have e1 : evaluationHom2 combinedOffset (xA ∘ leftIndexEmbedding 𝓛) q = evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalPoint b'' * evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalPoint b :=
        Subtype.ext (by push_cast; rw [hCastEval, hsub, hsub]; exact hQbEval)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, hPhiEval] at e2
    obtain ⟨H, h0, hd, hc, hz'⟩ := small_aux_polynomial_of_specialized_zero hGrowth2 c' hqb hQbSpec hqt
    have hGnLe : G (G n) ≤ G (G (G (G g))) := hmono (hmono hn2)
    refine ⟨H, h0, hd.trans ((hmono hn2).trans hb.2.1), fun α => (hc α).trans ?_, hz'⟩
    calc (G (G n) : ℝ) * (1 + ∑ k, ht (c' k)) ≤ G (G (G (G g))) * ((1 + G g * G g) * 𝓛.height2) :=
          mul_le_mul (by exact_mod_cast hGnLe) hsum'
            (by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => RegularPointHeightFromSmallSolutions.ht_nonneg (c' k); linarith)
            (by positivity)
      _ = ((G (G (G (G g))) * (1 + G g * G g) : ℕ) : ℝ) * 𝓛.height2 := by push_cast; ring
      _ ≤ G' g * 𝓛.height2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) (by linarith)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℚ K').injective
  have hGStep3 := add_two_sq_le_growth6 hStep.1 (G g)
  have hGLe : g ≤ G g := by nlinarith [add_two_sq_le_growth6 hStep.1 g]
  by_cases hAuxBase2 : evalCoeffPoly c' t ϑ B = 0
  · exact Or.inl (hrel (G g) B le_rfl (by nlinarith) hBb hB0 hAuxBase2)
  by_cases hEvalNeZero28 : evalCoeffPoly c' t ϑ (Polynomial.derivative W) = 0
  · exact Or.inl (hrel (2 * G g) _ (by omega) (by nlinarith) (univariate_coefficient_bound_derivative2 hFrame)
      (eval_coeff_poly_derivative_ne_zero _ _ _ hMonic24 hEvalZero38 hBelowFind) hEvalNeZero28)
  right
  have hRepX : ScaledEmbedding.coord2 ⟨W, B, A', hMonic24⟩ c' t ϑ = x :=
    funext fun l => by rw [ScaledEmbedding.coord2, ← hMulRel l, mul_div_cancel_left₀ _ hAuxBase2]
  have hRhoDeg : ∀ i, Bounded2 g (ρ i) := fun i => bounded_of_rename_injective Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : ScaledEmbedding.Regular2 ⟨W, B, A', hMonic24⟩ c' t ϑ := ⟨hWZero, hEvalNeZero28, fun l => by rw [hRepX]; exact hApprox.ne_zero l⟩
  have hRhoZero : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := hq2 (.inr i) (by simp [hT, leftIndexEmbedding])
    simpa [jacobianMatrix, hρ i, aeval_rename] using this
  refine ⟨γ', inferInstance, ⟨W, B, A', hMonic24⟩, c', ϑ, ⟨hParamData.2.1.trans hb.2.2, univariate_coefficient_bound_mono hFrame hb.2.2,
    univariate_coefficient_bound_mono hBb hb.2.2, fun l => univariate_coefficient_bound_mono (hAStep l) hb.2.2,
    fun i => PolynomialBoundProperties.polynomial_bound_mono (le_trans hGLe hb.2.2) (hRhoDeg i)⟩, fun k => (hc' k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.2) (by linarith)),
    is_standard_of_generic_chart _ ρ c' 𝓛.e x' evalMap hIndep hBelowFind hEvalZero38 hB0 hAx hRhoZero, hreg, hRepX,
    ⟨θ, 1, PolynomialBoundProperties.polynomial_bound_mono hb.2.2 hθ, ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by
      simp [ϑ, evaluationHom2, aeval_def]⟩, ?_, ?_⟩
  · refine hS σ r 𝓛 x V A γ' ⟨W, B, A', hMonic24⟩ c' j ϑ hParamData.1 hApprox hreg hRepX ?_
    intro S _ _ t' θ hTheta hThetaAux
    let A₂ : γ' ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B * Polynomial.C (X (.inl k))) A'
    have hRatioEq : (fun l => evalCoeffPoly (algebraMap ℚ K' ∘ c') (x' ∘ leftIndexEmbedding 𝓛) evalMap (A₂ l) /
        evalCoeffPoly (algebraMap ℚ K' ∘ c') (x' ∘ leftIndexEmbedding 𝓛) evalMap B) = Sum.elim (algebraMap ℚ K' ∘ c') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, evalCoeffPoly, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hB0 ⊢
        rw [mul_div_cancel_left₀ _ hB0]; simp [evaluationHom2]
      · simp only [A₂, Sum.elim_inr]; rw [← hAx l, mul_div_cancel_left₀ _ hB0]
    have hMulEq : (fun l => evalCoeffPoly (algebraMap ℚ S ∘ c') t' θ (A₂ l) *
        Ring.inverse (evalCoeffPoly (algebraMap ℚ S ∘ c') t' θ B)) = Sum.elim (algebraMap ℚ S ∘ c')
          (fun l => evalCoeffPoly (algebraMap ℚ S ∘ c') t' θ (A' l) *
            Ring.inverse (evalCoeffPoly (algebraMap ℚ S ∘ c') t' θ B)) := by
      funext l
      rcases l with k | l
      · have hWitness := Ring.mul_inverse_cancel _ hThetaAux
        simp only [A₂, Sum.elim_inl, evalCoeffPoly, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hWitness ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B), mul_assoc, hWitness, mul_one]; simp [evaluationHom2]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (leftIndexEmbedding 𝓛)
      · exact Or.inr hi
      left
      have hNotMem : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have hAevalZero : aeval (Sum.elim (algebraMap ℚ K' ∘ c') x') (rename (Sum.map j id) (jacobianMatrix 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap ℚ K' ∘ c') x' ∘ Sum.map j id = Sum.elim (algebraMap ℚ K' ∘ 𝓛.c) x' := by
          funext l; rcases l with k | l
          · simp [← hParamData.1]
          · rfl
        rw [heq]; exact hq2 i hNotMem
      have hgen : evalCoeffPoly (algebraMap ℚ K' ∘ c') (x' ∘ leftIndexEmbedding 𝓛) evalMap
          (homogeneousSubstitution2 B A₂ (rename (Sum.map j id) (jacobianMatrix 𝓛 i))) = 0 := by
        rw [eval_homogenized_comp _ _ _ _ _ _ hB0, hRatioEq, hAevalZero, mul_zero]
      have h := eval_zero_of_minimal_root_specialization c' hIndep hMonic24 hBelowFind hEvalZero38 hgen t' θ hTheta
      rw [eval_cleared_substitution2 _ _ _ _ _ _ hThetaAux, hMulEq] at h
      exact (hThetaAux.pow _).mul_right_eq_zero.1 h
    · have hgen : evalCoeffPoly (algebraMap ℚ K' ∘ c') (x' ∘ leftIndexEmbedding 𝓛) evalMap
          (A' (leftIndexEmbedding 𝓛 i) - B * Polynomial.C (X (.inr i))) = 0 := by
        have := hAx (leftIndexEmbedding 𝓛 i)
        simp only [evalCoeffPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [evaluationHom2]
      have h := eval_zero_of_minimal_root_specialization c' hIndep hMonic24 hBelowFind hEvalZero38 hgen t' θ hTheta
      simp only [evalCoeffPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have hWitness := Ring.mul_inverse_cancel _ hThetaAux
      simp only [evalCoeffPoly] at hWitness ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, hWitness, one_mul]
      simp [evaluationHom2]
  · intro E _ _ z t₀ htZero h hz hEval hAux
    exact hP a G G' hStep hGrowth2 hInv γ' σ K' 𝓛.s r g ⟨W, B, A', hMonic24⟩ ρ c' (x' ∘ leftIndexEmbedding 𝓛) evalMap t ϑ 𝓛.height2
      ha ⟨hParamData.2.1, hFrame, hBb, hAStep, fun i => PolynomialBoundProperties.polynomial_bound_mono hGLe (hRhoDeg i)⟩ hSPos hc' hIndep
      hEvalZero38 hBelowFind hreg E z t₀ htZero h hz hEval hAux

end PolynomialTransfer
end ArithmeticCore.V.FourPointHypotheses
