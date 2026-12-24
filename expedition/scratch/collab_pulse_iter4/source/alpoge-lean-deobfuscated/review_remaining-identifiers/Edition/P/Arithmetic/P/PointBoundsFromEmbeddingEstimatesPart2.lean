/- Reading edition
Combines specialization, bounded adjunction and embedding estimates to derive point
bounds, using variable renaming and comparisons between successive growth iterates.
-/

import P.Arithmetic.P.PointBoundsVariantAssemblyPart2
import P.Arithmetic.P.ParameterSubstitutionAndMappedSolutionsPart2
import P.Vojta.P.PolynomialBoundsAndClearedEvaluationPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions
open ArithmeticCore.V.FourPointHypotheses.GenericSpecialization ArithmeticCore.V.FourPointHypotheses.PolynomialTransfer
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt height2)
open Fintype (card)

namespace LocalNotation

theorem eval_split_rename_inl {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 c t (rename (Sum.map Sum.inl id) q) = evaluationHom2 (c ∘ Sum.inl) t q := by
  simp only [evaluationHom2, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext l
  rcases l with k | k <;> rfl

theorem eval_univariate_map_rename_inl {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalCoeffPoly c t θ (P.map (rename (Sum.map Sum.inl id)).toRingHom) = evalCoeffPoly (c ∘ Sum.inl) t θ P := by
  have h : (evaluationHom2 c t).comp (rename (Sum.map Sum.inl id) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] _).toRingHom =
      evaluationHom2 (c ∘ Sum.inl) t :=
    RingHom.ext fun q => eval_split_rename_inl c t q
  simp only [evalCoeffPoly, Polynomial.eval₂_map, h]

theorem univariate_bound_map_rename {σ τ : Type} {n : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (f : σ → τ)
    (h : UnivariateCoefficientBound n P) : UnivariateCoefficientBound n (P.map (rename f).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact PolynomialBoundProperties.bounded_rename25 (h.2 k) f⟩

theorem has_small_aux_polynomial_mono5 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : HasBoundedRelation e r t) (he : e ≤ e') (hr : r ≤ r') : HasBoundedRelation e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem scaled_embedding_size_mono {γ σ : Type} [Fintype γ] {s r n n' : ℕ} {𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (h : 𝒮.Size2 ρ n) (hn : n ≤ n') : 𝒮.Size2 ρ n' :=
  ⟨h.1.trans hn, univariate_coefficient_bound_mono h.2.1 hn, univariate_coefficient_bound_mono h.2.2.1 hn, fun l => univariate_coefficient_bound_mono (h.2.2.2.1 l) hn,
    fun i => PolynomialBoundProperties.polynomial_bound_mono hn (h.2.2.2.2 i)⟩

theorem iterate_add_two_sq_le_next {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (g i : ℕ) : (G^[i] g + 2) ^ 2 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact add_two_sq_le_growth6 hG _

theorem iterate_growth_mono {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  (monotone_nat_of_le_succ (f := fun i => G^[i] g) fun n => by nlinarith [iterate_add_two_sq_le_next hG g n]) h

theorem mul_iterates_le_iterate_succ {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (g : ℕ) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    G^[i] g * G^[j] g ≤ G^[k + 1] g := by
  have h1 := iterate_growth_mono hG g hi
  have h2 := iterate_growth_mono hG g hj
  have h3 := iterate_add_two_sq_le_next hG g k
  nlinarith [Nat.mul_le_mul h1 h2]

theorem mul_affine_le_of_mul_le {p q U h k : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) (hpq : p * q ≤ U) (hh : 1 ≤ h) (hk : 0 ≤ k) :
    p * (q * h + k) ≤ U * (h + k) := by
  have e1 : p * k ≤ p * q * k := by nlinarith [mul_le_mul_of_nonneg_left hq hp]
  have e2 : p * q * (h + k) ≤ U * (h + k) := mul_le_mul_of_nonneg_right hpq (by linarith)
  nlinarith

end LocalNotation

open LocalNotation

theorem point_bounds_from_hypotheses : PointBoundsFromHypotheses := by
  intro hMapMem hES hRatio hV hBound hS exists_embedding_data hGrowthInput hEmbeddingStep hSizeAux a G G' hOcticSplit hGrowth2 _ hRepr hInv hFH F _ _ σ _ _ r 𝓛 c₀ g x V A ρ ha
    hρ hsize hBound27 t
  have hG := hOcticSplit.1
  let z₀ : ArithmeticCore.V.RationalPoint2 F F := ⟨⊤, (⊤ : Subring F).subtype⟩
  have hValComp : z₀.val ∘ c₀ = c₀ := funext fun k => by simp [ArithmeticCore.V.RationalPoint2.val, z₀]
  have het := hBound F σ r 𝓛 c₀ x V A hBound27
  obtain ⟨K', _, _, x', z', -, hF, hx', hzSpec, hind, -⟩ := hSizeAux F F 𝓛.γ (σ ⊕ Fin r) z₀ c₀
    (Finset.univ.map (leftIndexEmbedding 𝓛)) (jacobianMatrix 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [hValComp]; exact het)
  set T := Finset.univ.map (leftIndexEmbedding 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [ArithmeticCore.V.RationalPoint2.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : F, algebraMap F K' q ∈ z'.A ∧ z'.val (algebraMap F K' q) = q := fun q => by
    have := hF q trivial; simpa [ArithmeticCore.V.RationalPoint2.val, z₀] using this
  let algMapA : F → z'.A := fun q => ⟨algebraMap F K' q, (hq q).1⟩
  have hPhiEmb : ∀ q, z'.φ (algMapA q) = q := fun q => by rw [hφ]; exact (hq q).2
  have hRel : IsRegularSystemAt T (fun i => subst c₀ (jacobianMatrix 𝓛 i)) x' := by
    refine hES F 𝓛.γ (σ ⊕ Fin r) K' z'.A z'.φ c₀ (algMapA ∘ c₀) (fun k => rfl) (fun k => hPhiEmb _) T (jacobianMatrix 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← MappedSolutionTransfer.eval_split_eq_aeval_subst2]
    exact hzSpec i hi
  have hAlgIndep : AlgebraicIndependent F (x' ∘ leftIndexEmbedding 𝓛) :=
    hind.comp (fun j => ⟨leftIndexEmbedding 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (leftIndexEmbedding 𝓛).injective (congrArg Subtype.val h))
  have hJacDeg : ∀ i, Bounded2 g (jacobianMatrix 𝓛 i) := by
    rintro (i | i)
    · exact PolynomialBoundProperties.bounded_rename25 (hsize.2.1 i) _
    · exact hsize.2.2 i
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨γ', _, c', j, θ, W, B, A', hParamData, hθ, hFrame, hBb, hAStep, hMon, hgen⟩ := hRepr g 𝓛.s F K' 𝓛.γ (σ ⊕ Fin r) c₀
    (leftIndexEmbedding 𝓛) (jacobianMatrix 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 hJacDeg hRel hAlgIndep
  obtain ⟨hGenFst, hGenSnd, hB0, hAx⟩ := hgen
  set evalMap := evaluationHom2 (algebraMap F K' ∘ c') x' θ with hThetaAux9
  have hHeightPos : 1 ≤ height2 c₀ := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => Main7.SubstMap.RegularPointHeightFromSmallSolutions.ht_nonneg (c₀ k)
    simp only [height2]
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * height2 c₀ := hParamData.2.2
  have hgLeG : g ≤ G g := by nlinarith [add_two_sq_le_growth6 hG g]
  have hGLower : 1 ≤ G g := by nlinarith [add_two_sq_le_growth6 hG g]
  have hH : 1 ≤ (G g : ℝ) * height2 c₀ := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast hGLower
    nlinarith
  obtain ⟨δ, _, d, W₁, embeddingData, hδ, hDeltaSpec8, hd, hWOneRelation, hWOneRel, hEmbed⟩ := exists_embedding_data a G hG hGrowth2 hFH F K' γ' 𝓛.s (G g) c'
    (x' ∘ leftIndexEmbedding 𝓛) evalMap W (G g * height2 c₀) hsa hParamData.2.1 hMon hFrame hH hc' hAlgIndep hGenFst hGenSnd
  set c'' : γ' ⊕ δ → F := Sum.elim c' d with hRep13
  set B₁ := B.map (rename (Sum.map Sum.inl id) : MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] _).toRingHom with hB₁
  set A₁ := fun l => (A' l).map (rename (Sum.map Sum.inl id) :
    MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ).toRingHom with hA₁
  set θ₁ : MvPolynomial ((γ' ⊕ δ) ⊕ (σ ⊕ Fin r)) ℤ := rename (Sum.map Sum.inl id) θ with hθ₁
  have hThetaEval7 : evaluationHom2 (algebraMap F K' ∘ c'') x' θ₁ = evalMap := by
    rw [hθ₁, eval_split_rename_inl]; rfl
  have hDenEvalNeZero : evalCoeffPoly (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) evalMap B₁ ≠ 0 := by
    rw [hB₁, eval_univariate_map_rename_inl]; exact hB0
  have hScaledCoords : ∀ l, evalCoeffPoly (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) evalMap B₁ * x' l =
      evalCoeffPoly (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) evalMap (A₁ l) := fun l => by
    rw [hB₁, hA₁, eval_univariate_map_rename_inl, eval_univariate_map_rename_inl]; exact hAx l
  set ϑ : F := evaluationHom2 c'' x θ₁ with hTheta13
  let combinedOffset : γ' ⊕ δ → z'.A := fun k => algMapA (c'' k)
  let evalTheta : z'.A := evaluationHom2 combinedOffset xA θ₁
  have hsub : ∀ P, ((evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalTheta P : z'.A) : K') =
      evalCoeffPoly (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) evalMap P := fun P => by
    have h1 := map_evalCoeffPoly5 z'.A.subtype combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalTheta P
    have h2 := map_evalParamsVars4 z'.A.subtype combinedOffset xA θ₁
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2, ← hThetaEval7]; rfl
  have hPhiComp : z'.φ ∘ combinedOffset = c'' := funext fun k => hPhiEmb _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalTheta P) = evalCoeffPoly c'' t ϑ P := fun P => by
    rw [map_evalCoeffPoly5, map_evalParamsVars4, hPhiComp, ← Function.comp_assoc, hxφ]; rfl
  have hEvalImp : ∀ P, evalCoeffPoly (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) evalMap P = 0 → evalCoeffPoly c'' t ϑ P = 0 := by
    intro P h
    have : evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalTheta P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have hRelation : ∀ l, evalCoeffPoly c'' t ϑ B₁ * x l = evalCoeffPoly c'' t ϑ (A₁ l) := fun l => by
    have : evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalTheta B₁ * xA l = evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalTheta (A₁ l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hScaledCoords l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have hWOneZero : evalCoeffPoly c'' t ϑ W₁ = 0 := hEvalImp W₁ hWOneRelation
  have hEvalCoe : ∀ q, ((evaluationHom2 combinedOffset (xA ∘ leftIndexEmbedding 𝓛) q : z'.A) : K') = evaluationHom2 (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, map_evalParamsVars4]; rfl
  have hPhiEval : ∀ q, z'.φ (evaluationHom2 combinedOffset (xA ∘ leftIndexEmbedding 𝓛) q) = evaluationHom2 c'' t q := fun q => by
    rw [map_evalParamsVars4, hPhiComp, ← Function.comp_assoc, hxφ]; rfl
  have h12 : G g ≤ G (G g) := iterate_growth_mono hG g (i := 1) (j := 2) (by norm_num)
  have h23 : (G (G g) + 2) ^ 2 ≤ G^[3] g := iterate_add_two_sq_le_next hG g 2
  have h2n : 2 * G (G g) ≤ G^[3] g := by nlinarith
  have hCardLe : card (γ' ⊕ δ) ≤ G^[3] g := by
    rw [Fintype.card_sum]
    have : card γ' ≤ G g := hParamData.2.1
    nlinarith
  have hHeightLe : ∀ k, ht (c'' k) ≤ G^[5] g * height2 c₀ := by
    have hGLeFive : G g ≤ G^[5] g := iterate_growth_mono hG g (i := 1) (j := 5) (by norm_num)
    have hGMulLeFive : G^[3] (G g) * G g ≤ G^[5] g := mul_iterates_le_iterate_succ hG g (i := 4) (j := 1) (k := 4) (by norm_num)
      (by norm_num)
    rintro (k | k)
    · calc ht (c'' (.inl k)) = ht (c' k) := rfl
        _ ≤ G g * height2 c₀ := hc' k
        _ ≤ G^[5] g * height2 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hGLeFive) (by linarith)
    · calc ht (c'' (.inr k)) = ht (d k) := rfl
        _ ≤ G^[3] (G g) * (G g * height2 c₀) := hd k
        _ = ((G^[3] (G g) * G g : ℕ) : ℝ) * height2 c₀ := by push_cast; ring
        _ ≤ G^[5] g * height2 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hGMulLeFive) (by linarith)
  have hsum : 1 + ∑ k, ht (c'' k) ≤ ((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * height2 c₀ := by
    have h1 : ∑ k, ht (c'' k) ≤ card (γ' ⊕ δ) * (G^[5] g * height2 c₀) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hHeightLe k
    have hcard : (card (γ' ⊕ δ) : ℝ) ≤ G^[3] g := by exact_mod_cast hCardLe
    have h0 : (0 : ℝ) ≤ G^[5] g * height2 c₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have hGNineLe : G^[9] g ≤ G' g := hOcticSplit.2 g
  have hGSevenLeNine : G^[7] g ≤ G^[9] g := iterate_growth_mono hG g (by norm_num)
  have hrel : ∀ b, UnivariateCoefficientBound (2 * G (G g)) b → evalCoeffPoly (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) evalMap b ≠ 0 →
      evalCoeffPoly c'' t ϑ b = 0 → HasBoundedRelation (G' g) (G' g * height2 c₀) t := by
    intro b hb' hbBound hz
    obtain ⟨q, b'', hqb, -, hqSpec, hDecomp⟩ := hInv (2 * G (G g)) K' (γ' ⊕ δ) (Fin 𝓛.s) _ _ evalMap W₁ b embeddingData
      (univariate_coefficient_bound_mono hDeltaSpec8 (by omega)) hb' hWOneRelation hWOneRel hbBound
    have hqt : evaluationHom2 c'' t q = 0 := by
      have e1 : evaluationHom2 combinedOffset (xA ∘ leftIndexEmbedding 𝓛) q = evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalTheta b'' * evalCoeffPoly combinedOffset (xA ∘ leftIndexEmbedding 𝓛) evalTheta b :=
        Subtype.ext (by push_cast; rw [hEvalCoe, hsub, hsub]; exact hDecomp)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, hPhiEval] at e2
    have hR := hRatio G hGrowth2 F (γ' ⊕ δ) K' 𝓛.s _ c'' (x' ∘ leftIndexEmbedding 𝓛) q t hqb hqSpec hqt
    have hGFourBound : G (2 * G (G g)) ≤ G^[4] g := hG.1 h2n
    have hGFiveBound : G (G (2 * G (G g))) ≤ G^[5] g := hG.1 hGFourBound
    have hGMulLeSix : G^[3] g * G^[5] g ≤ G^[6] g := mul_iterates_le_iterate_succ hG g (by norm_num) (by norm_num)
    have hGFiveLeSix : G^[5] g ≤ G^[6] g := iterate_growth_mono hG g (by norm_num)
    have hSqLeSeven : (G^[6] g + 2) ^ 2 ≤ G^[7] g := iterate_add_two_sq_le_next hG g 6
    have hN : G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ G' g := by
      calc G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ (G^[6] g + 2) * (G^[6] g + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ G' g := by nlinarith
    refine has_small_aux_polynomial_mono5 hR ?_ ?_
    · have : G^[4] g ≤ G^[9] g := iterate_growth_mono hG g (by norm_num)
      omega
    · calc (G (G (2 * G (G g))) : ℝ) * (1 + ∑ k, ht (c'' k))
          ≤ G (G (2 * G (G g))) * (((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * height2 c₀) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = ((G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) : ℕ) : ℝ) * height2 c₀ := by push_cast; ring
        _ ≤ G' g * height2 c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by linarith)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap F K').injective
  have hBCoeffBound : UnivariateCoefficientBound (G g) B₁ := univariate_bound_map_rename _ hBb
  have hACoeffBound : ∀ l, UnivariateCoefficientBound (G g) (A₁ l) := fun l => univariate_bound_map_rename _ (hAStep l)
  by_cases hAuxBase2 : evalCoeffPoly c'' t ϑ B₁ = 0
  · exact Or.inl (hrel B₁ (univariate_coefficient_bound_mono hBCoeffBound (by omega)) hDenEvalNeZero hAuxBase2)
  by_cases hEvalNeZero28 : evalCoeffPoly c'' t ϑ (Polynomial.derivative W₁) = 0
  · exact Or.inl (hrel _ (univariate_coefficient_bound_derivative2 hDeltaSpec8) (eval_coeff_poly_derivative_ne_zero _ _ _ embeddingData hWOneRelation hWOneRel) hEvalNeZero28)
  right
  have hReconstruct : ScaledEmbedding.coord2 ⟨W₁, B₁, A₁, embeddingData⟩ c'' t ϑ = x :=
    funext fun l => by rw [ScaledEmbedding.coord2, ← hRelation l, mul_div_cancel_left₀ _ hAuxBase2]
  have hRhoDeg : ∀ i, Bounded2 g (ρ i) := fun i => bounded_of_rename_injective Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : ScaledEmbedding.Regular2 ⟨W₁, B₁, A₁, embeddingData⟩ c'' t ϑ := ⟨hWOneZero, hEvalNeZero28, fun l => by rw [hReconstruct]; exact hBound27.ne_zero l⟩
  have hRhoZero : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := hzSpec (.inr i) (by simp [hT, leftIndexEmbedding])
    simpa [jacobianMatrix, hρ i, aeval_rename] using this
  have h1 : G g ≤ G^[3] g := iterate_growth_mono hG g (i := 1) (j := 3) (by norm_num)
  have hEmbeddingSize : ScaledEmbedding.Size2 ⟨W₁, B₁, A₁, embeddingData⟩ ρ (G^[3] g) :=
    ⟨hCardLe, univariate_coefficient_bound_mono hDeltaSpec8 (by omega), univariate_coefficient_bound_mono hBCoeffBound h1, fun l => univariate_coefficient_bound_mono (hACoeffBound l) h1,
      fun i => PolynomialBoundProperties.polynomial_bound_mono (by omega) (hRhoDeg i)⟩
  have h3 : G^[3] g ≤ G' g := (iterate_growth_mono hG g (by norm_num)).trans hGNineLe
  have h5 : G^[5] g ≤ G' g := (iterate_growth_mono hG g (by norm_num)).trans hGNineLe
  refine ⟨γ' ⊕ δ, inferInstance, ⟨W₁, B₁, A₁, embeddingData⟩, c'', ϑ, scaled_embedding_size_mono hEmbeddingSize h3, fun k => (hHeightLe k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by linarith)),
    hV F (γ' ⊕ δ) σ K' 𝓛.s r ⟨W₁, B₁, A₁, embeddingData⟩ ρ c'' 𝓛.e x' evalMap hAlgIndep hWOneRel hWOneRelation hDenEvalNeZero hScaledCoords hRhoZero, hreg, hReconstruct,
    ⟨θ₁, 1, PolynomialBoundProperties.polynomial_bound_mono (h1.trans h3) (PolynomialBoundProperties.bounded_rename25 hθ _),
      ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by simp [ϑ, evaluationHom2, aeval_def]⟩, ?_, ?_⟩
  ·
    refine hS F σ r 𝓛 c₀ x V A (γ' ⊕ δ) ⟨W₁, B₁, A₁, embeddingData⟩ c'' (Sum.inl ∘ j) ϑ hParamData.1 hBound27 hreg hReconstruct ?_
    intro S _ _ t' θ' hTheta hTRel
    let A₂ : (γ' ⊕ δ) ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B₁ * Polynomial.C (X (.inl k))) A₁
    have hRatioEq : (fun l => evalCoeffPoly (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) evalMap (A₂ l) /
        evalCoeffPoly (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) evalMap B₁) = Sum.elim (algebraMap F K' ∘ c'') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, evalCoeffPoly, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hDenEvalNeZero ⊢
        rw [mul_div_cancel_left₀ _ hDenEvalNeZero]; simp [evaluationHom2]
      · simp only [A₂, Sum.elim_inr]; rw [← hScaledCoords l, mul_div_cancel_left₀ _ hDenEvalNeZero]
    have hScaledEq : (fun l => evalCoeffPoly (algebraMap F S ∘ c'') t' θ' (A₂ l) *
        Ring.inverse (evalCoeffPoly (algebraMap F S ∘ c'') t' θ' B₁)) = Sum.elim (algebraMap F S ∘ c'')
          (fun l => evalCoeffPoly (algebraMap F S ∘ c'') t' θ' (A₁ l) *
            Ring.inverse (evalCoeffPoly (algebraMap F S ∘ c'') t' θ' B₁)) := by
      funext l
      rcases l with k | l
      · have hWitness := Ring.mul_inverse_cancel _ hTRel
        simp only [A₂, Sum.elim_inl, evalCoeffPoly, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hWitness ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B₁), mul_assoc, hWitness, mul_one]; simp [evaluationHom2]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (leftIndexEmbedding 𝓛)
      · exact Or.inr hi
      left
      have hNotMem : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have hAevalZero : aeval (Sum.elim (algebraMap F K' ∘ c'') x') (rename (Sum.map (Sum.inl ∘ j) id) (jacobianMatrix 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap F K' ∘ c'') x' ∘ Sum.map (Sum.inl ∘ j) id =
            Sum.elim (algebraMap F K' ∘ c₀) x' := by
          funext l; rcases l with k | l
          · simp [c'', ← hParamData.1]
          · rfl
        rw [heq]; exact hzSpec i hNotMem
      have hgen : evalCoeffPoly (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) evalMap
          (homogeneousSubstitution2 B₁ A₂ (rename (Sum.map (Sum.inl ∘ j) id) (jacobianMatrix 𝓛 i))) = 0 := by
        rw [eval_homogenized_comp _ _ _ _ _ _ hDenEvalNeZero, hRatioEq, hAevalZero, mul_zero]
      have h := hMapMem F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ leftIndexEmbedding 𝓛) evalMap W₁ _ hAlgIndep embeddingData hWOneRel hWOneRelation hgen t' θ' hTheta
      rw [eval_cleared_substitution2 _ _ _ _ _ _ hTRel, hScaledEq] at h
      exact (hTRel.pow _).mul_right_eq_zero.1 h
    · have hgen : evalCoeffPoly (algebraMap F K' ∘ c'') (x' ∘ leftIndexEmbedding 𝓛) evalMap
          (A₁ (leftIndexEmbedding 𝓛 i) - B₁ * Polynomial.C (X (.inr i))) = 0 := by
        have := hScaledCoords (leftIndexEmbedding 𝓛 i)
        simp only [evalCoeffPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [evaluationHom2]
      have h := hMapMem F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ leftIndexEmbedding 𝓛) evalMap W₁ _ hAlgIndep embeddingData hWOneRel hWOneRelation hgen t' θ' hTheta
      simp only [evalCoeffPoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have hWitness := Ring.mul_inverse_cancel _ hTRel
      simp only [evalCoeffPoly] at hWitness ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, hWitness, one_mul]
      simp [evaluationHom2]
  ·
    intro E _ _ z t₀ hE h hz hzProp hzAux
    have hHeightProd : 1 ≤ (G^[5] g : ℝ) * height2 c₀ := by
      have : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast hGLower.trans (iterate_growth_mono hG g (i := 1) (j := 5) (by norm_num))
      nlinarith
    rcases hEmbeddingStep hMapMem a G hG (hGrowthInput hMapMem a G hG hInv hGrowth2) F (γ' ⊕ δ) σ 𝓛.s r (G^[3] g) ⟨W₁, B₁, A₁, embeddingData⟩ ρ c'' t ϑ
        (G^[5] g * height2 c₀) K' (x' ∘ leftIndexEmbedding 𝓛) evalMap ha hEmbeddingSize hHeightProd hHeightLe hreg hAlgIndep hWOneRelation hEmbed E z t₀ hE h hz hzProp
        hzAux with hR | hR
    · left
      have h7 : G^[4] (G^[3] g) = G^[7] g := (Function.iterate_add_apply G 4 3 g).symm
      have hGMulLeEight : G^[7] g * G^[5] g ≤ G^[8] g := mul_iterates_le_iterate_succ hG g (by norm_num) (by norm_num)
      have hGEightLeNine : G^[8] g ≤ G^[9] g := iterate_growth_mono hG g (by norm_num)
      refine has_small_aux_polynomial_mono5 hR (by rw [h7]; omega) ?_
      rw [h7]
      have hGFiveGeOne : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast hGLower.trans (iterate_growth_mono hG g (i := 1) (j := 5) (by norm_num))
      have hIterateProdLe : ((G^[7] g : ℕ) : ℝ) * G^[5] g ≤ G' g := by exact_mod_cast hGMulLeEight.trans (hGEightLeNine.trans hGNineLe)
      exact mul_affine_le_of_mul_le (Nat.cast_nonneg _) hGFiveGeOne hIterateProdLe hHeightPos (abs_nonneg h)
    · exact Or.inr hR

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
