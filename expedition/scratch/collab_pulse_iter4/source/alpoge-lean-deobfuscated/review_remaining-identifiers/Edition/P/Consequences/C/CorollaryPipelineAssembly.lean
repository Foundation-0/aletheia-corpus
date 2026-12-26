/- Reading edition
Packages the chain of reductions as a structure of hypotheses, checks a sample
configuration, and combines its fields with growth function estimates to derive the planar
point bounds and quantitative integral and Thue bounds.
-/

module
public import P.Consequences.S.SymmetricExcessReductionParameters
public import P.Consequences.Q.QuantitativeRationalDistanceReductions
public import P.Vojta.G.GrowthIterationAndJumpClosure

public section

namespace ArithmeticResults.HyperellipticHeights

open Polynomial ArithmeticResults.QuadraticModelGenusFormula ArithmeticResults.Curves2 ArithmeticResults.ConjugateSquareBounds ArithmeticResults.RelativeHeightBounds ArithmeticCore.V.Vojta

theorem sample_admissible_configuration :
    HasGeneralPositionPoints (X ^ 2 - C X : ℚ[X][X]) ![((1 : ℚ), (1 : ℚ)), (4, 2)] := by
  have hDegTwo : (X ^ 2 - C X : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  have hRootProp : ∀ x : ℚ, x ≠ 0 → HasGoodFiber (X ^ 2 - C X : ℚ[X][X]) x := fun x hx => by
    have hMapEval : (X ^ 2 - C X : ℚ[X][X]).map (evalRingHom x) = X ^ 2 - C x := by simp
    rw [HasGoodFiber, hMapEval, hDegTwo]
    exact ⟨natDegree_X_pow_sub_C, separable_X_pow_sub_C x (by norm_num) hx⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨by simp [evalEval_pow, evalEval_C], hRootProp _ (by norm_num)⟩
    · exact ⟨by simp [evalEval_pow, evalEval_C]; norm_num, hRootProp _ (by norm_num)⟩
  · fin_cases i <;> fin_cases j <;> simp_all [evalEval_pow, evalEval_C] <;> norm_num

theorem RationalDistanceStructureAt.mono {N N' : ℕ} (h : RationalDistanceStructureAt N) (hN : N ≤ N') :
    RationalDistanceStructureAt N' := fun S hS hlt =>
  h S hS (lt_of_le_of_lt (by exact_mod_cast hN) hlt)

theorem GeneralPositionBoundAt.mono {N N' : ℕ} (h : GeneralPositionBoundAt N) (hN : N ≤ N') :
    GeneralPositionBoundAt N' := fun S hS h₃ h₄ =>
  (h S hS h₃ h₄).trans (by exact_mod_cast hN)

structure CorollaryPipeline : Prop where
  patchState : ∀ B m t R C : ℕ, B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 →
    QuantitativeSmallExcessSelection (m ^ 2) 2 t R C → SmallHeightCoverAt B (m ^ 2) (2 * m) R (C + 10)
  frameNormalizedBound : ∀ B M n R C : ℕ, SmallHeightCoverAt B M n R C → QuantitativePolynomialCover B n (coverCardinalityBound M R C)
  square_point_bound : ∀ n d U : ℕ, CurvePointCountBound (4 * (4 * n + 1) ^ 3) d U →
    QuantitativeCurveSquareBound n d (squareProductBound n U)
  cluster : ∀ B n N N' : ℕ, QuantitativePolynomialCover B n N → QuantitativeCurveSquareBound n 2 N' →
    QuantitativeQuadraticFieldBound B (N + 2 * n * (B + N') + 1)
  stepUp : ∀ B : ℕ, SexticGenusTwoPointBound B → LineOrCircleExtension (B + 2)
  toRationalDistanceStructure : ∀ B N : ℕ, QuantitativeQuadraticFieldBound B N → LineOrCircleExtension B → RationalDistanceStructureAt (B + N + 1)
  toGeneralPositionBound : ∀ N : ℕ, RationalDistanceStructureAt N → GeneralPositionBoundAt (N + 7)

theorem CorollaryPipeline.plane_bound_of_pipeline (h : CorollaryPipeline) {R C : ℕ → ℕ → ℕ} {U : ℕ → ℕ} {B : ℕ}
    (hE : ∀ M t, 0 < M → QuantitativeSmallExcessSelection M 2 t (R M t) (C M t))
    (hU : ∀ c, CurvePointCountBound c 2 (U c)) (hB : SexticGenusTwoPointBound B) :
    RationalDistanceStructureAt (shiftedCountingBound R C U B) := by
  have hm : 10200 ≤ enlargedSize (B + 2) := Nat.le_add_left _ _
  have hlt : B + 2 < enlargedSize (B + 2) ^ 2 :=
    lt_of_lt_of_le (by simp [enlargedSize]) (Nat.le_self_pow two_ne_zero _)
  exact h.toRationalDistanceStructure _ _ (h.cluster _ _ _ _ (h.frameNormalizedBound _ _ _ _ _ (h.patchState _ _ _ _ _ hlt hm
    (Nat.le_succ _) (hE _ _ (by omega)))) (h.square_point_bound _ _ _ (hU _))) (h.stepUp B hB)

theorem exists_uniform_place_count (h : DegreeUniformPlaceBound) (c d : ℕ) : ∃ U, CurvePointCountBound c d U := by
  choose! U hU using fun g (hg : 2 ≤ g) => h g hg d
  refine ⟨∑ g ∈ Finset.range (c + 1), U g, fun F _ _ hF K _ _ hK h₂ hc => ?_⟩
  refine (hU _ h₂ F hF K hK rfl).trans ?_
  exact_mod_cast Finset.single_le_sum (f := U) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))

theorem CorollaryPipeline.integral_thue_of_pipeline (h : CorollaryPipeline) (hExistsParams : VojtaFromSharpError)
    (hSum5 : ∀ M d t n C : ℕ, VojtaInequalityAt M ((4 * M + 3) * (t + 1)) d t n C →
      QuantitativeSmallExcessSelection M d t (n + M) (4 * M ^ 2 + C)) : ConjugateSquareBounds.IntegralAndThueCorollaries := by
  intro hP hH hU
  choose n C hParamSpec7 using fun M t => hExistsParams hP M ((4 * M + 3) * (t + 1)) 2 t
  choose U hU using fun c => exists_uniform_place_count hU c 2
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  have key := h.plane_bound_of_pipeline (fun M t _ => hSum5 M 2 t _ _ (hParamSpec7 M t)) hU
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq
  exact ⟨⟨_, key⟩, ⟨_, h.toGeneralPositionBound _ key⟩⟩

theorem count_le_iterate_ninety {G : ℕ → ℕ} (h : Good G) : countingBoundFromGrowth G + 7 ≤ G^[90] 0 := by
  have num : ∀ {i n : ℕ}, n ≤ 10 ^ 9 → 3 ≤ i → n ≤ G^[i] 0 := fun hn hi =>
    h.up (hn.trans (h.billion_le_growth_iterate_three 0)) hi
  have hB : G 7 + 2 ≤ G^[5] 0 := h.val_add_le (h.growth_le_step (num (by norm_num) le_rfl))
    (num (by norm_num) (by norm_num))
  have hm : enlargedSize (G 7 + 2) ≤ G^[6] 0 := h.val_add_le hB (num (by norm_num) (by norm_num))
  unfold countingBoundFromGrowth shiftedCountingBound combinedCountingBound coverCardinalityBound squareProductBound quadraticHeightCount
    excessComplexity auxiliaryThreshold
  beta_reduce
  generalize enlargedSize (G 7 + 2) = m at hm
  generalize G 7 + 2 = B at hB
  repeat' first
    | (with_reducible apply h.up hm; omega) | (with_reducible apply h.up hB; omega)
    | (apply num <;> omega)
    | with_reducible first | apply h.val_add_le | apply h.val_prod_le_add | apply h.twice_pow_le | apply h.growth_le_step

theorem CorollaryPipeline.plane_bounds_of_growth (h : CorollaryPipeline) (hSum5 : ParameterizedExcessEstimate)
    (hPlaneGrowth : ∀ G : ℕ → ℕ, UniformAffineZeroCountBound G → SexticGenusTwoPointBound (G 7)) {G : ℕ → ℕ}
    (hG : Monotone G) (hF : BoundedDegreeDenseHeightBound G) (hD : UniformPointCountBound G)
    (hP : UniformAffineZeroCountBound G) :
    RationalDistanceStructureAt (countingBoundFromGrowth G) ∧ GeneralPositionBoundAt (countingBoundFromGrowth G + 7) := by
  have key : RationalDistanceStructureAt (countingBoundFromGrowth G) :=
    h.plane_bound_of_pipeline (fun M t hM => hSum5 G M t hM hF)
      (fun c F _ _ hF K _ _ hK h₂ hc => (hD F K hK h₂).trans
        (by exact_mod_cast hG (by omega))) (hPlaneGrowth G hP)
  exact ⟨key, h.toGeneralPositionBound _ key⟩

theorem CorollaryPipeline.plane_bounds_of_lift (h : CorollaryPipeline) (hSum5 : ParameterizedExcessEstimate)
    (hPlaneGrowth : ∀ G : ℕ → ℕ, UniformAffineZeroCountBound G → SexticGenusTwoPointBound (G 7)) {G G' : ℕ → ℕ}
    (hL : Lift G G') (hF : BoundedDegreeDenseHeightBound G) (hD : UniformPointCountBound G)
    (hP : UniformAffineZeroCountBound G) :
    ConjugateSquareBounds.RationalDistanceStructureAt (G' 0) ∧ ConjugateSquareBounds.GeneralPositionBoundAt (G' 0) := by
  obtain ⟨h₁, h₂⟩ := h.plane_bounds_of_growth hSum5 hPlaneGrowth hL.1.1 hF hD hP
  have hle := (hL.1.up (count_le_iterate_ninety hL.1) (by norm_num)).trans (hL.2 0)
  exact ⟨h₁.mono (by omega), h₂.mono hle⟩

theorem CorollaryPipeline.quantitative_bounds_of_pipeline (h : CorollaryPipeline) (hSum5 : ParameterizedExcessEstimate)
    (hPlaneGrowth : ∀ G : ℕ → ℕ, UniformAffineZeroCountBound G → SexticGenusTwoPointBound (G 7)) :
    ConjugateSquareBounds.QuantitativeIntegralAndThueBounds := fun _ _ hArg hF hD hP =>
  h.plane_bounds_of_lift hSum5 hPlaneGrowth
    ⟨hArg.1, fun b => (hArg.1.iterate_le_jump (hArg.1.add_le_iterate 99 b |>.trans' (by omega))).trans
      (hArg.2 b)⟩ hF hD hP

end ArithmeticResults.HyperellipticHeights
