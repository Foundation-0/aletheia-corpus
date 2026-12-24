/- Reading edition
Constructs an injective height-bounded integer transition matrix advancing the joint
filtration submodule by one step from a block sum and proves that evaluation at (0, 1)
preserves its image across the step.
-/

module

public import P.ZeroEstimates.S.SupportIntersectionDimensionBounds
public import P.ZeroEstimates.S.SlotMatrixSubmoduleRecursion

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates SlotMatrix

theorem exists_step_transition_matrix {A : ArithmeticModel} {k : ℕ} (hk : 1 ≤ k) (E : ArithmeticModel.IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : IsCommonStepApproximation E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    ∃ embeddingMatrix : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ, Function.Injective embeddingMatrix.mulVec ∧
      entriesBoundedBy (intMatrixCast ℚ embeddingMatrix) ((2 * E.H) ^ (e + ∑ v, s v - 1)) ∧
      ArithmeticModel.mapIntMatrix embeddingMatrix (ArithmeticModel.blockSum2 (jointVertexSub E s n e)
        (LocalModels.productSub fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
        jointVertexSub E s (n + 1) (e + ∑ v, s v) := by
  exact ⟨sylvesterBlockMatrix E s e, slot_matrix_mul_vec_injective E h₀ he, slot_matrix_entries_bounded E hk he, commutant_blockSum_eq E h₀ hW n he⟩

theorem map_eval_row_sections_succ_eq {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : IsCommonStepApproximation E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubmoduleModel.Sub.map (LocalModels.evalRow ((0 : ℚ), (1 : ℚ)) (e + ∑ v, s v)) (jointVertexSub E s (n + 1) (e + ∑ v, s v)) =
      SubmoduleModel.Sub.map (LocalModels.evalRow ((0 : ℚ), (1 : ℚ)) e) (jointVertexSub E s n e) := by
  have he0 : 0 < e := by omega
  have hEAddSumPos : 0 < e + ∑ v, s v := by omega
  have hc := coeff_zero_ne_zero2 E h₀ (s := s)
  apply le_antisymm
  · rw [← commutant_blockSum_eq E h₀ hW n he, ArithmeticModel.mapIntMatrix, SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
    intro z hz
    rw [SubmoduleModel.Sub.mem_prod2] at hz
    rw [SubmoduleModel.Sub.mem_comap2, arithmeticAction_mul_apply, action_sylvesterBlock_split, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [evalRow_zero_one hEAddSumPos, eval_coeff_zero_smul _ he0 hEAddSumPos]
      refine SubmoduleModel.Sub.mem_map2.2 ⟨(jointLinearProduct E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, evalRow_zero_one he0]
      funext u
      simp
    · have hy := mem_shift_of_mem E hW n p ((LocalModels.mem_sigmaTensor_iff _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((blockPoly s e (vertexRow E) p).coeff 0) (SubmoduleModel.Sub.le_iff_pointwise.1 (le_map_evalRow E h₀ hW n he) hy)
      rw [evalRow_zero_one hEAddSumPos]
      convert hm using 1
      funext u
      simp [coeffVector6]
  · rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    rw [SubmoduleModel.Sub.mem_comap2]
    have h1 := hx
    rw [← comap_joint_sub_eq E s n e] at h1
    refine SubmoduleModel.Sub.mem_map2.2 ⟨((jointLinearProduct E s).coeff 0)⁻¹ • act2 A.M.W (LocalModels.multMatrix (jointLinearProduct E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (SubmoduleModel.Sub.mem_comap2.1 h1), ?_⟩
    rw [map_smul, evalRow_zero_one hEAddSumPos, evalRow_zero_one he0, eval_coeff_zero_smul _ he0 hEAddSumPos]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end ZeroEstimates
