/- Reading edition
Relates shifted intersection submodules in a slot-matrix system via block-sum operators
and shows the previous filtration term lies inside the image under evaluation at the point
(0, 1).
-/

module

public import P.ZeroEstimates.S.SlotMatrixFiltrationInclusion

@[expose] public section

noncomputable section
namespace ZeroEstimates
namespace SlotMatrix
open AuxiliaryTheory Polynomial

section Values
variable {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}

theorem mem_iff_forall2 {n : ℤ} {e : ℕ} {x : Fin e → A.M.W} :
    x ∈ (jointVertexSub E s n e).1 ↔ ∀ v, x ∈ (vertexSymPowSub E v (n * s v) e).1 := by
  rw [jointVertexSub, ← Finset.inf_univ_eq_iInf, SubmoduleModel.Sub.val_finset_inf, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]

theorem commutant_blockSum_eq (h₀ : E.IsAdapted (0, 1)) (hW : IsCommonStepApproximation E s W) (n : ℤ) {e : ℕ}
    (he : 2 * ∑ v, s v + 1 ≤ e) :
    ArithmeticModel.mapIntMatrix (sylvesterBlockMatrix E s e) (ArithmeticModel.blockSum2 (jointVertexSub E s n e)
      (LocalModels.productSub fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
      jointVertexSub E s (n + 1) (e + ∑ v, s v) := by
  have hle := commutant_blockSum_le E hW n he
  have hSubInfBot : ∀ S : A.M.Sub (Fin e ⊕ (Σ v, Fin (s v))),
      S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (sylvesterBlockMatrix E s e)) ⊥ = ⊥ := by
    intro S
    refine eq_bot_iff.2 (SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => ?_)
    have h2 : act2 A.M.W (intMatrixCast ℚ (sylvesterBlockMatrix E s e)) x = 0 := by
      have := (Submodule.mem_inf.1 hx).2
      rw [SubmoduleModel.Sub.mem_comap2] at this
      simpa using this
    rw [map_eq_zero_iff4 E h₀ he h2]
    exact Submodule.zero_mem _
  have hlg : FiniteRankModel.size2 (jointVertexSub E s (n + 1) (e + ∑ v, s v)) ≤ FiniteRankModel.size2 (ArithmeticModel.mapIntMatrix (sylvesterBlockMatrix E s e)
      (ArithmeticModel.blockSum2 (jointVertexSub E s n e)
        (LocalModels.productSub fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))) := by
    refine (dim_joint_sub_succ_le E s n e).trans (le_of_eq ?_)
    have hDimResult := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (sylvesterBlockMatrix E s e)) (ArithmeticModel.blockSum2 (jointVertexSub E s n e)
      (LocalModels.productSub fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)))
    rw [hSubInfBot, FiniteRankModel.dim_bot, add_zero] at hDimResult
    rw [ArithmeticModel.mapIntMatrix, ← hDimResult, ArithmeticModel.blockSum2, FiniteRankModel.dim_sum, LocalModels.rank_sigmaTensor, Fintype.sum_sigma]
    congr 1
    exact Finset.sum_congr rfl fun v _ =>
      (Fin.sum_univ_eq_sum_range (fun i => FiniteRankModel.size2 ((E.z v).step (((n + 1 : ℤ) : ℝ) * s v - i))) (s v)).symm
  exact hle.lt_or_eq.resolve_left fun hlt => absurd (FiniteRankModel.dim_strictMono hlt) (not_lt.2 hlg)

theorem evalRow_zero_one {e : ℕ} (he : 0 < e) (x : Fin e → A.M.W) :
    act2 A.M.W (LocalModels.evalRow ((0 : ℚ), (1 : ℚ)) e) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [arithmeticAction_apply, Finset.sum_eq_single ⟨0, he⟩]
  · simp [LocalModels.evalRow]
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [LocalModels.evalRow, zero_pow this]
  · simp

theorem eval_coeff_zero_smul (Q : ℚ[X]) {e N : ℕ} (he : 0 < e) (hN : 0 < N) (x : Fin e → A.M.W) :
    act2 A.M.W (LocalModels.multMatrix Q e N) x ⟨0, hN⟩ = Q.coeff 0 • x ⟨0, he⟩ := by
  rw [arithmeticAction_apply, Finset.sum_eq_single ⟨0, he⟩]
  · simp [LocalModels.multMatrix]
  · intro j _ hj
    have hj0 : (0 : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    simp [LocalModels.multMatrix, hj0]
  · simp

theorem coeff_zero_ne_zero2 (h₀ : E.IsAdapted (0, 1)) : (jointLinearProduct E s).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, jointLinearProduct, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by
    rw [eval_pow]
    exact pow_ne_zero _ (by simpa using leading_entry_ne_zero E h₀ v)

theorem eval_sq_mem (hW : IsCommonStepApproximation E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) {y : A.M.W}
    (hy : (fun _ : Unit => y) ∈ (W (n - 1)).1) : coeffVector6 e (jointLinearProduct E s ^ 2) y ∈ (jointVertexSub E s n e).1 := by
  rw [mem_iff_forall2]
  intro w
  have hOneDegLt : (1 : ℚ[X]).natDegree < 1 := by simp
  have hw : w ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ w
  have h0 := coeffVector_one_mem E w (mem_step_of_mem E hW n w hy)
  have h1 := coeffVector_prod_pow_mul_mem E w hOneDegLt h0 (Finset.univ.erase w) (fun u => vertexRow E u 0) (fun u => s u * 2)
  set T := ∑ u ∈ Finset.univ.erase w, s u * 2 with hT
  set P := (∏ u ∈ Finset.univ.erase w, linearPoly (vertexRow E u 0) ^ (s u * 2)) * 1 with hP
  have hdP : P.natDegree < 1 + T := by
    rw [hP, mul_one]
    exact (natDegree_prod_linearPoly_pow_le _ _ _).trans_lt (by omega)
  have h2 := coeffVector_first_pow_mul_mem E w hdP h1 (s w * 2)
  have hDegLt : (linearPoly (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P).natDegree < 1 + T + s w * 2 :=
    natDegree_mul_le.trans_lt (by have := natDegree_linearPoly_pow_le (E.g w 0 0, E.g w 0 1) (s w * 2); omega)
  have hT' : T + s w * 2 = (∑ v, s v) * 2 := by
    rw [hT, Finset.sum_erase_add _ (fun u => s u * 2) hw, Finset.sum_mul]
  have h3 := coeffVector_pow_mul_mem E w hDegLt h2 ((0 : ℚ), (1 : ℚ)) (e - 1 - 2 * ∑ v, s v)
  have hQ : linearPoly ((0 : ℚ), (1 : ℚ)) ^ (e - 1 - 2 * ∑ v, s v) * (linearPoly (E.g w 0 0, E.g w 0 1) ^ (s w * 2) * P) =
      jointLinearProduct E s ^ 2 := by
    have e1 : linearPoly ((0 : ℚ), (1 : ℚ)) = 1 := by simp [linearPoly]
    rw [e1, one_pow, one_mul, hP, mul_one, productPoly_eq_prod,
      ← Finset.mul_prod_erase Finset.univ (fun u => linearPoly (vertexRow E u 0) ^ s u) hw, mul_pow, ← Finset.prod_pow]
    simp only [← pow_mul]
    rfl
  rw [hQ, show (n - 2) * (s w : ℤ) + ((s w * 2 : ℕ) : ℤ) = n * s w by push_cast; ring] at h3
  exact (coeffVector_mem_congr E w (by omega)).1 h3

theorem le_map_evalRow (h₀ : E.IsAdapted (0, 1)) (hW : IsCommonStepApproximation E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    W (n - 1) ≤ SubmoduleModel.Sub.map (LocalModels.evalRow ((0 : ℚ), (1 : ℚ)) e) (jointVertexSub E s n e) := by
  have he0 : 0 < e := by omega
  have hc : (jointLinearProduct E s ^ 2).coeff 0 ≠ 0 := by
    rw [pow_two, mul_coeff_zero]
    exact mul_ne_zero (coeff_zero_ne_zero2 E h₀) (coeff_zero_ne_zero2 E h₀)
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  have hy' : (fun _ : Unit => y ()) ∈ (W (n - 1)).1 := hy
  refine SubmoduleModel.Sub.mem_map2.2 ⟨((jointLinearProduct E s ^ 2).coeff 0)⁻¹ • coeffVector6 e (jointLinearProduct E s ^ 2) (y ()),
    Submodule.smul_mem _ _ (eval_sq_mem E hW n he hy'), ?_⟩
  rw [map_smul, evalRow_zero_one he0]
  funext u
  simp [coeffVector6, smul_smul, inv_mul_cancel₀ hc]

end Values

end SlotMatrix

end ZeroEstimates
