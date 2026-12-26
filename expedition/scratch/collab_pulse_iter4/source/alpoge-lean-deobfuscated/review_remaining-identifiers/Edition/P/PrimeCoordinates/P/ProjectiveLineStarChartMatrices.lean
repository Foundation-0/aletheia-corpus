/- Reading edition
Builds chart, shear and direction matrices for the p+1 points of the projective line over
a prime field. Shows they are invertible, have permuted block shape, and yield dimension
bounds for graded chains.
-/

module
public import P.Auxiliary.O.OppositeCellProjectionsAndSums
public import P.PrimeCoordinates.M.MultiIndexSlicesAndDehomogenization

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace Filtration11
open LocalModels LocalModels.Filtration11 SubmoduleModel.Sub FiniteRankModel GradedReduction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem card_embedded_projective_line : (primeFieldProjectivePoints p K).card = p + 1 := by
  simp [primeFieldProjectivePoints]
  exact (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem totalRadius_projective_line (z : OnePoint K → M.F) (R : ℕ) : (chartSupportData (primeFieldProjectivePoints p K) z R).degree2 = (p + 1) * R := by
  simp [Data2.degree2, chartSupportData, card_embedded_projective_line]

theorem exists_preimage3 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStep (y t) R) (v : Fin (primeFieldProjectivePoints p K).card) :
    ∃ t, (chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R).g v = chartMatrix (embed2 p t) ∧
      (chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((primeFieldProjectivePoints p K).equivFin.symm v).2
  refine ⟨t, by rw [ht]; rfl, ?_⟩
  show normalizeTrunc R (y (Function.invFun (embed2 p) _)) = y t
  rw [← ht, Function.leftInverse_invFun (embed2 p).injective t, (hy t).normalizeTrunc]

variable (K) in
def directionMatrix (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def shearMatrix (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem directionMatrix_det_ne_zero (j : OnePoint (ZMod p)) : (directionMatrix K j).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [directionMatrix, Matrix.det_fin_two]
theorem planeChart_det_ne_zero (j : OnePoint (ZMod p)) (a : ZMod p) : (lineChartMatrix2 (K := K) p j a).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [lineChartMatrix2, Matrix.det_fin_three]
theorem planeChart_row_one (j : OnePoint (ZMod p)) (a : ZMod p) : lineChartMatrix2 (K := K) p j a 1 = Pi.single 0 1 := by
  induction j using OnePoint.rec <;> funext i <;> fin_cases i <;> simp [lineChartMatrix2]
theorem planeChart_eq_shear_mul (j : OnePoint (ZMod p)) (a : ZMod p) :
    lineChartMatrix2 (K := K) p j a = shearMatrix (algebraMap _ K a) * lineChartMatrix2 p j 0 := by
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [lineChartMatrix2, shearMatrix, Matrix.mul_apply, Fin.sum_univ_three]
theorem planeChart_zero_block_form (j : OnePoint (ZMod p)) :
    IsPermutedBlock (lineChartMatrix2 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (directionMatrix K j) := by
  unfold IsPermutedBlock
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [lineChartMatrix2, directionMatrix, finRotate_apply, Equiv.swap_apply_of_ne_of_ne]
theorem shear_block_form (a : K) : IsPermutedBlock (shearMatrix a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  unfold IsPermutedBlock
  ext i k; fin_cases i <;> fin_cases k <;> simp [shearMatrix, Equiv.swap_apply_of_ne_of_ne]
theorem inverse_polynomial_action_cancel {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : WittMultiIndex n → M.W) :
    act2 M.W (homogeneousSubstitutionMatrix g⁻¹ n) (act2 M.W (homogeneousSubstitutionMatrix g n) y) = y := by
  rw [arithmeticAction_comp_apply, ← homogeneous_substitution_matrix_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), homogeneous_substitution_matrix_one,
      arithmeticAction_one_apply]
private theorem sum_smul_mem_of_forall {S : M.Sub Unit} {e : ℕ} (c : Fin e → K) {w : Fin e → M.W}
    (h : ∀ r, (fun _ => w r) ∈ S.1) : (fun _ => ∑ r, c r • w r) ∈ S.1 := by
  convert S.1.sum_mem (t := Finset.univ) fun r _ => S.1.smul_mem (c r) (h r) using 1
  funext; simp [Finset.sum_apply]
private theorem symPow_reflect_mem_sigmaTensor {e : ℕ} {X : Fin e → M.Sub Unit} {w : Fin e → M.W} (hw : w ∈ (productSub X).1) :
    act2 M.W (symPowMatrix !![-1, 0; 0, (1 : K)] e) w ∈ (productSub X).1 := by
  rw [mem_sigmaTensor_iff] at hw ⊢
  intro i
  rw [arithmeticAction_apply, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
  · exact (X i).1.smul_mem _ (hw i)
  · have h0 : linearForm !![-1, 0; 0, (1 : K)] 0 = Polynomial.C (-1) * Polynomial.X := by simp [linearForm]
    have h1 : linearForm !![-1, 0; 0, (1 : K)] 1 = 1 := by simp [linearForm]
    rw [show symPowMatrix !![-1, 0; 0, (1 : K)] e i k = 0 by
      simp only [symPowMatrix, h0, h1, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
          Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.2 fun h => absurd (Fin.ext h).symm hk, zero_smul]

variable (P : ProjectivePlaneFiltrationData p M) {n : ℕ}
theorem mem_E_iff {x : WittMultiIndex n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : WittMultiIndex n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (transformedStepSubmodule (lineChartMatrix2 p j a) (P.z j a) P.c.R n).1 := by
  simp only [ProjectivePlaneFiltrationData.E, SubmoduleModel.Sub.val_inf, Submodule.mem_inf, LocalModels.Truncation.mem_iInf_iff]
  rw [transformedStepSubmodule, homogeneous_substitution_matrix_one, SubmoduleModel.Sub.map_one2, mem_sigmaTensor_iff]
def thresholdStepSubmodule (n i : ℕ) : M.Sub (WittMultiIndex n) :=
  P.E n ⊓ productSub fun m : WittMultiIndex n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)
theorem planeChart_action_mem_constraint {i : ℕ} {j : OnePoint (ZMod p)} {y : WittMultiIndex n → M.W}
    (hy : act2 M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0) n) y ∈ (thresholdStepSubmodule P n i).1) (m : WittMultiIndex n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using sum_exponents_eq_degree m
  obtain ⟨d, hd, hMOneEqSub⟩ : ∃ d, d ≤ n ∧ m.1 1 = n - d := ⟨n - m.1 1, Nat.sub_le _ _, by omega⟩
  obtain ⟨r, rfl⟩ := exists_slice_of_third_eq (Equiv.swap 1 2) hd (m := m) (by simpa using hMOneEqSub)
  have e2 : y ∘ slice (Equiv.swap 1 2) hd = act2 M.W (symPowMatrix (directionMatrix K j)⁻¹ (d + 1))
      (act2 M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0) n) y ∘ slice (finRotate 3) hd) := by
    rw [(planeChart_zero_block_form j).symPow_action_slice hd y, arithmeticAction_comp_apply, ← symPowMatrix_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (directionMatrix_det_ne_zero j)), symPowMatrix_one,
      arithmeticAction_one_apply]
  have hx := (mem_sigmaTensor_iff _ _).1 (Submodule.mem_inf.1 hy).2
  rw [show y (slice _ hd r) = _ from congrFun e2 r, arithmeticAction_apply, hMOneEqSub]
  refine sum_smul_mem_of_forall _ fun r' => ?_
  have h0 : (slice (finRotate 3) hd r').1 0 = n - d := by
    simpa [finRotate_apply] using slice_two (finRotate 3) hd r'
  simpa [h0] using hx (slice (finRotate 3) hd r')
abbrev star (j : OnePoint (ZMod p)) : Data2 M (primeFieldProjectivePoints p K).card := chartSupportData (primeFieldProjectivePoints p K) (parallelLineFamily P.c.z P.z j) P.c.R
theorem infty_chart_action_of_mem_E {j : OnePoint (ZMod p)} {y : WittMultiIndex n → M.W}
    (hy : act2 M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    act2 M.W (symPowMatrix (chartMatrix (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).sectionSubmodule (d + 1)).1 := by
  refine LocalModels.Truncation.mem_iInf_iff.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ : ∃ t, (star P j).g v = chartMatrix (embed2 p t) ∧ (star P j).z v = t.elim P.c.z (P.z j) :=
    exists_preimage3 (fun t => by induction t using OnePoint.rec; exacts [P.c.int, P.int j _]) v
  change _ ∈ ((productSub fun i : Fin (d + 1) => ((star P j).z v).step (P.c.R - (i : ℕ))).map
    (symPowMatrix ((star P j).g v) (d + 1))).1
  rw [hg, hz]
  induction t using OnePoint.rec
  · refine ⟨_, (mem_sigmaTensor_iff _ _).2 fun r => ?_, rfl⟩
    have h1 : (slice (Equiv.swap (0 : Fin 3) 1) hd r).1 1 = r := by
      simpa using slice_zero (Equiv.swap (0 : Fin 3) 1) hd r
    have hc : act2 M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0) n) y ∈ (thresholdStepSubmodule P n 0).1 :=
      Submodule.mem_inf.2 ⟨hy, (mem_sigmaTensor_iff _ _).2 fun m => by simpa using ((mem_E_iff P).1 hy).1 m⟩
    simpa [h1] using planeChart_action_mem_constraint P hc (slice (Equiv.swap 0 1) hd r)
  · rename_i s
    obtain ⟨w, hw, hwy⟩ := ((mem_E_iff P).1 hy).2 j s
    rw [planeChart_eq_shear_mul, homogeneous_substitution_matrix_mul, arithmeticAction_mul_apply] at hwy
    have hy' : act2 M.W (homogeneousSubstitutionMatrix (shearMatrix (algebraMap _ K s)) n) w = y := by
      simpa [inverse_polynomial_action_cancel (planeChart_det_ne_zero j 0)] using congrArg (act2 M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0)⁻¹ n)) hwy
    have hB : !![algebraMap (ZMod p) K s, 1; 1, 0] * chartMatrix OnePoint.infty =
        !![-1, 0; 0, 1] * chartMatrix (embed2 p (s : OnePoint (ZMod p))) := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [chartMatrix, embed2, Algebra.algebraMap_eq_smul_one]
    rw [← hy', (shear_block_form _).symPow_action_slice hd w, arithmeticAction_comp_apply, ← symPowMatrix_mul, hB, symPowMatrix_mul, ← arithmeticAction_comp_apply]
    refine ⟨_, symPow_reflect_mem_sigmaTensor ((mem_sigmaTensor_iff _ _).2 fun r => ?_), rfl⟩
    have h0 : (slice (1 : Equiv.Perm (Fin 3)) hd r).1 0 = r := by
      simpa using slice_zero (1 : Equiv.Perm (Fin 3)) hd r
    simpa [h0] using (mem_sigmaTensor_iff _ _).1 hw (slice 1 hd r)

variable [Infinite K]
theorem step_H_eq_star_gradedJetSpace (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).generatedFamily ((star P j).stepIndex a)).gradedJetSpace (chartMatrix OnePoint.infty) P.c :=
  IsFiltration.toFiltration_step (SaturatedFiltration.isFiltration_gradedJetSpace _ (by simp [det_chartMatrix]) _) a
theorem integerStep_H (j : OnePoint (ZMod p)) : IsIntegerStep (P.H j) ((p + 1) * P.c.R) := by
  have hR := totalRadius_projective_line (K := K) (p := p) (parallelLineFamily P.c.z P.z j) P.c.R
  have hinf : (chartMatrix (K := K) OnePoint.infty).det ≠ 0 := by simp [det_chartMatrix]
  generalize (p + 1) * P.c.R = N at hR ⊢
  refine ⟨fun a => by simp only [step_H_eq_star_gradedJetSpace, Data2.stepIndex, Int.ceil_intCast], ?_, ?_⟩ <;> rw [step_H_eq_star_gradedJetSpace]
  · refine top_unique ?_
    calc ⊤ = (SaturatedFamily.const ⊤).gradedJetSpace (chartMatrix OnePoint.infty) P.c := by rw [SaturatedFamily.gradedJetSpace_const hinf,
        CellDecomposition.cellClosure_top]
      _ ≤ _ := SaturatedFamily.gradedJetSpace_mono (c := P.c) (SaturatedFamily.le_iff_pointwise.2 fun e => le_top.trans_eq (Data2.saturatedFamily_eq_top_of_large _ ?_ e).symm)
    simp only [Data2.stepIndex, hR, Int.ceil_neg, Int.floor_natCast]
    omega
  · refine bot_unique ?_
    calc _ ≤ (SaturatedFamily.const ⊥).gradedJetSpace (chartMatrix OnePoint.infty) P.c := SaturatedFamily.gradedJetSpace_mono (c := P.c) (SaturatedFamily.le_iff_pointwise.2 fun e => ?_)
      _ = ⊥ := by rw [SaturatedFamily.gradedJetSpace_const hinf, CellDecomposition.cellClosure_bot]
    have h0 : (star P j).stepIndex (N + 1) = 0 := by
      simp [Data2.stepIndex, hR]
    rw [h0]
    exact (Data2.saturatedFamily_zero_eq_bot _ e).trans_le bot_le
theorem planeChart_coeff_of_mem_E {j : OnePoint (ZMod p)} {y : WittMultiIndex n → M.W} {m : WittMultiIndex n}
    (hy : act2 M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0) n) y ∈ (thresholdStepSubmodule P n (m.1 1)).1) {π}
    (hπ : IsCellProjection P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using sum_exponents_eq_degree m
  have hm : m.1 0 + m.1 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := exists_slice_of_third_eq (Equiv.swap 0 1) hm (m := m) (by simp [Equiv.swap_apply_of_ne_of_ne]; omega)
  have hz : ∀ i', (slice (Equiv.swap (0 : Fin 3) 1) hm i').1 1 = i' := fun i' => by
    simpa using slice_zero (Equiv.swap (0 : Fin 3) 1) hm i'
  have hr1 : (r : ℕ) = m.1 1 := by rw [← hz r, hr]
  have hR := totalRadius_projective_line (K := K) (p := p) (parallelLineFamily P.c.z P.z j) P.c.R
  have hidx : (star P j).stepIndex (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 0 + m.1 1 + 1 := by
    generalize (p + 1) * P.c.R = N at hR ⊢
    simp only [Data2.stepIndex, hR, Int.ceil_sub_natCast, Int.ceil_natCast]
    omega
  have key := IsCellProjection.projected_coeff_mem_gradedJetSpace P.c (𝔟 := (star P j).generatedFamily (m.1 0 + m.1 1 + 1))
    (by simp [det_chartMatrix]) (κ := y ∘ slice (Equiv.swap 0 1) hm) (i := r)
    (Data2.sections_le_saturatedFamily _ le_rfl (infty_chart_action_of_mem_E P (Submodule.mem_inf.1 hy).1 hm))
    (fun i' => by simpa [hz,
        hr1] using planeChart_action_mem_constraint P hy (slice (Equiv.swap 0 1) hm i')) (by rwa [hr1])
  rw [step_H_eq_star_gradedJetSpace, hidx]
  simpa [hr] using key

end Filtration11
end AuxiliaryTheory.PrimeCoordinates
