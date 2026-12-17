/- Reading edition
Studies a chain of subspaces cut out by graded step conditions on homogeneous
multi-indices. Telescopes slice dimension bounds through a reflected star datum to bound
the total dimension by signed coordinate steps.
-/

module
public import P.PrimeCoordinates.P.ProjectiveLineStarChartMatrices

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace Filtration11
open LocalModels LocalModels.Filtration11 SubmoduleModel.Sub FiniteRankModel GradedReduction MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : ProjectivePlaneFiltrationData p M) {n : ℕ}
private theorem multiIndex_coord_le (m : WittMultiIndex n) (k : Fin 3) : m.1 k ≤ n := by
  have h := sum_exponents_eq_degree m
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp <;> omega
private theorem mem_chain_iff {i : ℕ} {x : WittMultiIndex n → M.W} : x ∈ (thresholdStepSubmodule P n i).1 ↔ x ∈ (P.E n).1 ∧
    ∀ m : WittMultiIndex n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)).1 := by
  rw [thresholdStepSubmodule, SubmoduleModel.Sub.val_inf, Submodule.mem_inf, mem_sigmaTensor_iff]

theorem plane_space_le_stage_zero : P.E n ≤ thresholdStepSubmodule P n 0 := fun x hx =>
  (mem_chain_iff P).2 ⟨hx, fun m => by simpa using ((mem_E_iff P).1 hx).1 m⟩
theorem terminal_stage_zero_face {x : WittMultiIndex n → M.W} (hx : x ∈ (thresholdStepSubmodule P n (n + 1)).1) {m : WittMultiIndex n} (hm : m.1 0 = 0) :
    x m = 0 := by
  simpa [hm, P.c.int.2.2, funext_iff] using ((mem_chain_iff P).1 hx).2 m
theorem degree_zero_terminal_eq_bot : thresholdStepSubmodule P 0 1 = ⊥ := eq_bot_iff.2 fun _ hx => (Submodule.mem_bot K).2 <| funext fun m =>
    terminal_stage_zero_face P hx (Nat.le_zero.1 (multiIndex_coord_le m 0))
theorem restrict_up_zero_mem {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : WittMultiIndex (n + 1) → M.W} (hx : x ∈ (transformedStepSubmodule g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (transformedStepSubmodule g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun k => by
    simpa [Matrix.mul_apply, h₁, Pi.single_apply, Matrix.one_apply, eq_comm] using
      congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) k
  have hq := symPow_action_up_of_single_row hinv h₀
  rw [inverse_polynomial_action_cancel hg] at hq
  refine ⟨y ∘ up 1, (mem_sigmaTensor_iff _ _).2 fun m => ?_, ?_⟩
  · simpa [up_apply] using (mem_sigmaTensor_iff _ _).1 hy (up 1 m)
  · rw [hq, arithmeticAction_comp_apply, ← homogeneous_substitution_matrix_mul, Matrix.nonsing_inv_mul g hg.isUnit, homogeneous_substitution_matrix_one, arithmeticAction_one_apply]
theorem terminal_dim_le_prev_plane_dim : size2 (thresholdStepSubmodule P (n + 1) (n + 2)) ≤ size2 (P.E n) := by
  have hChainInfComapBot : thresholdStepSubmodule P (n + 1) (n + 2) ⊓ SubmoduleModel.Sub.comap2 (selectionMatrix K (up (n := n) 0)) ⊥ = ⊥ := by
    refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot K).2 (funext fun m => ?_)
    obtain ⟨hA, h0⟩ := Submodule.mem_inf.1 hx
    by_cases hm : m.1 0 = 0
    · exact terminal_stage_zero_face P hA hm
    · obtain ⟨m', rfl⟩ := exists_up_of_ne_zero hm
      exact congrFun ((arithmeticAction_selection_apply _ x).symm.trans ((Submodule.mem_bot K).1 h0)) m'
  have hle : (thresholdStepSubmodule P (n + 1) (n + 2)).map (selectionMatrix K (up (n := n) 0)) ≤ P.E n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [arithmeticAction_selection_apply]
    obtain ⟨hE, hc⟩ := (mem_chain_iff P).1 hx
    refine (mem_E_iff P).2 ⟨fun m => ?_, fun j a => restrict_up_zero_mem (planeChart_det_ne_zero j a) (planeChart_row_one j a)
      (((mem_E_iff P).1 hE).2 j a) fun _ => terminal_stage_zero_face P hx⟩
    have := multiIndex_coord_le m 0
    simpa [up_apply, show m.1 0 + 1 < n + 2 by omega, sub_add_eq_sub_sub] using hc (up 0 m)
  rw [dim_eq_map_add_ker (selectionMatrix K (up (n := n) 0)) _, hChainInfComapBot, dim_bot, add_zero]
  exact dim_strictMono.monotone hle

def reflect2 {k : ℕ} (D : Data2 M k) : Data2 M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa [Matrix.det_mul, Matrix.det_fin_two_of] using D.det v
  pairwise_first_rows_independent v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.pairwise_first_rows_independent h
  z := D.z
  R := D.R
  int := D.int
variable [Infinite K]
def joinedRays : Data2 M (primeFieldProjectivePoints p K).card := reflect2 (chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p P.H) ((p + 1) * P.c.R))
theorem line_family_fiber_eq_infty : (joinedRays P).supportFiltration.eval2 (1, 0) = truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  rw [joinedRays, truncatedSupportFiber, support_genericFiber_changeCoordinates _ (reflect2 _) !![1, 0; 0, -1] (by simp [Matrix.det_fin_two_of]) (fun _ => rfl) rfl]
  simp [point2]
theorem line_family_total_radius : (joinedRays P).degree2 = (p + 1) * ((p + 1) * P.c.R) := totalRadius_projective_line (M := M) (extendProjectiveFamily p P.H) _
theorem line_family_chart_and_value (v : Fin (primeFieldProjectivePoints p K).card) :
    ∃ j, ∃ c : K, directionMatrix K j 0 = c • (joinedRays P).g v 0 ∧ (joinedRays P).z v = P.H j := by
  obtain ⟨t, hg, hz⟩ := exists_preimage3 (K := K) (integerStep_H P) v
  have hg' : (joinedRays P).g v = chartMatrix (embed2 p t) * !![1, 0; 0, -1] := by rw [← hg]; rfl
  refine ⟨t, ?_⟩
  induction t using OnePoint.rec with
  | infty => exact ⟨-1, by rw [hg']; ext k; fin_cases k <;> simp [directionMatrix, chartMatrix, embed2], hz⟩
  | coe s => exact ⟨1, by rw [hg']; ext k; fin_cases k <;> simp [directionMatrix, chartMatrix, embed2, Algebra.algebraMap_eq_smul_one], hz⟩
theorem projected_slice_mem_slot_degree {i : ℕ} (hi : i ≤ n) {x : WittMultiIndex n → M.W} (hx : x ∈ (thresholdStepSubmodule P n i).1) {π}
    (hπ : IsCellProjection P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (slotDegree (joinedRays P) (gradedComponent P.c (P.c.R - i)) i (n - i + 1)).1 := by
  have hd := Nat.sub_le n i
  refine mem_slotDegree_of_mem_transformed (joinedRays P) ((mem_sigmaTensor_iff _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, a, ha, hz⟩ := line_family_chart_and_value P v
  rw [hz, show (joinedRays P).R v = (p + 1) * P.c.R from rfl]
  refine transformedFamily_le_of_row_smul ((joinedRays P).det v) ha (fun _ _ hab => (P.H j).anti (by gcongr)) (n - i + 1) ?_
  set y := act2 M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0)⁻¹ n) x
  have hxy : act2 M.W (homogeneousSubstitutionMatrix (lineChartMatrix2 (K := K) p j 0) n) y = x := by
    rw [arithmeticAction_comp_apply, ← homogeneous_substitution_matrix_mul, Matrix.nonsing_inv_mul _ (planeChart_det_ne_zero j 0).isUnit, homogeneous_substitution_matrix_one, arithmeticAction_one_apply]
  have hs := (planeChart_zero_block_form (K := K) j).symPow_action_slice hd y
  rw [hxy] at hs
  refine ⟨fun r => π (y (slice (Equiv.swap 1 2) hd r)), (mem_sigmaTensor_iff _ _).2 fun r => ?_, ?_⟩
  · have h2 := slice_two (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    have h0 := slice_zero (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    rw [Equiv.swap_apply_right, Nat.sub_sub_self hi] at h2
    rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from rfl] at h0
    have h := planeChart_coeff_of_mem_E P (j := j) (y := y) (m := slice (Equiv.swap 1 2) hd r) (by rwa [h2, hxy]) (by rwa [h2])
    rwa [h2, h0] at h
  · funext k
    rw [← Function.comp_apply (f := x), hs]
    simp [arithmeticAction_apply, map_sum]
theorem stage_dim_le_next_add_slot_dim {i : ℕ} (hi : i ≤ n) : size2 (thresholdStepSubmodule P n i) ≤ size2 (thresholdStepSubmodule P n (i + 1)) +
    size2 (slotDegree (joinedRays P) (gradedComponent P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := exists_projection P.c (P.c.R - i)
  have hd := Nat.sub_le n i
  have hChainInf : thresholdStepSubmodule P n i ⊓ (productSub fun _ : Fin (n - i + 1) =>
      P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1)).comap2 (selectionMatrix K (slice (finRotate 3) hd)) ≤ thresholdStepSubmodule P n (i + 1) := by
    intro x hx
    obtain ⟨hc, hz⟩ := Submodule.mem_inf.1 hx
    rw [SubmoduleModel.Sub.mem_comap2, arithmeticAction_selection_apply, mem_sigmaTensor_iff] at hz
    obtain ⟨hE, hm⟩ := (mem_chain_iff P).1 hc
    refine (mem_chain_iff P).2 ⟨hE, fun m => ?_⟩
    by_cases h : m.1 0 = i
    · have := multiIndex_coord_le m 0
      obtain ⟨r, rfl⟩ := exists_slice_of_third_eq (finRotate 3) hd (m := m) (by rw [show (finRotate 3) 2 = 0 from rfl]; omega)
      simpa [h] using hz r
    · simpa [show m.1 0 < i + 1 ↔ m.1 0 < i by omega] using hm m
  have hle : (thresholdStepSubmodule P n i).map (selectionMatrix K (slice (finRotate 3) hd)) ≤ slotDegree (joinedRays P) (gradedComponent P.c (P.c.R - i)) i (n - i + 1) ⊔
        productSub fun _ : Fin (n - i + 1) => P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [arithmeticAction_selection_apply]
    refine Submodule.mem_sup.2 ⟨_, projected_slice_mem_slot_degree P hi hx hπ, _, (mem_sigmaTensor_iff _ _).2 fun r => ?_,
      funext fun r => add_sub_cancel _ _⟩
    have h2 : (slice (finRotate 3) hd r).1 0 = i := by
      simpa [show (finRotate 3) 2 = 0 from rfl, Nat.sub_sub_self hi] using slice_two (finRotate 3) hd r
    exact_mod_cast hπ.sub _ (by simpa [h2] using ((mem_chain_iff P).1 hx).2 (slice (finRotate 3) hd r))
  exact (dim_le_of_map_le_sup _ hle).trans (add_le_add_left (dim_strictMono.monotone hChainInf) _)
theorem supportFiltration_eval_boundedBy :
    IsIntegerStep (truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  have h := (chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p P.H) ((p + 1) * P.c.R)).supportFiltration_eval_boundedBy (p := point2 OnePoint.infty) (by simp [point2])
  rwa [totalRadius_projective_line] at h
theorem line_fiber_inf_le_plane_step (i r : ℕ) :
    gradedComponent P.c (P.c.R - i) ⊓ ((joinedRays P).supportFiltration.eval2 (1, 0)).step ((joinedRays P).degree2 - ((primeFieldProjectivePoints p K).card * i + r : ℕ)) ≤
      P.weightedBoxSum.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  have h := oppositeCell_inf_step_le_box_step P.c (supportFiltration_eval_boundedBy P) (Fact.out : p.Prime).ne_zero
    (P.c.R - i) ((((p + 1) * ((p + 1) * P.c.R) : ℕ) : ℤ) - ((p + 1) * i + r : ℕ))
  rw [line_family_fiber_eq_infty, line_family_total_radius, card_embedded_projective_line, ProjectivePlaneFiltrationData.weightedBoxSum]
  convert h using 3 <;> push_cast <;> ring
omit [Fact p.Prime] [Algebra (ZMod p) K] [Infinite K] in
private theorem sum_range_antidiagonal_reindex (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - i + 1), f i r =
      ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), f i (d - i) := by
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n + 1 - i = n - i + 1 by simp at hi; omega]
theorem plane_dim_le_terminal_add_sum (n : ℕ) : size2 (P.E n) ≤ size2 (thresholdStepSubmodule P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), size2 (P.weightedBoxSum.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  have hDimChainBound : ∀ k ≤ n + 1, size2 (P.E n) ≤ size2 (thresholdStepSubmodule P n k) +
      ∑ i ∈ Finset.range k, size2 (slotDegree (joinedRays P) (gradedComponent P.c (P.c.R - i)) i (n - i + 1)) := fun k hk => by
    induction k with
    | zero => simpa using dim_strictMono.monotone (plane_space_le_stage_zero P)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), stage_dim_le_next_add_slot_dim P (n := n) (i := k) (by omega)]
  refine (hDimChainBound (n + 1) le_rfl).trans (add_le_add le_rfl <|
    (Finset.sum_le_sum fun i _ => dim_slotDegree_le_sum_eval (joinedRays P) _ i (p := (1, 0)) (by simp) _).trans ?_)
  rw [sum_range_antidiagonal_reindex]
  refine Finset.sum_le_sum fun d _ => sum_dim_cell_subspaces_le P.c (d + 1) (fun i hi => ?_) fun _ => inf_le_left
  simpa [show i + (d - i) = d by omega] using line_fiber_inf_le_plane_step P i (d - i)
end Filtration11
end AuxiliaryTheory.PrimeCoordinates
