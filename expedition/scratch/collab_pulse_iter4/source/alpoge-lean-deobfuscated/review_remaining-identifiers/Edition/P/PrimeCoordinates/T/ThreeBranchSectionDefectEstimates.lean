/- Reading edition
Combines three-branch coefficient space bounds with a section defect identity and
averaging to control a local dimension deficit by a difference of squared norms.
-/

module
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.PrimeCoordinates.B.BinomialCoefficientSpaceDimensions
public import P.Auxiliary.P.PolynomialCoefficientMatrixFamilies

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
open LocalModels FiniteRankModel MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem exists_restriction {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra! h
  set F : (Σ _ : ℕ, ℕ) → ℝ := fun q => c q.2 (q.1 + 1 - q.2)
  set f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨s₀ + p.1 + p.2, s₀ + p.1⟩
  have hinj : Set.InjOn f ↑(Finset.range W ×ˢ Finset.range W) := by
    rintro ⟨a, u⟩ - ⟨a', u'⟩ - hq
    simp only [f, Sigma.mk.injEq, heq_eq_eq] at hq
    exact Prod.ext (by omega) (by omega)
  have key : ∑ p ∈ Finset.range W ×ˢ Finset.range W, c (s₀ + p.1) (p.2 + 1) ≤ S := by
    calc _ = ∑ p ∈ Finset.range W ×ˢ Finset.range W, F (f p) :=
          Finset.sum_congr rfl fun p _ => by
            simp only [F, f]
            congr 1
            omega
      _ = ∑ q ∈ (Finset.range W ×ˢ Finset.range W).image f, F q := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ (Finset.range T).sigma fun t => Finset.range (t + 1), F q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hc _ _
          intro q hq
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, f] at hq
          obtain ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ := hq
          simp only [Finset.mem_sigma, Finset.mem_range]
          omega
      _ ≤ S := by rw [Finset.sum_sigma]; exact hS
  have hRangeProductNonempty : (Finset.range W ×ˢ Finset.range W).Nonempty := ⟨(0, 0), by simp [hW]⟩
  have lt := Finset.sum_lt_sum_of_nonempty hRangeProductNonempty (f := fun _ => S)
    (g := fun p => (W : ℝ) ^ 2 * c (s₀ + p.1) (p.2 + 1)) fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact h _ hp.1 _ hp.2
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at lt
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (W : ℝ) ^ 2)
  push_cast at lt
  nlinarith

structure ThreePointData (M : FiniteRankModel.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  integerStepZero : IsIntegerStep x₀ R
  boundedBy_dual : IsIntegerStep x' R
  integerStepOne : IsIntegerStep x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace ThreePointData
variable (T : ThreePointData M)

def threeBranchMatrices (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem det_cycle_matrix_ne_zero (v : Fin 3) : (threeBranchMatrices K v).det ≠ 0 := by
  fin_cases v <;> simp [threeBranchMatrices, Matrix.det_fin_two]

theorem chart_first_rows_pairwise_distinct : Pairwise fun v w => threeBranchMatrices K v 0 0 * threeBranchMatrices K w 0 1 ≠ threeBranchMatrices K v 0 1 * threeBranchMatrices K w 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [threeBranchMatrices] at hvw ⊢

theorem isIntegerStep_three_point (v : Fin 3) : IsIntegerStep (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.integerStepZero, T.boundedBy_dual, T.integerStepOne]

def exists_geometric_base_change : Data2 M 3 := ⟨threeBranchMatrices K, det_cycle_matrix_ne_zero, chart_first_rows_pairwise_distinct, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.isIntegerStep_three_point⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem monotone_A : Monotone T.A := fun _ _ h => T.x₀.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem monotone_A_complement : Monotone T.A' := fun _ _ h => T.x'.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem totalRadius_eq_three_mul : T.exists_geometric_base_change.degree2 = 3 * T.R := by
  simp [Data2.degree2, exists_geometric_base_change]

theorem inf_eq_bot_of_le_twice_radius {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := T.compl ((T.R : ℤ) - i)
  push_cast at h
  have hx : (((e - 1 - i : ℕ) : ℝ)) + i + 1 ≤ 2 * T.R := by
    exact_mod_cast (by omega : e - 1 - i + i + 1 ≤ 2 * T.R)
  refine eq_bot_iff.2 (le_trans (inf_le_inf_left _ (T.x'.anti ?_)) h.inf_eq_bot.le)
  linarith

theorem firstMoment_add_eq_zero : T.x₀.mean2 + T.x'.mean2 = 0 := by
  have h : T.x₀.IsOpposite T.x' := Filtration2.opposite_of_dense_isCompl dense_irrational fun a ha => by
    have hf : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (ha.ne_int ⌊a⌋).symm
    have hc : ⌈a⌉ = ⌊a⌋ + 1 :=
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one a]⟩
    have := T.compl ⌈a⌉
    rw [T.integerStepZero.1 a, T.boundedBy_dual.1 (-a), Int.ceil_neg]
    rw [hc] at this ⊢
    convert this using 3
    push_cast; ring
  rw [h.mean2]
  ring

theorem symPow_swap_action_eq_rev (e : ℕ) (y : Fin e → M.W) (i : Fin e) : act2 M.W (symPowMatrix (threeBranchMatrices K 1) e) y i = y i.rev := by
  rw [arithmeticAction_apply, Finset.sum_eq_single i.rev]
  · have : e - 1 - (e - (i + 1)) = (i : ℕ) := by omega
    simp [symPowMatrix, threeBranchMatrices, linearForm, coeff_X_pow, Fin.val_rev, this]
  · intro j _ hj
    have : (i : ℕ) ≠ e - 1 - j := fun h' => hj (Fin.ext (by rw [Fin.val_rev]; omega))
    simp [symPowMatrix, threeBranchMatrices, linearForm, coeff_X_pow, this]
  · simp

theorem binomialMatrix_mul_symPow_sub_one (e : ℕ) : binomialMatrix K e * symPowMatrix (threeBranchMatrices K 2) e = 1 := by
  ext j k
  have hp : ((X - C (1 : K)) ^ (k : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact k.2
  have key : ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) * ((X - C (1 : K)) ^ (k : ℕ)).coeff i =
      (taylor 1 ((X - C (1 : K)) ^ (k : ℕ))).coeff j := by
    rw [taylor_coeff, hasseDeriv_apply, sum_over_range' _ (fun n => by simp) e hp, eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range]
    simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert key using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [binomialMatrix, symPowMatrix, threeBranchMatrices, linearForm, sub_eq_add_neg]
  · simp [taylor_apply, sub_comp, coeff_X_pow, Fin.val_inj]

theorem step_fiber_le_interpolation_bound (e : ℕ) : T.exists_geometric_base_change.sectionSubmodule e ≤ coefficientSpace T.A T.A' T.P e T.R := by
  have hStepMapLower : ∀ v, T.exists_geometric_base_change.sectionSubmodule e ≤ (productSub fun j : Fin e => (![T.x₀, T.x', T.x₁] v).step (T.R - (j : ℕ))).map
      (symPowMatrix (threeBranchMatrices K v) e) := fun v => iInf_le _ v
  have h0 : symPowMatrix (threeBranchMatrices K 0) e = 1 := by
    ext i j
    simp [symPowMatrix, threeBranchMatrices, linearForm, Matrix.one_apply, coeff_X_pow, Fin.val_inj]
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro f hf
  obtain ⟨y₀, h₀, e₀⟩ := SubmoduleModel.Sub.mem_map2.1 (SubmoduleModel.Sub.le_iff_pointwise.1 (hStepMapLower 0) hf)
  obtain ⟨y₁, h₁, e₁⟩ := SubmoduleModel.Sub.mem_map2.1 (SubmoduleModel.Sub.le_iff_pointwise.1 (hStepMapLower 1) hf)
  obtain ⟨y₂, h₂, e₂⟩ := SubmoduleModel.Sub.mem_map2.1 (SubmoduleModel.Sub.le_iff_pointwise.1 (hStepMapLower 2) hf)
  rw [h0, arithmeticAction_one_apply] at e₀
  subst e₀
  refine SubmoduleModel.Sub.mem_inf2.2 ⟨(mem_sigmaTensor_iff _ _).2 fun i => SubmoduleModel.Sub.mem_inf2.2 ⟨(mem_sigmaTensor_iff _ _).1 h₀ i, ?_⟩,
    SubmoduleModel.Sub.mem_comap2.2 ?_⟩
  · have h := (mem_sigmaTensor_iff _ _).1 h₁ i.rev
    have hr : ((i.rev : ℕ)) = e - 1 - i := by rw [Fin.val_rev]; omega
    rw [hr] at h
    rw [← e₁, symPow_swap_action_eq_rev]
    exact h
  · rw [← e₂, ← arithmeticAction_mul_apply, binomialMatrix_mul_symPow_sub_one, arithmeticAction_one_apply]
    refine (mem_sigmaTensor_iff _ _).2 fun j => ?_
    have h := (mem_sigmaTensor_iff _ _).1 h₂ j
    show _ ∈ (T.x₁.step (((T.R : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ)).1
    push_cast
    exact h

def mapVector (s d : ℕ) : ℝ := size2 (T.P (T.R - s)) - size2 (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem map_vector_nonneg (s d : ℕ) : 0 ≤ T.mapVector s d := sub_nonneg.2 (dim_mono (val_le_step _ _))

def sectionDefect (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, size2 (T.x₁.step ((3 * T.R : ℕ) - j)) - size2 (T.exists_geometric_base_change.sectionSubmodule e)

theorem sectionDefect_nonneg_of_le_twice_radius {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.sectionDefect e := by
  have h0 : T.exists_geometric_base_change.sectionSubmodule e = ⊥ :=
    eq_bot_iff.2 ((T.step_fiber_le_interpolation_bound e).trans (coefficientSpace_eq_bot_of_inf_eq_bot (fun i hi => T.inf_eq_bot_of_le_twice_radius he hi) _).le)
  rw [sectionDefect, h0, dim_bot, sub_zero]
  exact Finset.sum_nonneg fun _ _ => dim_nonneg _

theorem sum_antidiagonal_le (t : ℕ) : ∑ s ∈ Finset.range t, T.mapVector s (t - s) ≤ T.sectionDefect (2 * T.R + t) := by
  have hS := dim_coefficientSpace_le_sum_val T.monotone_A T.monotone_A_complement (P := T.P) (e := 2 * T.R)
    (fun i hi => T.inf_eq_bot_of_le_twice_radius le_rfl hi) t (T.R : ℤ)
  have hG := dim_mono (T.step_fiber_le_interpolation_bound (2 * T.R + t))
  have hP : ∑ s ∈ Finset.range t, size2 (T.P (T.R - s)) ≤
      ∑ j ∈ Finset.range (2 * T.R + t), size2 (T.x₁.step ((3 * T.R : ℕ) - j)) := by
    rw [Finset.sum_range_add]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => dim_nonneg _)
      (Finset.sum_le_sum fun s _ => le_of_eq ?_)
    simp only [P]
    congr 2
    push_cast
    ring
  simp only [mapVector, sectionDefect, Finset.sum_sub_distrib]
  linarith

variable [Infinite K]

theorem sum_step_dims_eq_moments {z : M.F} {ρ : ℕ} (hz : IsIntegerStep z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), size2 (z.step (ρ - j)) =
      (norm2 z ^ 2 + (2 * ρ + 1) * z.mean2 + ρ * (ρ + 1) * M.mass2) / 2 := by
  let D : Data2 M 1 := ⟨fun _ => 1, fun _ => by simp, fun v w h => (h (Subsingleton.elim v w)).elim,
    fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hq : ((1 : K), (0 : K)) ≠ 0 := by simp
  have hR : D.degree2 = ρ := by simp [Data2.degree2, D]
  have h2 : ∀ e, size2 (D.sectionSubmodule e) = ∑ j ∈ Finset.range e, size2 (z.step (ρ - j)) := fun e => by
    rw [D.dim_product_eq_sum_steps hq, supportFiltration_eval_one D _ hq, hR]
  calc _ = ∑ e ∈ Finset.range (2 * D.degree2), size2 (D.sectionSubmodule (e + 1)) := by
        rw [hR]
        exact Finset.sum_congr rfl fun e _ => (h2 (e + 1)).symm
    _ = _ := by
      rw [D.sum_dim_product_eq_norm_sq hq, supportFiltration_eval_one D _ hq, hR]
      simp [D]

theorem sum_sectionDefect_eq_norm_sq_sub_half {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.sectionDefect (e + 1) = (norm2 T.x₁ ^ 2 - norm2 (T.exists_geometric_base_change.supportFiltration.eval2 q) ^ 2) / 2 := by
  have h1 := sum_step_dims_eq_moments (T.integerStepOne.mono (by omega : T.R ≤ 3 * T.R))
  have h2 := T.exists_geometric_base_change.sum_dim_product_eq_norm_sq hq
  rw [T.totalRadius_eq_three_mul] at h2
  have hm : ∑ v, (T.exists_geometric_base_change.z v).mean2 = T.x₁.mean2 := by
    rw [Fin.sum_univ_three]
    show T.x₀.mean2 + T.x'.mean2 + T.x₁.mean2 = _
    linarith [T.firstMoment_add_eq_zero]
  simp only [sectionDefect, Finset.sum_sub_distrib]
  rw [h1, h2, hm]
  push_cast
  ring

theorem exists_window_entry_le_norm_gap {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.mapVector (s₀ + a) (u + 1) ≤ (norm2 T.x₁ ^ 2 - norm2 (T.exists_geometric_base_change.supportFiltration.eval2 q) ^ 2) / 2 := by
  refine exists_restriction T.map_vector_nonneg hW hT ?_
  rw [← T.sum_sectionDefect_eq_norm_sq_sub_half hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun e he => T.sectionDefect_nonneg_of_le_twice_radius (by
      simp only [Finset.mem_range] at he
      omega))
    (Finset.sum_le_sum fun t _ => ?_)
  exact (T.sum_antidiagonal_le (t + 1)).trans_eq (by rw [add_assoc])

end ThreePointData
end AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
