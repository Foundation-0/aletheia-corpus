/- Reading edition
Uses summation by parts to express the squared norm of the shifted generic fiber
filtration as a weighted sum of the dimension jumps ρ, and derives two-sided comparisons
for related weighted sums.
-/

module

public import P.Zeta.C.CyclicBinomialJetConstraints
import P.Auxiliary.J.JointMeasureMarginalsAndMoments
import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone MeasureTheory

theorem SummationByParts.sum_by_parts_square_weights (V : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (V j - V (j + 1)) * (j : ℝ) ^ 2 =
      ∑ n ∈ Finset.range M, (2 * (n : ℝ) + 1) * V (n + 1) - (M : ℝ) ^ 2 * V (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    push_cast
    ring

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem total_radius_eq_card_mul_radius : F.E.degree2 = k * F.radius8 := by
  simp [LocalModels.Data2.degree2, F.radius_eq]

theorem shifted_fiber_step_eq_map {p : ℚ × ℚ} (hp : F.E.IsAdapted p) (a : ℝ) :
    ((F.E.eval2 p).translate2 F.E.degree2).step a =
      (F.E.sectionSubmodule ((2 * (F.E.degree2 : ℤ) - ⌈a⌉ + 1).toNat)).map (evalRow p _) := by
  rw [Filtration2.step_translate, F.E.toData2.eval_step_eq_map hp]
  have h : F.E.toData2.stepIndex (a - (F.E.degree2 : ℝ)) = (2 * (F.E.degree2 : ℤ) - ⌈a⌉ + 1).toNat := by
    simp only [LocalModels.Data2.stepIndex, Int.ceil_sub_natCast]
    congr 1
    ring
  rw [h]

theorem shifted_fiber_step_ceil_eq {p : ℚ × ℚ} (hp : F.E.IsAdapted p) {a b : ℝ} (h : ⌈a⌉ = ⌈b⌉) :
    ((F.E.eval2 p).translate2 F.E.degree2).step a = ((F.E.eval2 p).translate2 F.E.degree2).step b := by
  rw [F.shifted_fiber_step_eq_map hp, F.shifted_fiber_step_eq_map hp, h]

theorem shifted_fiber_step_dim_nonpos {p : ℚ × ℚ} (hp : F.E.IsAdapted p) {a : ℝ} (ha : a ≤ 0) :
    val (((F.E.eval2 p).translate2 F.E.degree2).step a) = val (⊤ : A.M.Sub Unit) := by
  have hc : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
  rw [F.shifted_fiber_step_eq_map hp, F.E.toData2.eval_sections_eq_top hp (by omega)]

theorem shifted_fiber_step_dim_zero {p : ℚ × ℚ} (hp : F.E.IsAdapted p) {a : ℝ} (ha : 2 * (F.E.degree2 : ℝ) < a) :
    val (((F.E.eval2 p).translate2 F.E.degree2).step a) = 0 := by
  have hc : 2 * (F.E.degree2 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact ha)
  have h0 : (2 * (F.E.degree2 : ℤ) - ⌈a⌉ + 1).toNat = 0 := by omega
  rw [F.shifted_fiber_step_eq_map hp, FiniteRankModel.val_eq_dim, F.E.toData2.dim_eval_eq_dimensionIncrement hp, h0]
  simp [LocalModels.Data2.rho2]

theorem shifted_fiber_step_dim_eq_rho {p : ℚ × ℚ} (hp : F.E.IsAdapted p) {n : ℕ} (hn : n < 2 * F.E.degree2) :
    val (((F.E.eval2 p).translate2 F.E.degree2).step ((n : ℝ) + 1)) = F.E.rho2 (2 * F.E.degree2 - n) := by
  rw [F.shifted_fiber_step_eq_map hp, FiniteRankModel.val_eq_dim, F.E.toData2.dim_eval_eq_dimensionIncrement hp]
  have h1 : ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
  rw [h1]
  congr 1
  omega

theorem rho_nonneg {p : ℚ × ℚ} (hp : F.E.IsAdapted p) (e : ℕ) : 0 ≤ F.E.rho2 e := by
  rw [← F.E.toData2.dim_eval_eq_dimensionIncrement hp e, ← FiniteRankModel.val_eq_dim]
  exact Filtration2.val_nonneg _

theorem rho_le_one {p : ℚ × ℚ} (hp : F.E.IsAdapted p) (e : ℕ) : F.E.rho2 e ≤ 1 := by
  rw [← F.E.toData2.dim_eval_eq_dimensionIncrement hp e, ← FiniteRankModel.val_eq_dim, ← A.mass, ← FiniteRankModel.lattice_unitDim_eq]
  exact Filtration2.val_le_total _

theorem norm_sq_eq_rho_weighted_sum {p : ℚ × ℚ} (hp : F.E.IsAdapted p) :
    norm2 ((F.E.eval2 p).translate2 F.E.degree2) ^ 2 =
      ∑ n : Fin (k * (2 * F.radius8)), (2 * (n : ℝ) + 1) * F.E.rho2 ((k * (2 * F.radius8)) - n) := by
  have hN : k * (2 * F.radius8) = 2 * F.E.degree2 := by rw [F.total_radius_eq_card_mul_radius]; ring
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, V = fun j : ℕ => val (((F.E.eval2 p).translate2 F.E.degree2).step (j : ℝ)) := ⟨_, rfl⟩
  have hw : ∀ j : ℕ, 0 ≤ V j - V (j + 1) := fun j => by
    rw [hV]
    dsimp only
    push_cast
    exact sub_nonneg.2 (Filtration2.val_mono (((F.E.eval2 p).translate2 F.E.degree2).anti (by linarith)))
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ,
      μ = ∑ j ∈ Finset.range (2 * F.E.degree2 + 1), ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ) :=
    ⟨_, rfl⟩
  haveI : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun j _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hTranslatedDistributionEq : ((F.E.eval2 p).translate2 F.E.degree2).extendedGroupLaw = μ := by
    refine Filtration2.extendedGroupLaw_eq_of_tail _ fun a => ?_
    have hWeightedDiracIciEq : ∀ j ∈ Finset.range (2 * F.E.degree2 + 1),
        (ENNReal.ofReal (V j - V (j + 1)) • Measure.dirac (j : ℝ)) (Set.Ici a) =
          ENNReal.ofReal (val (((F.E.eval2 p).translate2 F.E.degree2).step (max a (j : ℝ))) -
            val (((F.E.eval2 p).translate2 F.E.degree2).step (max a ((j + 1 : ℕ) : ℝ)))) := by
      intro j _
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici, hV]
      dsimp only
      push_cast
      by_cases haj : a ≤ (j : ℝ)
      · rw [Set.indicator_of_mem (show (j : ℝ) ∈ Set.Ici a from haj), Pi.one_apply, mul_one,
          max_eq_right haj, max_eq_right (by linarith)]
      · push_neg at haj
        rw [Set.indicator_of_notMem (show (j : ℝ) ∉ Set.Ici a from not_le.2 haj), mul_zero,
          max_eq_left haj.le]
        by_cases hALe8 : a ≤ (j : ℝ) + 1
        · have h1 : ⌈a⌉ = (j : ℤ) + 1 := by
            rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
          have h2 : ⌈(j : ℝ) + 1⌉ = (j : ℤ) + 1 := by rw [Int.ceil_add_one, Int.ceil_natCast]
          rw [max_eq_right hALe8, F.shifted_fiber_step_ceil_eq hp (h1.trans h2.symm), sub_self, ENNReal.ofReal_zero]
        · push_neg at hALe8
          rw [max_eq_left hALe8.le, sub_self, ENNReal.ofReal_zero]
    have hnn : ∀ j ∈ Finset.range (2 * F.E.degree2 + 1),
        0 ≤ val (((F.E.eval2 p).translate2 F.E.degree2).step (max a (j : ℝ))) -
          val (((F.E.eval2 p).translate2 F.E.degree2).step (max a ((j + 1 : ℕ) : ℝ))) := fun j _ =>
      sub_nonneg.2 (Filtration2.val_mono (((F.E.eval2 p).translate2 F.E.degree2).anti
        (max_le_max le_rfl (by push_cast; linarith))))
    rw [measureReal_def, hμ, Measure.finsetSum_apply, Finset.sum_congr rfl hWeightedDiracIciEq,
      ← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
    have hStepSumTelescopes := Finset.sum_range_sub'
      (fun j : ℕ => val (((F.E.eval2 p).translate2 F.E.degree2).step (max a (j : ℝ)))) (2 * F.E.degree2 + 1)
    rw [hStepSumTelescopes, F.shifted_fiber_step_dim_zero hp (a := max a ((2 * F.E.degree2 + 1 : ℕ) : ℝ))
      (lt_of_lt_of_le (by push_cast; linarith) (le_max_right _ _)), sub_zero]
    by_cases ha : a ≤ 0
    · rw [Nat.cast_zero, max_eq_right ha, F.shifted_fiber_step_dim_nonpos hp le_rfl, F.shifted_fiber_step_dim_nonpos hp ha]
    · push_neg at ha
      rw [Nat.cast_zero, max_eq_left ha.le]
  rw [Filtration2.norm_sq_eq_integral_sq, hTranslatedDistributionEq, hμ,
    integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  rw [Finset.sum_congr rfl fun j _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw j), smul_eq_mul]]
  rw [SummationByParts.sum_by_parts_square_weights V (2 * F.E.degree2)]
  have hV0 : V (2 * F.E.degree2 + 1) = 0 := by
    rw [hV]
    exact F.shifted_fiber_step_dim_zero hp (by push_cast; linarith)
  rw [hV0, mul_zero, sub_zero,
    Fin.sum_univ_eq_sum_range (fun n => (2 * (n : ℝ) + 1) * F.E.rho2 (k * (2 * F.radius8) - n)), hN]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [hV]
  dsimp only
  push_cast
  rw [F.shifted_fiber_step_dim_eq_rho hp hn]

theorem floor_weighted_rho_le_norm_sq {p : ℚ × ℚ} (hp : F.E.IsAdapted p) :
    ∑ n : Fin (k * (2 * F.radius8)), (((n : ℕ) / k : ℕ) : ℝ) * F.E.rho2 ((k * (2 * F.radius8)) - n) ≤
      norm2 ((F.E.eval2 p).translate2 F.E.degree2) ^ 2 / (2 * k) := by
  rw [F.norm_sq_eq_rho_weighted_sum hp, Finset.sum_div]
  refine Finset.sum_le_sum fun n _ => ?_
  have hρ := F.rho_nonneg hp (k * (2 * F.radius8) - n)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have := n.2
    simp [hk] at this
  · have hKPos7 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 : (((n : ℕ) / k : ℕ) :    ℝ) ≤ (2 * (n : ℝ) + 1) / (2 * k) :=
      calc (((n : ℕ) / k : ℕ) : ℝ)    ≤ ((n : ℕ) : ℝ) / k := Nat.cast_div_le
        _ ≤ (2 * (n : ℝ) + 1) / (2    * k) := by
          rw [div_le_div_iff₀ hKPos7 (by positivity)]
          nlinarith
    calc (((n : ℕ) / k : ℕ) : ℝ) *    F.E.rho2 (k * (2 * F.radius8) - n)
        ≤ (2 * (n : ℝ) + 1) / (2 *    k) * F.E.rho2 (k * (2 * F.radius8) - n) :=
          mul_le_mul_of_nonneg_right  h1 hρ
      _ = (2 * (n : ℝ) + 1) * F.E.rho2 (k * (2 * F.radius8) - n) / (2 * k) := by ring

theorem norm_sq_sub_le_weighted_rho {p : ℚ × ℚ} (hp : F.E.IsAdapted p) :
    norm2 ((F.E.eval2 p).translate2 F.E.degree2) ^ 2 / (2 * k) - 2 * k * (2 * F.radius8 : ℕ) ≤
      ∑ n : Fin (k * (2 * F.radius8)), ((n : ℝ) / k - 1) * F.E.rho2 ((k * (2 * F.radius8)) - n) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  have hKPos7 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [F.norm_sq_eq_rho_weighted_sum hp]
  have hS : ∑ n : Fin (k * (2 * F.radius8)), F.E.rho2 (k * (2 * F.radius8) - n) ≤ (k : ℝ) * (2 * F.radius8) := by
    calc ∑ n : Fin (k * (2 * F.radius8)), F.E.rho2 (k * (2 * F.radius8) - n)
        ≤ ∑ _n : Fin (k * (2 * F.radius8)), (1 : ℝ) := Finset.sum_le_sum fun n _ => F.rho_le_one hp _
      _ = (k : ℝ) * (2 * F.radius8) := by simp
  have hS0 : 0 ≤ ∑ n : Fin (k * (2 * F.radius8)), F.E.rho2 (k * (2 * F.radius8) - n) :=
    Finset.sum_nonneg fun n _ => F.rho_nonneg hp _
  have heq : ∑ n : Fin (k * (2 * F.radius8)), ((n : ℝ) / k - 1) * F.E.rho2 (k * (2 * F.radius8) - n) =
      (∑ n : Fin (k * (2 * F.radius8)), (2 * (n : ℝ) + 1) * F.E.rho2 (k * (2 * F.radius8) - n)) / (2 * k) -
        (1 + 1 / (2 * k)) * ∑ n : Fin (k * (2 * F.radius8)), F.E.rho2 (k * (2 * F.radius8) - n) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
    ring
  rw [heq]
  have hInvTwoKLeHalf : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm : 1 / (2 * (k : ℝ)) * ∑ n : Fin (k * (2 * F.radius8)), F.E.rho2 (k * (2 * F.radius8) - n) ≤
      1 / 2 * ∑ n : Fin (k * (2 * F.radius8)), F.E.rho2 (k * (2 * F.radius8) - n) :=
    mul_le_mul_of_nonneg_right hInvTwoKLeHalf hS0
  have hKMulTwoRNonneg : (0 : ℝ) ≤ (k : ℝ) * (2 * F.radius8) := by positivity
  push_cast
  nlinarith

end UniformNodeData

end ZetaTheory.Probabilistic
