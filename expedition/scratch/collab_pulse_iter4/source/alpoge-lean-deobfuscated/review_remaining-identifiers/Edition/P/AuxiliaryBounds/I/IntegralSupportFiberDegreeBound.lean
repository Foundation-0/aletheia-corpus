/- Reading edition
Combines section degree estimates, local defects and support filtration bounds to control
the generic fiber degree at (Q, 1) for translation matrices.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.G.GenericFibreDegreeEstimates
public import P.Auxiliary.I.IntegralEvaluationVolumeEstimates
public import P.Auxiliary.P.PrimeValuationLogBounds
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.D.DiscriminantNodeErrorBounds
public import P.Auxiliary.J.JointJetDegreeLowerBounds
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.S.SaturatedFiltrationLocalPairing
public import P.ZeroEstimates.P.PadicValuationWeightsFromLocalDefect
public import P.Auxiliary.S.SaturatedFiltrationApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace IntegralSupportEstimates
open ArithmeticModel LocalModels

variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k)

theorem height_nat_one {Q : ℕ} (hQ : 1 ≤ Q) : ht ((Q : ℤ), (1 : ℤ)) = Real.log Q := by
  simp [ht, Int.natAbs_natCast, Nat.max_eq_left hQ]

theorem combined_span_mono {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) {j : ℕ} (hj : j < 2 * E.degree2)
    (s : Finset Nat.Primes) :
    d.deg (E.sectionSubmodule (j + 1)) - d.deg (E.sectionSubmodule j) + FiniteRankModel.size2 (E.sectionSubmodule j) * ht p -
        j * ht p * FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) +
        ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (evalRow p (j + 1)) (E.sectionSubmodule (j + 1)) -
        2 * sizeLogCost (2 * j + 1) - 3 * sizeLogCost (4 * E.degree2 + 1) ≤
      d.deg ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) := by
  have hw : ∀ e, A.Generated (E.sectionSubmodule e) := fun e => ArithmeticModel.generated_sections_of_finite_basic E.toData2 E.fin e
  have h1 := d.adjustedDegree_add_defects_le_volume (ν := LocalPointData.triv A) (evalRow p (j + 1)) (hw (j + 1)) s
    (by simp [LocalPointData.triv])
  have h2 := IntegralEvaluation.adjusted_degree_shift_matrix_le d (LocalPointData.triv A) hc (hw j)
  have h3 := IntegralEvaluation.eval_volume_le d E hc hp hj
  rw [IntegralEvaluation.eval_kernel_eq_shift_image E hp j, IntegralEvaluation.eval_image_eq_step E hp j] at h1
  simp only [DegreeTheory.adjustedDegree_triv] at h1 h2
  linarith

theorem dim_genericFiber_step_eq_rho {p : ℤ × ℤ} (hp : E.IsAdapted (intPairToRat p)) (j : ℕ) :
    FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) = E.rho2 (j + 1) := by
  rw [← IntegralEvaluation.eval_image_eq_step E hp j]
  have h0 : intPairToRat p ≠ 0 := hp.1
  have := (E.toData2.generatedFamily (j + 1)).dim_eval_eq_growthRate h0
  rw [E.toData2.eval_generatedFamily_off_support (j + 1) hp, E.toData2.growthRate_generatedFamily] at this
  simpa [ArithmeticModel.mapIntMatrix, IntegralEvaluation.cast_evalRow_rat] using this

theorem dim_sections_succ (j : ℕ) : FiniteRankModel.size2 (E.sectionSubmodule (j + 1)) = FiniteRankModel.size2 (E.sectionSubmodule j) + E.rho2 (j + 1) := by
  simp [LocalModels.Data2.rho2]

theorem mul_rho_sub_degree_le_dim_saturated (e : ℕ) : e * E.rho2 e - (E.toData2.generatedFamily e).degree4 ≤ FiniteRankModel.size2 (E.toData2.shiftPreimageFamily e e) := by
  have hm := (E.toData2.generatedFamily e).monotone_growth_deficit
  have ht := (E.toData2.generatedFamily_hasFiniteDegree e).tendsto_pairing
  have := hm.ge_of_tendsto ht e
  rw [E.toData2.growthRate_generatedFamily] at this
  have hb : (E.toData2.generatedFamily e).b e = E.toData2.shiftPreimageFamily e e := rfl
  rw [hb] at this
  linarith

theorem fiber_D_eq_sum_neg_step_degree2 {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.IsAdapted (intPairToRat p)) :
    d.D (E.eval2 (intPairToRat p)) = ∑ j ∈ Finset.range (2 * E.degree2), -d.deg ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) := by
  have := PrimeDefects2.fiber_D_eq_sum_neg_step_degree d E hc
  rwa [E.toData2.supportFiltration_eval_of_adapted hp] at this

theorem support_degree_le_gram_sub_norm_sq {p : ℚ × ℚ} (hp : p ≠ 0) :
    E.supportFiltration.degree4 ≤ ∑ v, pairing2 (E.z v) (E.supportFiltration.eval2 (-(E.g v 0 1), E.g v 0 0)) - norm2 (E.supportFiltration.eval2 p) ^ 2 := by
  have h1 := E.toData2.filtrationScore_supportFiltration
  have h2 := E.supportFiltration.generic_self_eq_fiber_norm_sq hp
  have h3 : ∀ v, E.supportFiltration.truncatedLocalPairing (E.g v) (E.z v) (E.R v) ≤ pairing2 (E.z v) (E.supportFiltration.eval2 (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (LocalModels.truncated_local_pairing_bounds (E.det v) E.supportFiltration (E.z v) (E.R v) (E.int v)).2
  simp only [LocalModels.Data2.filtrationScore] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem terminal_sections_degree_lower (hR : 1 ≤ E.degree2) :
    ∑ v, -d.D (E.z v) - 90 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) ≤ d.deg (E.sectionSubmodule (2 * E.degree2)) := by
  have := SupportReduction.degree_sections_lower_with_defects E d hR (e := 2 * E.degree2) (by omega) ∅
  simpa using this

theorem degree_sections_zero : d.deg (E.sectionSubmodule 0) = 0 := by
  have : E.sectionSubmodule 0 = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  rw [this, ← DegreeTheory.adjustedDegree_triv d, DegreeTheory.adjustedDegree_bot]

theorem translation_form_apply_nat_one (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1]) (Q : ℕ) (v : Fin k) :
    E.u v ((Q : ℤ), (1 : ℤ)) = (Q : ℤ) + (v : ℕ) := by
  simp [ArithmeticModel.IntegralSupportData.u, hg v]

theorem exists_primes_dimension_gap_le_defect (d : DegreeTheory A) (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e)
    (he : e ≤ 2 * E.degree2) :
    ∃ s : Finset Nat.Primes, Real.log Q * (FiniteRankModel.size2 (E.shiftPreimageFamily e e) - FiniteRankModel.size2 (E.sectionSubmodule e)) ≤
      ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (evalRow ((Q : ℤ), (1 : ℤ)) e) (E.sectionSubmodule e) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.IsAdapted (intPairToRat ((Q : ℤ), (1 : ℤ))) := Branch2.branch_integral_support_is_adapted E hg hQ
  obtain ⟨c, hc0, hcs, hτ⟩ := exists_weights_padicVal_le_defect E hc hp he₁ he
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (IntegralEvaluation.finite_prime_divisors (IntegralEvaluation.u_ne_zero_of_adapted E hp v)).toFinset with hs
  refine ⟨s, ?_⟩
  have hw : A.Generated (E.sectionSubmodule e) := ArithmeticModel.generated_sections_of_finite_basic E.toData2 E.fin e
  have hfin : ∀ ℓ : Nat.Primes, A.localMapDefect ℓ (evalRow ((Q : ℤ), (1 : ℤ)) e) (E.sectionSubmodule e) ≠ ⊤ :=
    fun ℓ => ArithmeticModel.extendedLocalDefect_ne_top ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v ≤
      A.localDefect ℓ (evalRow ((Q : ℤ), (1 : ℤ)) e) (E.sectionSubmodule e) := fun ℓ => by
    rw [ArithmeticModel.localDefect_eq_toReal]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have hPrimeLogNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ := by
    intro v
    rw [IntegralEvaluation.factor_log_sum_eq (s := s) (u := E.u v ((Q : ℤ), (1 : ℤ))) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    rw [translation_form_apply_nat_one E hg Q v]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  calc Real.log Q * (FiniteRankModel.size2 (E.shiftPreimageFamily e e) - FiniteRankModel.size2 (E.sectionSubmodule e)) = ∑ v, c v * Real.log Q := by
        rw [← hcs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v ((Q : ℤ), (1 : ℤ))) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (evalRow ((Q : ℤ), (1 : ℤ)) e) (E.sectionSubmodule e) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (hPrimeLogNonneg ℓ)

theorem sizeLogCost_mono {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') : sizeLogCost m ≤ sizeLogCost m' := by
  unfold sizeLogCost
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmm : (m : ℝ) ≤ m' := by exact_mod_cast h
  have hl : Real.log (2 * m) ≤ Real.log (2 * m') := Real.log_le_log (by positivity) (by linarith)
  have hLogTwoMNonneg : 0 ≤ Real.log (2 * m) := Real.log_nonneg (by linarith)
  exact mul_le_mul hmm hl hLogTwoMNonneg (by linarith)

theorem translation_fiber_step_degree_lower (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) {j : ℕ}
    (hj : j < 2 * E.degree2) :
    d.deg (E.sectionSubmodule (j + 1)) - d.deg (E.sectionSubmodule j) - Real.log Q * (E.toData2.generatedFamily (j + 1)).degree4 -
        5 * sizeLogCost (4 * E.degree2 + 1) ≤ d.deg ((E.eval2 (intPairToRat ((Q : ℤ), (1 : ℤ)))).step (E.degree2 - j)) := by
  have hc : IsCoprime ((Q : ℤ), (1 : ℤ)).1 ((Q : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  have hp : E.IsAdapted (intPairToRat ((Q : ℤ), (1 : ℤ))) := Branch2.branch_integral_support_is_adapted E hg hQ
  obtain ⟨s, hs⟩ := exists_primes_dimension_gap_le_defect E d hg hQ (e := j + 1) (by omega) (by omega)
  have h := combined_span_mono d E hc hp hj s
  rw [dim_genericFiber_step_eq_rho E hp j, height_nat_one hQ] at h
  have h3 := mul_rho_sub_degree_le_dim_saturated E (j + 1)
  have h4 := dim_sections_succ E j
  have hm : sizeLogCost (2 * j + 1) ≤ sizeLogCost (4 * E.degree2 + 1) := sizeLogCost_mono (by omega) (by omega)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  push_cast at h5 h
  nlinarith

theorem stepIndex_eq_succ_of_mem_Ioc {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.degree2 : ℝ) - j - 1) (E.degree2 - j)) :
    E.toData2.stepIndex a = j + 1 := by
  have hc : ⌈a⌉ = (E.degree2 : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [LocalModels.Data2.stepIndex, hc]
  omega

theorem sum_generated_degree_le_support_degree : ∑ j ∈ Finset.range (2 * E.degree2), (E.toData2.generatedFamily (j + 1)).degree4 ≤ E.supportFiltration.degree4 := by
  set f : ℝ → ℝ := fun a => (E.supportFiltration.step a).degree4 with hf
  have hfNonneg : ∀ a, 0 ≤ f a := fun a => LocalModels.SaturatedFamily.degree_nonneg _
  have hint : Integrable f := LocalModels.StepIntegrability.integrable_step_degree E.supportFiltration
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.degree2 : ℝ) - j - 1) (E.degree2 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.degree2)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hIntegralDegree : ∀ j, ∫ a in s j, f a = (E.toData2.generatedFamily (j + 1)).degree4 := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.toData2.generatedFamily (j + 1)).degree4)
      (fun a ha => by simp only [hf]; rw [show E.supportFiltration.step a = E.toData2.generatedFamily (E.toData2.stepIndex a) from rfl,
        stepIndex_eq_succ_of_mem_Ioc E ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.degree2), (E.toData2.generatedFamily (j + 1)).degree4
      = ∑ j ∈ Finset.range (2 * E.degree2), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (hIntegralDegree j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.degree2), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall hfNonneg)
    _ = E.supportFiltration.degree4 := rfl

end IntegralSupportEstimates

theorem translation_fiber_D_upper {A : ArithmeticModel} {d : DegreeTheory A} (hA : d.DegreeEstimates 2000) {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k)
    {R Q : ℕ} (hk : 1 ≤ k) (hR1 : 1 ≤ R) (hQ : 1 ≤ Q) (hR : ∀ v, E.R v = R) (hH : E.H = k)
    (hg : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1]) :
    d.D (E.eval2 (intPairToRat (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (∑ v, pairing2 (E.z v) (E.supportFiltration.eval2 (intPairToRat (-((v : ℕ) : ℤ), 1))) -
        norm2 (E.eval2 (intPairToRat (Q, 1))) ^ 2) +
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
  classical
  set p : ℤ × ℤ := ((Q : ℤ), (1 : ℤ)) with hpDef
  have hc : IsCoprime p.1 p.2 := isCoprime_one_right
  have hp : E.IsAdapted (intPairToRat p) := Branch2.branch_integral_support_is_adapted E hg hQ
  have hTotalRadius : E.degree2 = k * R := by
    simp [LocalModels.Data2.degree2, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hOneLeRadius : 1 ≤ E.degree2 := by rw [hTotalRadius]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have hD := IntegralSupportEstimates.fiber_D_eq_sum_neg_step_degree2 d E hc hp
  have hsum : ∑ j ∈ Finset.range (2 * E.degree2), -d.deg ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) ≤
      ∑ j ∈ Finset.range (2 * E.degree2), (-(d.deg (E.sectionSubmodule (j + 1)) - d.deg (E.sectionSubmodule j)) +
        Real.log Q * (E.toData2.generatedFamily (j + 1)).degree4 + 5 * sizeLogCost (4 * E.degree2 + 1)) :=
    Finset.sum_le_sum fun j hj => by
      have := IntegralSupportEstimates.translation_fiber_step_degree_lower d E hg hQ (Finset.mem_range.1 hj)
      linarith
  have hDegTelescope : ∑ j ∈ Finset.range (2 * E.degree2), (d.deg (E.sectionSubmodule (j + 1)) - d.deg (E.sectionSubmodule j)) =
      d.deg (E.sectionSubmodule (2 * E.degree2)) - d.deg (E.sectionSubmodule 0) := Finset.sum_range_sub (fun j => d.deg (E.sectionSubmodule j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.degree2), (-(d.deg (E.sectionSubmodule (j + 1)) - d.deg (E.sectionSubmodule j)) +
        Real.log Q * (E.toData2.generatedFamily (j + 1)).degree4 + 5 * sizeLogCost (4 * E.degree2 + 1)) =
      -(d.deg (E.sectionSubmodule (2 * E.degree2)) - d.deg (E.sectionSubmodule 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.degree2), (E.toData2.generatedFamily (j + 1)).degree4 +
        ((2 * E.degree2 : ℕ) : ℝ) * (5 * sizeLogCost (4 * E.degree2 + 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, hDegTelescope, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD] at hsum
  have hΓ := IntegralSupportEstimates.terminal_sections_degree_lower d E hOneLeRadius
  rw [Finset.sum_neg_distrib] at hΓ
  have hDegAux := IntegralSupportEstimates.degree_sections_zero d E
  have hRadiusAux := IntegralSupportEstimates.sum_generated_degree_le_support_degree E
  have hDiscAux := IntegralSupportEstimates.support_degree_le_gram_sub_norm_sq E (p := intPairToRat p) hp.1
  rw [E.toData2.supportFiltration_eval_of_adapted hp] at hDiscAux
  have hDiscFactor : ∀ v, (-(E.g v 0 1), E.g v 0 0) = intPairToRat (-((v : ℕ) : ℤ), 1) := fun v => by
    simp [E.cast v, hg v, intMatrixCast, intPairToRat]
  simp only [hDiscFactor] at hDiscAux
  have hRadiusBound := IntegralEvaluation.tower_error_le E.degree2
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hTotalRadiusReal : (E.degree2 : ℝ) = k * R := by exact_mod_cast hTotalRadius
  have hHEqK : (E.H : ℝ) = k := by exact_mod_cast hH
  have hLogNonneg : 0 ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := Real.log_nonneg (by nlinarith)
  have hLogHRLe : Real.log (2 * E.H * E.degree2) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [hHEqK, hTotalRadiusReal]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hLogRLe : Real.log (2 * E.degree2) ≤ Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [hTotalRadiusReal]; exact Real.log_le_log (by positivity) (by nlinarith)
  have hcast : ((2 * E.degree2 : ℕ) : ℝ) = 2 * (E.degree2 : ℝ) := by push_cast; ring
  rw [hcast] at hRadiusBound hsum
  have hKSqLeCube : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hsq : (E.degree2 : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [hTotalRadiusReal]; ring
  have hA : 90 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤
      90 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left hLogHRLe (by positivity)
  have hB : 200 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.degree2) ≤
      200 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    rw [← hsq]; exact mul_le_mul_of_nonneg_left hLogRLe (by positivity)
  have hC : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (4 * (k : ℝ) ^ 2 * R) ≤
      2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Real.log (4 * (k : ℝ) ^ 2 * R) := by
    have : 290 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) ≤ 2000 * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 := by
      have hRSqNonneg : 0 ≤ (R : ℝ) ^ 2 := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right this hLogNonneg
  have hMulBound := mul_le_mul_of_nonneg_left (hRadiusAux.trans hDiscAux) hL
  rw [hDegAux] at hsum
  linarith

end ZeroEstimates
