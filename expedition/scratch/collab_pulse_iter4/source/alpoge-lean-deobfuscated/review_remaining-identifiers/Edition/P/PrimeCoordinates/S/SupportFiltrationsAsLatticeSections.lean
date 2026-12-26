/- Reading edition
Relates stepped support filtrations at nodes to lattices of rational sections,
characterizing membership through local expansions and specialization of generated
sections at points.
-/

module
public import P.PrimeCoordinates.P.PolynomialCoordinateSectionsTensor
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiberBounds
open LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

def component2 (D : Data2 M k) (v : Fin k) (a : ℤ) : Submodule K M.W := toSubmodule2 ((D.z v).step a)

private theorem chartMatrix_coe (a : K) : chartMatrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl

variable {D : Data2 M k} {b : Fin k → K}
theorem shiftedStep_antitone (v : Fin k) : Antitone (component2 D v) := fun _ _ h => toSubmodule_mono ((D.z v).anti (Int.cast_le.2 h))
theorem shiftedStep_eq_bot_of_gt (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : component2 D v a = ⊥ := by
  have hle := SubmoduleModel.Sub.le_iff_pointwise.1 ((D.z v).anti (by exact_mod_cast ha : (D.R v : ℝ) + 1 ≤ a))
  rw [(D.int v).2.2] at hle
  refine eq_bot_iff.2 fun x hx => ?_
  simpa [Submodule.mem_bot, funext_iff] using hle (mem_to_submodule_iff_const_mem.1 hx)

variable (hg : ∀ v, D.g v = chartMatrix (b v : OnePoint K))
include hg
theorem injective_chart_parameter : Function.Injective b := by
  intro v w h
  by_contra hvw
  simpa [hg, chartMatrix_coe, h] using D.pairwise_first_rows_independent hvw
theorem productPolynomial_eq_nodePoly : D.productPolynomial_mul = nodePoly b fun v => 2 * D.R v := by
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [hg v, chartMatrix_coe, linearForm, sub_eq_add_neg]
theorem mem_sections_iff_forall {e : ℕ} {x : Fin e → M.W} : x ∈ (D.sectionSubmodule e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ component2 D v (D.R v - (j : ℕ))) ∧ act2 M.W (symPowMatrix (chartMatrix (b v : OnePoint K)) e) u = x := by
  rw [Data2.sectionSubmodule, ← Finset.inf_univ_eq_iInf, SubmoduleModel.Sub.val_finset_inf, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  refine forall_congr' fun v => ?_
  rw [← hg v, SubmoduleModel.Sub.mem_map2]
  refine exists_congr fun u => and_congr_left' ?_
  simp only [mem_sigmaTensor_iff, component2, mem_to_submodule_iff_const_mem]
  push_cast
  rfl

theorem globalSection_of_mem_sections {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.sectionSubmodule e).1) {c : ℤ} (hc : c + e ≤ D.degree2 + 1) :
    coefficientSpace b (component2 D) c ((polyToRatFunc (nodePoly b D.R))⁻¹ • copyIndex K e x) := by
  refine ⟨fun v => ?_, fun s hs => smul_mem_regularTensor (inv_mem_regularSubalgebra (eval_nodePoly_ne_zero D.R hs))
    (by rw [polyTensor_apply]; exact sum_mem fun i _ => tmul_mem_local_sections (algebraMap_mem_regularSubalgebra s _) trivial), ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (mem_sections_iff_forall hg).1 hx v
    obtain ⟨q, hqProp, hPowLe23⟩ := nodePoly_factor_at D.R (injective_chart_parameter hg) v
    rw [polyTensor_chartMatrix_symPow, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    have e1 : (polyToRatFunc (nodePoly b D.R))⁻¹ * polyToRatFunc ((X - C (b v)) ^ (j : ℕ)) =
        wittVariables (b v) ^ (-((D.R v : ℤ) - (j : ℕ))) * (polyToRatFunc q)⁻¹ := by
      rw [hPowLe23, map_mul, map_pow, map_pow, algebraMap_X_sub_C, neg_sub, zpow_sub₀ (xSubC_ne_zero _), zpow_natCast, zpow_natCast]
      field_simp
    rw [smul_tmul', smul_eq_mul, e1, ← smul_eq_mul, ← smul_tmul']
    exact tmul_mem_localLattice _ (inv_mem_regularSubalgebra hqProp) (hu j)
  · rw [smul_smul, polyTensor_apply, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, inv_mul_eq_div]
    refine tmul_mem_local_sections (X_zpow_mul_div_mem_infty c (nodePoly_ne_zero b D.R) ?_) trivial
    rw [natDegree_X_pow, natDegree_nodePoly]
    simp only [Data2.degree2] at hc
    omega

theorem polyTensor_mem_gen_of_sections {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.sectionSubmodule e).1) {c : ℤ} (hc : c + e ≤ D.degree2 + 1) :
    copyIndex K e x ∈ gen b (component2 D) c := by
  exact (Submodule.smul_mem_iff _ (inv_ne_zero (algebraMap_ne_zero2 (nodePoly_ne_zero _ _)))).1
    (Submodule.subset_span (s := {w | coefficientSpace b (component2 D) c w}) (globalSection_of_mem_sections hg hx hc))

theorem polyTensor_mem_gen_of_shiftSpan {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.shiftSpan e e').1) {c : ℤ}
    (hc : c + e ≤ D.degree2 + 1) : copyIndex K e' x ∈ gen b (component2 D) c := by
  rw [Data2.shiftSpan, FiniteRankModel.iSup_val] at hx
  refine Submodule.iSup_induction _ (motive := fun x => copyIndex K e' x ∈ gen b (component2 D) c) hx (fun i y hy => ?_)
    (by simp) (fun _ _ hy hy' => by simpa using add_mem hy hy')
  obtain ⟨x0, hx0, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [polyTensor_multMatrix (by rw [natDegree_X_pow]; omega)]
  exact Submodule.smul_mem _ _ (polyTensor_mem_gen_of_sections hg hx0 hc)

theorem polyTensor_mem_gen_of_saturated {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.shiftPreimageFamily e e).1) {c : ℤ} (hc : c + e ≤ D.degree2 + 1) :
    copyIndex K e y ∈ gen b (component2 D) c := by
  have h := polyTensor_mem_gen_of_shiftSpan hg ((min_le_left _ _).trans (Nat.le_add_right e (2 * D.degree2))) hy
    (c := c) (by push_cast; omega)
  rw [polyTensor_multMatrix (le_of_eq (by rw [productPolynomial_eq_nodePoly hg, natDegree_nodePoly, Data2.degree2, Finset.mul_sum]))] at h
  exact (Submodule.smul_mem_iff _ (algebraMap_ne_zero2 (productPolynomial_eq_nodePoly hg ▸ nodePoly_ne_zero _ _))).1 h

theorem coeff_mem_shiftedStep_of_nodePoly {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ localNodeWeight (b v) (component2 D v))
    (h : ∑ j : Fin e, polyToRatFunc ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = polyToRatFunc (nodePoly b D.R) • w) (j : Fin e) :
    u j ∈ component2 D v (D.R v - (j : ℕ)) := by
  by_contra hj
  obtain ⟨φ, hPhiNeZero, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have hPhiVanish : ∀ y ∈ component2 D v (D.R v - (j : ℕ)), φ y = 0 := fun y hy => by
    simpa [hφ] using Submodule.mem_map_of_mem (f := φ) hy
  have hO := xSubC_zpow_mul_co_mem_regular (shiftedStep_antitone v) hPhiVanish hw
  obtain ⟨q, -, hPowLe23⟩ := nodePoly_factor_at D.R (injective_chart_parameter hg) v
  have hCongr := congrArg (co φ) h
  rw [co_sum_tmul, LinearMap.map_smul, hPowLe23, map_mul, map_pow, algebraMap_X_sub_C, smul_eq_mul] at hCongr
  have hR : wittVariables (b v) ^ D.R v = wittVariables (b v) ^ ((j : ℕ) + 1) * wittVariables (b v) ^ (((D.R v : ℤ) - (j : ℕ)) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (xSubC_ne_zero _)]; congr 1; push_cast; ring
  refine hPhiNeZero (coeff_eq_zero_of_X_sub_C_pow_dvd (fun i => φ (u i)) j (X_sub_C_pow_dvd_of_regular (mul_mem (algebraMap_mem_regularSubalgebra _ q) hO) ?_))
  rw [hCongr, hR]; ring

variable [IsAlgClosed K]
theorem exists_mem_sections_of_globalSection {c : ℤ} {w} (hw : coefficientSpace b (component2 D) c w) {e : ℕ} (he : (D.degree2 : ℤ) < c + e) :
    ∃ x ∈ (D.sectionSubmodule e).1, copyIndex K e x = polyToRatFunc (nodePoly b D.R) • w := by
  have hP := algebraMap_ne_zero2 (nodePoly_ne_zero b D.R)
  have hreg : ∀ s : K, polyToRatFunc (nodePoly b D.R) • w ∈ regularTensorSubmodule (s : OnePoint K) (⊤ : Submodule K M.W) := fun s => by
    by_cases hs : ∃ v, s = b v
    · obtain ⟨v, rfl⟩ := hs
      obtain ⟨q, -, hPowLe23⟩ := nodePoly_factor_at D.R (injective_chart_parameter hg) v
      rw [hPowLe23, map_mul, map_pow, algebraMap_X_sub_C, mul_comm, mul_smul]
      exact smul_mem_regularTensor (algebraMap_mem_regularSubalgebra _ _) (xSubC_pow_smul_mem_regularTensor (shiftedStep_eq_bot_of_gt v) (hw.node v))
    · exact smul_mem_regularTensor (algebraMap_mem_regularSubalgebra _ _) (hw.off s (not_exists.1 hs))
  obtain ⟨e0, y, hy⟩ := exists_polynomial_of_regular_at_finite hreg
  have hinf : (RatFunc.X ^ c * (polyToRatFunc (nodePoly b D.R))⁻¹) • copyIndex K e0 y ∈ regularTensorSubmodule OnePoint.infty (⊤ : Submodule K M.W) := by
    rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty
  obtain ⟨x, hx⟩ := exists_polyTensor_degree_bound y (nodePoly_ne_zero b D.R) (by rw [natDegree_nodePoly]; exact he) hinf
  refine ⟨x, (mem_sections_iff_forall hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hMemW : act2 M.W (symPowMatrix (chartMatrix (b v : OnePoint K)) e)
      (act2 M.W (symPowMatrix (chartMatrix ((-b v : K) : OnePoint K)) e) x) = x := by
    rw [arithmeticAction_comp_apply, ← symPowMatrix_mul, show chartMatrix ((-b v : K) : OnePoint K) * chartMatrix (b v : OnePoint K) = 1 by
      simp [chartMatrix_coe, Matrix.one_fin_two], symPowMatrix_one, arithmeticAction_one_apply]
  refine ⟨_, fun j => coeff_mem_shiftedStep_of_nodePoly hg v (hw.node v) ?_ j, hMemW⟩
  rw [← polyTensor_chartMatrix_symPow, hMemW, hx, hy]

theorem mem_genericFiber_step_of_mem_gen {c : ℤ} {w} (hw : w ∈ gen b (component2 D) c) {s : K} {x : M.W} (hx : SpecializesTo s w x) :
    x ∈ toSubmodule2 ((D.supportFiltration.eval2 (s, 1)).step c) := by
  have hle : gen b (component2 D) c ≤ clear (D.generatedFamily (D.stepIndex c)).sat.mul := by
    refine Submodule.span_le.2 fun w' hw' => ?_
    obtain ⟨y, hy, hy'⟩ := exists_mem_sections_of_globalSection hg hw' (e := D.stepIndex c) (by simp only [Data2.stepIndex, Int.ceil_intCast]; omega)
    exact ⟨nodePoly b D.R, nodePoly_ne_zero _ _, D.stepIndex c, y, SubmoduleModel.Sub.le_iff_pointwise.1 (D.sections_le_saturatedFamily le_rfl) hy, hy'.symm⟩
  rw [SaturatedFiltration.eval2, IsFiltration.toFiltration_step]
  exact eval_mem_generic_fiber (D.generatedFamily (D.stepIndex c)) (hle hw) hx

theorem exists_restricted_action {c : ℤ} {s : K} {x : M.W} (hx : x ∈ toSubmodule2 ((D.supportFiltration.eval2 (s, 1)).step c)) :
    ∃ w ∈ gen b (component2 D) c, SpecializesTo s w x := by
  rw [SaturatedFiltration.eval2, IsFiltration.toFiltration_step] at hx
  change x ∈ toSubmodule2 ((D.generatedFamily (D.stepIndex c)).eval2 (s, 1)) at hx
  rw [Data2.eval_generatedFamily_eq_diagonal _ _ (by simp : ((s, 1) : K × K) ≠ 0), mem_to_submodule_iff_const_mem, SubmoduleModel.Sub.mem_map2] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨copyIndex K (D.stepIndex c) y, ?_, ?_⟩
  · by_cases h : c + (D.stepIndex c : ℤ) ≤ D.degree2 + 1
    · exact polyTensor_mem_gen_of_saturated hg hy h
    · have h0 : D.stepIndex c = 0 := by simp only [Data2.stepIndex, Int.ceil_intCast] at h ⊢; omega
      rw [polyTensor_apply, Finset.sum_eq_zero  fun i _ => absurd i.isLt (by omega)]
      exact zero_mem _
  · simpa only [hxy] using specializesTo_polyTensor_evalRow s (D.stepIndex c) y

end AuxiliaryTheory.PrimeCoordinates.FiberBounds
