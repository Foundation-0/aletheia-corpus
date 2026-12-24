/- Reading edition
For compatible data whose step subobjects are generated, shows that total radii add and
product polynomials multiply, and that section, shift-span, saturated and generic-fiber
families satisfy convolution product inequalities.
-/

module
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.T.TensorDimensionAndMatrixCompatibility
public import P.Auxiliary.C.ConvolutionMatrixPolynomialProducts
import P.Auxiliary.P.PolynomialCoefficientMatrices
import P.Auxiliary.D.DimensionUnderSelectionComap
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace FiltrationTheory2
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} {𝒰 𝒰' : Set (M.Sub Unit)}

theorem map_product_le_of_inf_le {U U' targetSteps : ℕ → M.Sub Unit} (hU : ∀ i j, U i ⊓ U' j ≤ targetSteps (i + j)) (e e' n : ℕ) :
    ((productSub fun i : Fin e => U i).vectorTimesRow (productSub fun j : Fin e' => U' j)).map (convolveMatrix K e e' n) ≤
      productSub fun r : Fin n => targetSteps r := by
  refine SubmoduleModel.Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  have key : ∀ q : Fin e × Fin e', (fun _ : Unit => x q) ∈ (targetSteps (q.1 + q.2)).1 := fun q =>
    SubmoduleModel.Sub.le_iff_pointwise.1 (hU _ _) (Submodule.mem_inf.2
      ⟨(mem_sigmaTensor_iff _ _).1 ((mem_vectorTimesRow_iff.1 hx).1 q.2) q.1, (mem_sigmaTensor_iff _ _).1 ((mem_vectorTimesRow_iff.1 hx).2 q.1) q.2⟩)
  refine (mem_sigmaTensor_iff _ _).2 fun r => ?_
  rw [show (fun _ : Unit => act2 M.W (convolveMatrix K e e' n) x r) =
      ∑ q, (if (r : ℕ) = q.1 + q.2 then (1 : K) else 0) • fun _ : Unit => x q from
    funext fun u => by simp only [arithmeticAction_apply, convolveMatrix, Finset.sum_apply, Pi.smul_apply]]
  exact Submodule.sum_mem _ fun q _ => by split_ifs with hq <;> simp [hq, key q]

theorem generated_sigma_tensor2 {J : Type} [Fintype J] {A : J → M.Sub Unit} (hA : ∀ j, SubmoduleModel.Generated 𝒰 Unit (A j)) :
    SubmoduleModel.Generated 𝒰 J (productSub A) := by
  rw [productSub, ← Finset.inf_univ_eq_iInf]
  exact SubmoduleModel.Generated.finset_inf _ fun j _ => SubmoduleModel.Generated.comap _ (hA j)

theorem productPolynomial_degree_add_lt (D : Data2 M k) (n : ℕ) : D.productPolynomial_mul.natDegree + n < n + 2 * D.degree2 + 1 := by
  have : D.productPolynomial_mul.natDegree ≤ 2 * D.degree2 := by
    rw [Data2.productPolynomial_mul, Data2.degree2, Finset.mul_sum]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => PolynomialAction2.natDegree_linear_form_pow_le _ _ _)
  omega

theorem saturatedFamily_eq_comap_mul (D : Data2 M k) {d n m N : ℕ} (hm : m = min d (2 * D.degree2)) (hN : N = n + 2 * D.degree2) :
    D.shiftPreimageFamily (d + 1) (n + 1) = (D.shiftSpan (m + 1) (N + 1)).comap2 (multMatrix D.productPolynomial_mul (n + 1) (N + 1)) := by
  subst hm hN
  simp only [Data2.shiftPreimageFamily]
  rw [show min (d + 1) (2 * D.degree2 + 1) = min d (2 * D.degree2) + 1 by omega,
    show n + 1 + 2 * D.degree2 = n + 2 * D.degree2 + 1 by omega]

private theorem product_le_map_sym_pow_matrix (D : Data2 M k) (v : Fin k) (e : ℕ) :
    D.sectionSubmodule e ≤ (productSub fun j : Fin e => (D.z v).step (D.R v - j)).map (symPowMatrix (D.g v) e) :=
  iInf_le (fun w => (productSub fun j : Fin e => (D.z w).step (D.R w - j)).map (symPowMatrix (D.g w) e)) v

private theorem le_totalRadius_sub_of_stepIndex_succ (D : Data2 M k) {a : ℝ} {d : ℕ} (h : D.stepIndex a = d + 1) : a ≤ D.degree2 - d := by
  have : ⌈a⌉ ≤ (D.degree2 : ℤ) - d := by simp only [Data2.stepIndex] at h; omega
  exact (Int.le_ceil a).trans (by exact_mod_cast this)

private theorem inf_le_map_diag_vectorTimesRow (S T : M.Sub Unit) : S ⊓ T ≤ (S.vectorTimesRow T).map (selectionMatrix K fun _ : Unit => ((), ())) :=
  SubmoduleModel.Sub.le_iff_pointwise.2 fun u hu => SubmoduleModel.Sub.mem_map_reindex.2
    ⟨fun _ => u (), mem_vectorTimesRow_iff.2 ⟨fun _ => (Submodule.mem_inf.1 hu).1, fun _ => (Submodule.mem_inf.1 hu).2⟩, rfl⟩

structure ProductCompatibility (𝒰 𝒰' : Set (M.Sub Unit)) (D D' D'' : Data2 M k) : Prop where
  prod : TensorDimMultiplicative2 𝒰 𝒰'
  word : ∀ v a, SubmoduleModel.Generated 𝒰 Unit ((D.z v).step a)
  stepGenerated : ∀ v a, SubmoduleModel.Generated 𝒰' Unit ((D'.z v).step a)
  g' : D'.g = D.g
  g'' : D''.g = D.g
  z : ∀ v, D''.z v = D.z v ⊞₂ D'.z v
  R : ∀ v, D''.R v = D.R v + D'.R v

namespace ProductCompatibility
variable {D D' D'' : Data2 M k} (h : ProductCompatibility 𝒰 𝒰' D D' D'')
include h

theorem degree2 : D''.degree2 = D.degree2 + D'.degree2 := by simp only [Data2.degree2, h.R, Finset.sum_add_distrib]

theorem productPolynomial_mul : D''.productPolynomial_mul = D.productPolynomial_mul * D'.productPolynomial_mul := by
  simp only [Data2.productPolynomial_mul, h.g', h.g'', h.R, mul_add, pow_add, Finset.prod_mul_distrib]

theorem product_le_sections (d d' : ℕ) : ((D.sectionSubmodule (d + 1)).vectorTimesRow (D'.sectionSubmodule (d' + 1))).map (convolveMatrix K (d + 1) (d' + 1) (d + d' + 1)) ≤
    D''.sectionSubmodule (d + d' + 1) := by
  refine le_iInf fun v => ?_
  have hU : ∀ i j : ℕ, (D.z v).step ((D.R v : ℝ) - i) ⊓ (D'.z v).step ((D'.R v : ℝ) - j) ≤
      (D''.z v).step ((D''.R v : ℝ) - ((i + j : ℕ) : ℝ)) := fun i j => by
    rw [h.z, h.R]
    exact (Filtration2.inf_step_le_box_step_add _ _ _ _).trans_eq (by congr 1; push_cast; ring)
  refine (map_mono2 _ (tensor_mono (product_le_map_sym_pow_matrix D v _) (h.g' ▸ product_le_map_sym_pow_matrix D' v _))).trans ?_
  rw [← h.prod.map_kronecker (generated_sigma_tensor2 fun j => h.word v _) (generated_sigma_tensor2 fun j => h.stepGenerated v _), map_map2,
    convolveMatrix_symPow_intertwine, ← map_map2, h.g'']
  exact map_mono2 _ (map_product_le_of_inf_le (U := fun i => (D.z v).step ((D.R v : ℝ) - i))
    (U' := fun j => (D'.z v).step ((D'.R v : ℝ) - j)) (targetSteps := fun r => (D''.z v).step ((D''.R v : ℝ) - r)) hU _ _ _)

variable [Infinite K]

theorem product_le_shiftSpan {d d' n n' : ℕ} (hn : d ≤ n) (hn' : d' ≤ n') :
    ((D.shiftSpan (d + 1) (n + 1)).vectorTimesRow (D'.shiftSpan (d' + 1) (n' + 1))).map (convolveMatrix K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.shiftSpan (d + d' + 1) (n + n' + 1) := by
  have hW := (D.word_saturatedFamily_and_sections h.word 0 (d + 1)).2
  have hW' := (D'.word_saturatedFamily_and_sections h.stepGenerated 0 (d' + 1)).2
  simp only [Data2.shiftSpan]
  rw [map_le_iff_le_comap2]
  refine h.prod.iSup_tensor_iSup_le (fun i => SubmoduleModel.Generated.map _ hW) (fun i => SubmoduleModel.Generated.map _ hW') fun i i' => ?_
  rw [← map_le_iff_le_comap2, ← h.prod.map_kronecker hW hW', map_map2,
    convolveMatrix_mul_multMatrix_kronecker (by simp; omega) (by simp; omega), ← map_map2, ← pow_add]
  exact (map_mono2 _ (h.product_le_sections d d')).trans (le_iSup_of_le (⟨i + i', by omega⟩ : Fin _) le_rfl)

theorem product_le_saturatedFamily (d d' n n' : ℕ) :
    ((D.shiftPreimageFamily (d + 1) (n + 1)).vectorTimesRow (D'.shiftPreimageFamily (d' + 1) (n' + 1))).map (convolveMatrix K (n + 1) (n' + 1) (n + n' + 1)) ≤
      D''.shiftPreimageFamily (d + d' + 1) (n + n' + 1) := by
  have hR := h.degree2
  refine le_trans ?_ (D''.saturatedFamily_monotone
    (show min d (2 * D.degree2) + min d' (2 * D'.degree2) + 1 ≤ d + d' + 1 by omega) (n + n' + 1))
  rw [saturatedFamily_eq_comap_mul D rfl rfl, saturatedFamily_eq_comap_mul D' rfl rfl, saturatedFamily_eq_comap_mul D'' (d := min d (2 * D.degree2) + min d' (2 * D'.degree2))
    (n := n + n') (m := min d (2 * D.degree2) + min d' (2 * D'.degree2)) (N := n + 2 * D.degree2 + (n' + 2 * D'.degree2))
    (by omega) (by omega)]
  rw [← map_le_iff_le_comap2, map_map2, h.productPolynomial_mul, ← convolveMatrix_mul_multMatrix_kronecker (productPolynomial_degree_add_lt D n) (productPolynomial_degree_add_lt D' n'), ← map_map2]
  exact (map_mono2 _ ((map_kronecker_le_tensor _ _ _ _).trans (tensor_mono (map_le_iff_le_comap2.2 le_rfl) (map_le_iff_le_comap2.2 le_rfl)))).trans
    (h.product_le_shiftSpan (by omega) (by omega))

theorem eval2 {p : K × K} (hp : p ≠ 0) (d d' : ℕ) :
    (D.generatedFamily (d + 1)).eval2 p ⊓ (D'.generatedFamily (d' + 1)).eval2 p ≤ (D''.generatedFamily (d + d' + 1)).eval2 p := by
  rw [D.eval_generatedFamily_eq_diagonal _ hp, D'.eval_generatedFamily_eq_diagonal _ hp, D''.eval_generatedFamily_eq_diagonal _ hp]
  refine (inf_le_map_diag_vectorTimesRow _ _).trans ?_
  rw [← h.prod.map_kronecker (D.word_saturatedFamily_and_sections h.word _ _).1 (D'.word_saturatedFamily_and_sections h.stepGenerated _ _).1, map_map2, ← evalRow_mul_convolveMatrix,
    ← map_map2]
  exact map_mono2 _ (h.product_le_saturatedFamily d d' d d')

theorem eval_step_inf_le_step_add {p : K × K} (hp : p ≠ 0) (a b : ℝ) :
    (D.supportFiltration.eval2 p).step a ⊓ (D'.supportFiltration.eval2 p).step b ≤ (D''.supportFiltration.eval2 p).step (a + b) := by
  rw [D.supportFiltration_eval_step, D'.supportFiltration_eval_step]
  rcases h1 : D.stepIndex a with _ | d
  · simp [D.eval_generatedFamily_eq_diagonal 0 hp, D.saturatedFamily_zero_eq_bot]
  rcases h2 : D'.stepIndex b with _ | d'
  · simp [D'.eval_generatedFamily_eq_diagonal 0 hp, D'.saturatedFamily_zero_eq_bot]
  have hc : D''.stepIndex ((D''.degree2 : ℝ) - d - d') = d + d' + 1 := by
    rw [Data2.stepIndex, show ((D''.degree2 : ℝ) - d - d') = (((D''.degree2 : ℤ) - d - d' : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine (h.eval2 hp d d').trans ?_
  rw [← hc, ← D''.supportFiltration_eval_step]
  exact (D''.supportFiltration.eval2 p).anti (by rw [h.degree2]; push_cast; linarith [le_totalRadius_sub_of_stepIndex_succ D h1, le_totalRadius_sub_of_stepIndex_succ D' h2])

theorem add {p : K × K} (hp : p ≠ 0) : D''.supportFiltration.eval2 p = D.supportFiltration.eval2 p ⊞₂ D'.supportFiltration.eval2 p := by
  refine (Filtration2.box_eq_of_step_and_firstMoment_le (h.eval_step_inf_le_step_add hp) (le_of_eq ?_)).symm
  rw [D''.supportFiltration_degree_eq_sum hp, D.supportFiltration_degree_eq_sum hp, D'.supportFiltration_degree_eq_sum hp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [h.z, Filtration2.degree_box]
end ProductCompatibility

end FiltrationTheory2
end LocalModels
end AuxiliaryTheory
