/- Reading edition
Proves properties of saturated families generated from data, including nonvanishing first
rows, linear power products, membership of product elements and dimension bounds
controlling the support filtration.
-/

module
public import P.Auxiliary.S.SectionFiltrationFromData
import P.Auxiliary.D.DimensionBoundsViaLinearProducts
public import P.Auxiliary.P.PolynomialCoefficientMatrixFamilies
import P.Auxiliary.D.DimensionUnderSelectionComap

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace DataLemmas
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : Data2 M k)

theorem stepIndex_totalRadius_sub (j : ℕ) : D.stepIndex (D.degree2 - j) = j + 1 := by
  simp [Data2.stepIndex]

theorem support_bounds_of_signed_profile_ne_zero (v : Fin k) : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h =>
  D.det v (by simp_all [Prod.ext_iff, Matrix.det_fin_two])

private theorem isLinearProduct_linear_pow {α β : K} (h : (α, β) ≠ 0) (n : ℕ) :
    LinearProducts.IsLinearProduct ((C α * X + C β) ^ n) n := by
  induction n with
  | zero => exact LinearProducts.IsLinearProduct.one
  | succ n ih => exact pow_succ' (C α * X + C β) n ▸ LinearProducts.IsLinearProduct.cons h ih

private theorem comap_linearProduct_eq_of_saturated {a : StructuralData M} (ha : a.IsSaturated2) {q : K[X]} {m : ℕ} (hq : LinearProducts.IsLinearProduct q m)
    (n : ℕ) : (a (n + m)).comap2 (multMatrix q n (n + m)) = a n := by
  induction hq with
  | one =>
    show (a n).comap2 (multMatrix 1 n n) = a n
    rw [PolynomialAction.mul_matrix_eq_coeff_matrix, LinearMap.mulLeft_one, PolynomialAction.coeff_matrix_id, SubmoduleModel.Sub.comap_one]
  | @cons α β h q m hq ih =>
    have hmul : multMatrix ((C α * X + C β) * q) n (n + m + 1) = shiftMatrix α β (n + m) * multMatrix q n (n + m) := by
      rw [shiftMatrix_eq_multMatrix, PolynomialAction.mul_matrix_eq_coeff_matrix, PolynomialAction.mul_matrix_eq_coeff_matrix, PolynomialAction.mul_matrix_eq_coeff_matrix,
        PolynomialAction.coeff_matrix_mul_eq_comp _ _ _ fun i hi => PolynomialAction.degree_mul_lt_of_natDegree_le hq.natDegree_le2 (PolynomialAction.degree_X_pow_lt hi) le_rfl, LinearMap.mulLeft_mul]
    show (a (n + m + 1)).comap2 (multMatrix ((C α * X + C β) * q) n (n + m + 1)) = a n
    rw [hmul, ← SubmoduleModel.Sub.comap_comap2, ha _ _ _ h, ih]

theorem polynomialAction_mem_product (j : Fin k → ℕ) {w : M.W} (hw : ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v - j v)).1) :
    PolynomialAction.coeffSmulVector (1 + ∑ v, j v) (∏ v, linearForm (D.g v) 0 ^ j v) w ∈ (D.sectionSubmodule (1 + ∑ v, j v)).1 := by
  unfold Data2.sectionSubmodule
  refine FiniteRankModel.mem_iInf_of_finite.2 fun v => ?_
  have hS := Finset.add_sum_erase Finset.univ j (Finset.mem_univ v)
  rw [← Finset.mul_prod_erase Finset.univ (fun u => linearForm (D.g u) 0 ^ j u) (Finset.mem_univ v)]
  refine PolynomialAction.linear_form_pow_mul_mem (D.det v) (fun i : ℕ => (D.z v).step (D.R v - i)) (fun r hr => ?_) (PolynomialAction.degree_lt_of_natDegree_lt ?_)
  · exact SubmoduleModel.Sub.le_iff_pointwise.1 ((D.z v).anti (by gcongr)) (hw v)
  · calc _ ≤ ∑ u ∈ Finset.univ.erase v, j u :=
          (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun u _ => PolynomialAction.natDegree_linear_form_pow_le _ _ _)
      _ < _ := by omega

variable [Infinite K]

theorem exists_eval_ne_zero : ∃ p, D.IsAdapted p := by
  classical
  have hEvalZeroNeZero : ∀ v, linearForm (D.g v) 0 ≠ 0 := fun v h => support_bounds_of_signed_profile_ne_zero D v <| by
    simpa [linearForm, Prod.ext_iff] using And.intro (congrArg (coeff · 1) h) (congrArg (coeff · 0) h)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (∏ v, linearForm (D.g v) 0).roots.toFinset
  simp [linearForm, eval_prod, Finset.prod_eq_zero_iff] at hs hEvalZeroNeZero
  exact ⟨(s, 1), by simp, fun v => by simpa [Data2.ratio_scalar_descends] using hs hEvalZeroNeZero v⟩

theorem generatedFamily_zero : D.generatedFamily 0 = SaturatedFamily.const ⊥ :=
  SaturatedFamily.ext <| funext fun e => (D.saturatedFamily_zero_eq_bot e).trans (SaturatedFamily.const_bot_apply e).symm

theorem generatedFamily_eq_top_of_large {e : ℕ} (he : 2 * D.degree2 < e) : D.generatedFamily e = SaturatedFamily.const ⊤ :=
  SaturatedFamily.ext <| funext fun e' => (D.saturatedFamily_eq_top_of_large he e').trans (SaturatedFamily.const_top_apply e').symm

theorem generatedFamily_mono {e e' : ℕ} (h : e ≤ e') : D.generatedFamily e ≤ D.generatedFamily e' :=
  SaturatedFamily.le_iff_pointwise.2 fun n => D.saturatedFamily_monotone h n

theorem dim_inf_succ_le (𝔟 : SaturatedFamily M) (e : ℕ) : FiniteRankModel.size2 (M := M) (𝔟.b (e + 1) ⊓ D.sectionSubmodule (e + 1)) ≤
    FiniteRankModel.size2 (M := M) (𝔟.b e ⊓ D.sectionSubmodule e) + (𝔟.inf2 (D.generatedFamily (e + 1))).growthRate := by
  obtain ⟨p, hp⟩ := exists_eval_ne_zero D
  have hq : ((-p.1, -p.2) : K × K) ≠ 0 := neg_ne_zero.2 hp.1
  have hoff : D.IsAdapted (-((-p.1, -p.2) : K × K).1, -((-p.1, -p.2) : K × K).2) := by simpa using hp
  have key := LinearProducts.dim_eq_eval_add_comap_shift (M := M) hq (𝔟.b (e + 1) ⊓ D.sectionSubmodule (e + 1))
  rw [SubmoduleModel.Sub.comap_inf2, 𝔟.sat _ _ _ (LinearProducts.perp_pair_ne_zero hq), D.sections_comap_linear hoff] at key
  have hNegPairLowerBound : _ ≤ (𝔟.inf2 (D.generatedFamily (e + 1))).eval2 (-p.1, -p.2) :=
    (SubmoduleModel.Sub.map_mono2 _ (inf_le_inf_left _ (D.sections_le_saturatedFamily le_rfl))).trans (le_iSup_of_le (e + 1) le_rfl)
  linarith [(FiniteRankModel.dim_mono hNegPairLowerBound).trans_eq (SaturatedFamily.dim_eval_eq_growthRate _ hq)]

theorem dim_inf_le_sum_genericFiber (𝔟 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) : FiniteRankModel.size2 (M := M) (𝔟.b e ⊓ D.sectionSubmodule e) ≤
    ∑ j ∈ Finset.range e, FiniteRankModel.size2 (M := M) (𝔟.eval2 p ⊓ (D.generatedFamily (j + 1)).eval2 p) := by
  induction e with
  | zero => exact (LinearProducts.dim_fin_zero _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [dim_inf_succ_le D 𝔟 n, SaturatedFamily.scaled_inter_rank_le_val_inf 𝔟 (D.generatedFamily (n + 1)) hp]

theorem iInf_step_le_genericFiber (j : Fin k → ℕ) (p : K × K) :
    ⨅ v, (D.z v).step (D.R v - j v) ≤ (D.generatedFamily (1 + ∑ v, j v)).eval2 p := by
  have hF (s : Finset (Fin k)) :
      LinearProducts.IsLinearProduct (∏ v ∈ s, linearForm (D.g v) 0 ^ j v) (∑ v ∈ s, j v) := by
    induction s using Finset.induction_on with
    | empty => simpa using LinearProducts.IsLinearProduct.one
    | insert v s hWitness ih =>
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness, add_comm]
      exact (isLinearProduct_linear_pow (support_bounds_of_signed_profile_ne_zero D v) (j v)).mul ih
  intro x hx
  have h1 : (fun _ : Fin 1 => x ()) ∈ ((D.generatedFamily (1 + ∑ v, j v)).b 1).1 := by
    rw [← comap_linearProduct_eq_of_saturated (D.generatedFamily _).sat (hF Finset.univ) 1, SubmoduleModel.Sub.mem_comap2]
    convert SubmoduleModel.Sub.le_iff_pointwise.1 (D.sections_le_saturatedFamily le_rfl)
      (polynomialAction_mem_product D j (w := x ()) fun v => FiniteRankModel.mem_iInf_of_finite.1 hx v) using 1
    · rfl
    funext r
    simp [arithmeticAction_apply, multMatrix, PolynomialAction.coeffSmulVector]
  refine SubmoduleModel.Sub.le_iff_pointwise.1 (le_iSup (fun n => ((D.generatedFamily (1 + ∑ v, j v)).b n).map (evalRow p n)) 1) ⟨_, h1, ?_⟩
  funext u
  simp [arithmeticAction_apply, evalRow]

theorem iInf_step_le_supportFiltration (a : Fin k → ℝ) (p : K × K) : ⨅ v, (D.z v).step (a v) ≤ (D.supportFiltration.eval2 p).step (∑ v, a v) := by
  by_cases hEventually17 : ∃ v, (D.R v : ℤ) < ⌈a v⌉
  · obtain ⟨v, hWitness⟩ := hEventually17
    refine (iInf_le _ v).trans ((le_of_le_of_eq ?_ (D.int v).2.2).trans bot_le)
    rw [(D.int v).1]
    exact (D.z v).anti (by exact_mod_cast hWitness)
  push Not at hEventually17
  set j : Fin k → ℕ := fun v => ((D.R v : ℤ) - ⌈a v⌉).toNat
  have hJCastEq : ∀ v, ((j v : ℕ) : ℤ) = (D.R v : ℤ) - ⌈a v⌉ := fun v => Int.toNat_of_nonneg (sub_nonneg.2 (hEventually17 v))
  have hStepEq : ∀ v, (D.z v).step (a v) = (D.z v).step (D.R v - j v) := fun v => by
    rw [(D.int v).1, show ⌈a v⌉ = (D.R v : ℤ) - j v by have := hJCastEq v; omega]
    norm_cast
  have hceil : ⌈∑ v, a v⌉ ≤ ∑ v, ⌈a v⌉ := Int.ceil_le.2 (by push_cast; gcongr; apply Int.le_ceil)
  have hsum : ((∑ v, j v : ℕ) : ℤ) = D.degree2 - ∑ v, ⌈a v⌉ := by simp [Data2.degree2, hJCastEq, Finset.sum_sub_distrib]
  have hidx : 1 + ∑ v, j v ≤ D.stepIndex (∑ v, a v) := by rw [Data2.stepIndex]; omega
  rw [iInf_congr hStepEq, SaturatedFiltration.eval2, IsFiltration.toFiltration_step]
  exact (iInf_step_le_genericFiber D j p).trans (SaturatedFamily.eval_mono (generatedFamily_mono D hidx) p)

end DataLemmas
end LocalModels
end AuxiliaryTheory
