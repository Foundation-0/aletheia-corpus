/- Reading edition
Expresses transformed chart codimensions through linear and quadratic moment deficits and
computes the difference between summed codimensions and the codimension of their
intersection.
-/

module
public import P.PrimeCoordinates.T.TernaryPolynomialJetMatrices

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ConePoints
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

abbrev transformedChartSubmodule (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (JetCoeffIndex q) :=
  blockOfSubmodules q (PolynomialAction.transformedFamily g fun j => z.step (R - j))

theorem codim_eq_sum_mass_sub {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : size2 A = ∑ j ∈ Finset.range e, a j) :
    codim2 A = ∑ j ∈ Finset.range e, (M.mass2 - a j) := by
  rw [codim2, h, dim_top, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem codim_transformed_chart_submodule {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) {q : ℕ}
    (hq : 2 * R ≤ q) : codim2 (transformedChartSubmodule g z R q) = q * linearMomentDeficit z R - quadraticMomentDeficit z R := by
  refine (jet_blocks_value_eq_sum _ _).trans ((Finset.sum_congr rfl fun d _ => codim_eq_sum_mass_sub ?_).trans (triangular_step_codim_sum_eq hz hq))
  rw [PolynomialAction.transformedFamily, Truncation.dim_map_of_comap_bot (Truncation.comap_bot_of_det_ne_zero (det_symPowMatrix_ne_zero hg _)), rank_sigmaTensor,
    Fin.sum_univ_eq_sum_range (fun j => size2 (z.step (R - j)))]

variable [Infinite K]

theorem chart_codim_defect_eq_fiber_difference {k : ℕ} (D : Data2 M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.degree2 ≤ q) :
    ∑ v, codim2 (transformedChartSubmodule (D.g v) (D.z v) (D.R v) q) - codim2 (⨅ v, transformedChartSubmodule (D.g v) (D.z v) (D.R v) q) =
      quadraticMomentDeficit (D.supportFiltration.eval2 s) D.degree2 - ∑ v, quadraticMomentDeficit (D.z v) (D.R v) := by
  have hR v : 2 * D.R v ≤ q :=
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (by simp) (Finset.mem_univ v))).trans hq
  rw [Finset.sum_congr rfl fun v _ => codim_transformed_chart_submodule (D.det v) (D.int v) (hR v), iInf_jet_blocks, jet_blocks_value_eq_sum]
  simp only [show ∀ e, (⨅ v, PolynomialAction.transformedFamily (D.g v) (fun j => (D.z v).step (D.R v - j)) e) = D.sectionSubmodule e from fun _ => rfl]
  rw [Finset.sum_congr rfl fun d _ => codim_eq_sum_mass_sub (D.dim_product_eq_sum_steps hs (d + 1)), triangular_step_codim_sum_eq (D.supportFiltration_eval_boundedBy hs) hq]
  rw [show linearMomentDeficit (D.supportFiltration.eval2 s) D.degree2 = ∑ v, linearMomentDeficit (D.z v) (D.R v) by simp only [linearMomentDeficit, D.supportFiltration_degree_eq_sum hs, Data2.degree2,
    Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_mul], Finset.sum_sub_distrib, Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem card_one_point_zmod : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem prime_field_chart_codim_defect {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStep (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, codim2 (transformedChartSubmodule (chartMatrix (embed2 p t)) (y t) R q) - codim2 (⨅ t, transformedChartSubmodule (chartMatrix (embed2 p t)) (y t) R q) =
      quadraticMomentDeficit (truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, quadraticMomentDeficit (y t) R := by
  classical
  let σ : OnePoint (ZMod p) ≃ ↥(primeFieldProjectivePoints p K) := Equiv.ofBijective
    (fun t => ⟨embed2 p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩)
    ⟨fun t t' h => (embed2 p).injective (congrArg Subtype.val h), fun w => by
      obtain ⟨t, -, ht⟩ := Finset.mem_map.1 w.2
      exact ⟨t, Subtype.ext ht⟩⟩
  let e : Fin (primeFieldProjectivePoints p K).card ≃ OnePoint (ZMod p) := (primeFieldProjectivePoints p K).equivFin.symm.trans σ.symm
  have he v : ((primeFieldProjectivePoints p K).equivFin.symm v).1 = embed2 p (e v) := (congrArg Subtype.val (σ.apply_symm_apply _)).symm
  set D := chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R with hD
  have hg v : D.g v = chartMatrix (embed2 p (e v)) := by simp only [D, chartSupportData, he]
  have hz v : D.z v = y (e v) := by
    simp only [D, chartSupportData, he, extendProjectiveFamily, Function.leftInverse_invFun (embed2 p).injective (e v), (hy (e v)).normalizeTrunc]
  have hR v : D.R v = R := rfl
  have hRSum : D.degree2 = (p + 1) * R := by
    change ∑ _ : Fin (primeFieldProjectivePoints p K).card, R = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, primeFieldProjectivePoints, Finset.card_map, Finset.card_univ,
      card_one_point_zmod]
  have key := chart_codim_defect_eq_fiber_difference D (pointToModel_ne_zero (OnePoint.infty : OnePoint K)) (q := q) (by rw [hRSum]; exact hq)
  simp only [hg, hz, hR, hRSum] at key
  rw [truncatedSupportFiber, ← hD]
  convert key using 2 <;> try exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · exact congrArg codim2 (e.iInf_comp (g := fun t => transformedChartSubmodule (chartMatrix (embed2 p t)) (y t) R q)).symm
  · push_cast; ring

end ConePoints
end AuxiliaryTheory.PrimeCoordinates
