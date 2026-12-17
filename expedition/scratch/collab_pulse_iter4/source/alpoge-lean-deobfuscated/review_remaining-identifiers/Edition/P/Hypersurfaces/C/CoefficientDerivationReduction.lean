/- Reading edition
Combines substitution identities with an auxiliary bound to reduce a statement about
polynomial derivations to derivatives of individual coefficients.
-/

import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements
import P.Hypersurfaces.G.GramDeterminantAndUniformLowerBound

open MvPolynomial Filter Topology

namespace SmoothHypersurfaces2

theorem derivation_bound_of_coefficients : SubstitutionLaws → GramDeterminantEstimates → EnergyConditionOfTransversality := by
  intro hBase gb n d r p c θ k A _ _ _ _ δ F m hF hStepInput ind
  have co : ∀ a α, (coeffDerivation2 (δ a) F).coeff α = δ a (F.coeff α) := fun a α => by
    classical
    rw [coeffDerivation2, coeff_sum, Finset.sum_eq_single α (fun β _ q => by rw [coeff_monomial, ite_eq_right q])
      (fun q => by rw [notMem_support_iff.1 q, map_zero, map_zero]; rfl), coeff_monomial, ite_eq_left rfl]
  have hd : ∀ a, (coeffDerivation2 (δ a) F).IsHomogeneous d := fun a α q => hF fun z => q ((co a α).trans ((congrArg (δ a) z).trans (map_zero _)))
  have s : ∀ φ : A →ₐ[k] ℂ, IsSmoothForm2 (map (φ : A →+* ℂ) F) := fun φ => ((hBase n A F).2.2.2.2.2.1 ℂ φ).2.2.2.2 hStepInput
  have lin : ∀ (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ), θ (map (φ : A →+* ℂ) F) (∑ a, v a • map (φ : A →+* ℂ) (coeffDerivation2 (δ a) F)) =
      ∑ a, v a • θ (map (φ : A →+* ℂ) F) (map (φ : A →+* ℂ) (coeffDerivation2 (δ a) F)) := fun φ v =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => map_smul _ _ _)
  have li : ∀ φ : A →ₐ[k] ℂ, LinearIndependent ℂ fun a => θ (map (φ : A →+* ℂ) F) (map (φ : A →+* ℂ) (coeffDerivation2 (δ a) F)) := fun φ =>
    Fintype.linearIndependent_iff.2 fun v z => congrFun (ind φ v ((m.ker _ _ ⟨hF.map _, s φ⟩
      ((homogeneousSubmodule (Fin n) ℂ d).sum_mem fun a _ => (homogeneousSubmodule (Fin n) ℂ d).smul_mem _ ((hd a).map _))).1 ((lin φ v).trans z)))
  refine ⟨fun φ => (gb _ _ _).2.1 (li φ), fun T l Φ φ h => ?_⟩
  have hHomogApprox : ∀ G : MvPolynomial (Fin n) A, G.IsHomogeneous d → FormTendsto d l (fun t => map (Φ t : A →+* ℂ) G) (map (φ : A →+* ℂ) G) := fun G q =>
    ⟨q.map _, .of_forall fun _ => q.map _, fun α => by
      simp only [coeff_map]
      exact h _⟩
  have hCont := fun a b => m.cont T l _ _ _ _ _ _ (s φ) (hHomogApprox F hF) (hHomogApprox _ (hd a)) (hHomogApprox _ (hd b))
  obtain ⟨e, e0, he⟩ := GramDeterminantLowerBound.low (y := fun t a => θ (map (Φ t : A →+* ℂ) F) (map (Φ t : A →+* ℂ) (coeffDerivation2 (δ a) F))) hCont (li φ)
  refine ⟨GramDeterminantLowerBound.tendsto_gram_det_re (y := fun t a => θ (map (Φ t : A →+* ℂ) F) (map (Φ t : A →+* ℂ) (coeffDerivation2 (δ a) F))) hCont, c * e, mul_pos m.pos e0,
    he.mono fun t q Θ v z u => ?_⟩
  have hHomogZero : ∀ G : MvPolynomial (Fin n) A, G.IsHomogeneous d → IsAnalyticGerm d (fun t => map (Θ t : A →+* ℂ) G) 0 := fun G q =>
    ⟨fun α => by
      simp only [coeff_map]
      exact (u _).1, .of_forall fun _ => q.map _⟩
  obtain ⟨g, C, g1, g2, hSupport⟩ := (m.support p (fun t => map (Θ t : A →+* ℂ) F) (fun a t => map (Θ t : A →+* ℂ) (coeffDerivation2 (δ a) F))
    (∑ a, v a • map (Θ 0 : A →+* ℂ) (coeffDerivation2 (δ a) F)) 0 (hHomogZero F hF) (s _) (fun a => hHomogZero _ (hd a)) (fun α => by
      simp only [coeff_sum, coeff_smul, coeff_map, co, smul_eq_mul]
      exact (u _).2) ((gb _ _ _).2.1 (li _))).2
    ((Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨v, (lin (Θ 0) v).symm⟩)
  have w : c * e * ‖v‖ ^ 2 ≤ c * ‖θ (map (Θ 0 : A →+* ℂ) F) (∑ a, v a • map (Θ 0 : A →+* ℂ) (coeffDerivation2 (δ a) F))‖ ^ 2 := by
    rw [lin, z, mul_assoc]
    exact mul_le_mul_of_nonneg_left (q v) m.pos.le
  exact ⟨g, C, g1, g2, hSupport.mono fun t o => (Real.exp_le_exp.2 (sub_le_sub_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right w (sq_nonneg _))) _)).trans o⟩

end SmoothHypersurfaces2
