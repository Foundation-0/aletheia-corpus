import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.MembershipStatement
import AbcConjecture.NumberFields.Effective.Homogenization.RelationHomogeneity

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog.NatWeight

namespace RelHomogW

theorem map_C_natWeight_zero {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (JetTheory.Kb p)) :
    WittJetsTheory.ComponentsInFiltration (grading (ι := ι) (φ := Unit) (s := s) p (JetTheory.Kb p) n k τ) 0 m
      (WittVector.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (fun _ : AbcNumberFields.E.Homog.Tw' ι Unit s => n)) c) := by
  have hk : ∀ x : JetTheory.Kb p, algebraMap (JetTheory.Kb p) (O (JetTheory.Kb p)
      (fun _ : AbcNumberFields.E.Homog.Tw' ι Unit s => n)) x ∈
      (grading (ι := ι) (φ := Unit) (s := s) p (JetTheory.Kb p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact WittJetsTheory.ComponentsInFiltration.cst hk c

end RelHomogW

open RelHomogW in
theorem relHomogW : RelHomogW := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply mem_wEq_of_mem_grading
  have key : WittJetsTheory.ComponentsInFiltration (grading (ι := ι) (φ := Unit) (s := s) p (JetTheory.Kb p) n k τ) (E i : ℤ) j
      (relVec p n (relH (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [relVec, relH, homR]
    rw [← coe_eval₂Hom, map_sum]
    refine WittJetsTheory.ComponentsInFiltration.sum fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((map_C_natWeight_zero p n k τ j _).mul (prod_pow_components_weight_sum _ _ _ (fun v => (AbcNumberFields.E.Homog.omN n k τ v : ℤ))
      fun v _ => universal_components_natWeight p _ n k τ v j)).of_eq ?_
    rw [zero_add, sum_support_mul_eq_weight, weight_hom_exponent (φ := Unit) (s := s) n k τ _ a (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end AbcNumberFields.DegreeFree.Homog
