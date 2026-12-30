import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.NullSpaceStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

theorem nullMapOfCofactor : NullMapOfCofactor := by
  intro p _ K _ ν ν' κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup, Submodule.sup_mul, Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply]
        have hA := hU j hjs f
        have hS : Submodule.span K {U' j f} ⊔ null₀ p K n k' r' ≤
            Submodule.span K {U' j f} ⊔ null₀ p K n k' r' ⊔ null p K n k' r' τ' γ' U' j := le_sup_left
        exact hA.trans (mul_le_mul' hS le_rfl)
      · exact (mul_le_mul' h0 hD).trans (mul_le_mul' (le_sup_right.trans le_sup_left) le_rfl)
      · exact (mul_le_mul' ih' hD).trans (mul_le_mul' le_sup_right le_rfl)
  exact key s le_rfl

end AbcNumberFields.DegreeFree.Homog.Balance
