/- Reading edition
Combines frame coordinates, coordinate weights, a valuation dichotomy and a weight zero
quotient hypothesis to obtain an abstract comparison property for submodules over prime
ideals of polynomial rings.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.D.DerivationExtensionAndDeterminants

set_option autoImplicit false
namespace UniformBounds2.TowerTransitivityReduction
open IntermediateField DerivationHeights.Frame2.J

theorem rightEmbeddedSubgroup (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) : UniformBounds2.jacobianBoundUnderEmbedding := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ τ _ _ _ _ z D y D' hz hy halg
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := hz.tb.isAlgebraic_field
  have li : LinearIndependent L fun a i => D' a (j (z i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have ev : ∀ x, (∑ a, c a • D' a) x = ∑ a, c a * D' a x := fun x => by
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      rfl
    have h0 := derivation_eq_zero_of_separable2 (∑ a, c a • D' a) (Set.range j) (by
      rintro _ ⟨h, rfl⟩
      refine (chain_of_normal (du := hz.dual) (j := j) ((∑ a, c a • D' a).restrictScalars k) h).trans
        (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ((ev _).trans ?_) _)
      have h1 := congrFun hc i
      rw [Finset.sum_apply] at h1
      exact h1) (y b)
    rw [ev] at h0
    simpa [hy.dual] using h0
  obtain ⟨ρ, _, c, e, hd⟩ := exists_complement_rows_det_ne_zero _ _ li (span_derivation_values_eq_top2 F (hz.tb.1.map' j.injective))
  let θ : σ → Derivation k L L := fun a => Sum.elim (fun a => (D' a).restrictScalars k) (fun b => (c b).1) (e a)
  have hDetEq : ∀ x : σ → L, map_log_jacobian_det θ x =
      (Matrix.of fun a => Sum.elim (fun a i => D' a (x i)) (fun b i => (c b).1 (x i)) (e a)).det := by
    intro x
    unfold map_log_jacobian_det
    congr 1
    ext a i
    simp only [Matrix.of_apply, θ]
    rcases e a with p | p <;> rfl
  refine ⟨map_log_jacobian_det θ (j ∘ z), by rw [hDetEq]; exact hd, fun O hO u hu => ?_⟩
  rcases hJacobianOrBasis F L hy.fg τ y D' hy O hO with h | ⟨v, i, hWitness, hπ⟩
  · exact h _
  obtain ⟨E, hE, -⟩ := (hDualDerivations F L hy.fg τ v hWitness.1).1
  have := hE.tb.isAlgebraic_field
  have keep : ∀ δ : Derivation k L L, (∀ f, δ (algebraMap F L f) ∈ O) → (∀ a, δ (v a) ∈ O) → ∀ x ∈ O, δ x ∈ O := by
    intro δ h1 h2 x hx
    refine shiftDerivation F L hy.fg τ O v i (δ.restrictScalars ℤ) hWitness hπ ?_ x trivial hx
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩) _
    · exact h1 f
    · exact h2 a
  obtain ⟨t, ht, hDetSpec⟩ := block_det_eq_det_mul_integral e (fun a i => D' a (j (u i))) (fun a i => E a (j (u i))) (fun b i => (c b).1 (j (u i)))
    (Matrix.of fun a a' => D' a (v a')) (fun b a => (c b).1 (v a)) O
    (fun a i => chain_of_normal (du := hE.dual) (j := AlgHom.id F L) (D' a) (j (u i)))
    (fun a i => keep ((E a).restrictScalars k) (fun f => by
      show E a (algebraMap F L f) ∈ O
      rw [Derivation.map_algebraMap]
      exact zero_mem O) (fun a' => by
      show E a (v a') ∈ O
      rw [hE.dual]
      split_ifs
      · exact one_mem O
      · exact zero_mem O) _ (hu i))
    (fun b i => by
      have ev : ∀ x, ((c b).1 - ∑ a, (c b).1 (v a) • (E a).restrictScalars k) x =
          (c b).1 x - ∑ a, (c b).1 (v a) * E a x := fun x => by
        rw [← Derivation.coeFnAddMonoidHom_apply, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
        rfl
      rw [← ev]
      refine keep _ (fun f => ?_) (fun a => ?_) _ (hu i)
      · obtain ⟨f', hf⟩ := (c b).2 f
        rw [ev, ← hf]
        simpa using hO.2 f'
      · rw [ev]
        simp [hE.dual])
  refine ⟨v, (hAdaptedBasisProps F L hy.fg τ O v i hWitness).2.1, ?_⟩
  rw [← jacobian_comp_eq_mul (du := hz.dual) (j := j) θ u, hDetEq, one_mul, pow_one]
  refine (congrArg O.valuation hDetSpec).trans_le ?_
  rw [map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff t).2 ht)

end UniformBounds2.TowerTransitivityReduction
