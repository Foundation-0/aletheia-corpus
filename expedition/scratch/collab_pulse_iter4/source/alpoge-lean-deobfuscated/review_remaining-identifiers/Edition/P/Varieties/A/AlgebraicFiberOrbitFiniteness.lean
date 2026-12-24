/- Reading edition
Derives, from the main package of hypotheses, a finiteness statement for forms over a
parameter fiber, choosing for each algebraic element a polynomial whose leading
coefficient stays nonzero under specialization.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.S.SpecializationOfTransformedForms
import P.Hypersurfaces.F.FiniteSpecializationsOfFormOrbits
set_option autoImplicit false

namespace ProjectiveVarieties2.D
open MvPolynomial SmoothHypersurfaces2
theorem AlgebraicStages.low {p : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] (j : K →+* L) (τ : Fin p → K) {z : L} (h : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (j ∘ τ))) z) :
    ∃ Q : Polynomial (MvPolynomial (Fin p) ℚ), aeval τ Q.leadingCoeff ≠ 0 ∧ Q.eval₂ (j.comp (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom) z = 0 := by
  obtain ⟨q, q0, hq⟩ := IntermediateField.isAlgebraic_adjoin_iff.1 h
  have e := Algebra.adjoin_range_eq_range_aeval ℚ (j ∘ τ)
  have c : ∀ P : MvPolynomial (Fin p) ℚ, j (aeval τ P) = aeval (j ∘ τ) P := fun P => comp_aeval_apply τ j.toRatAlgHom P
  let π : MvPolynomial (Fin p) ℚ →+* Algebra.adjoin ℚ (Set.range (j ∘ τ)) := (j.comp (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom).codRestrict _ fun P => e.ge ⟨P, (c P).symm⟩
  obtain ⟨Q, rfl, d⟩ := Polynomial.exists_degree_eq_of_mem_lifts ((Polynomial.mem_lifts q).2 (Polynomial.map_surjective π (fun a => (e.le a.2).imp fun P r => Subtype.ext ((c P).trans r)) q))
  refine ⟨Q, fun n => Polynomial.leadingCoeff_ne_zero.2 q0 ?_, (Polynomial.eval₂_map π (algebraMap _ L) z).symm.trans hq⟩
  rw [Polynomial.leadingCoeff, ← Polynomial.natDegree_eq_of_degree_eq d, Polynomial.coeff_map]
  exact Subtype.ext ((congrArg j n).trans (map_zero j))
attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2 in
theorem fiber_orbit_finite_of_inputs : CoreHypotheses → finiteOrbitSpecialization := by
  intro o s n d p K _ _ x τ g u₀ w gen hw lo
  choose Q hQ using fun α => AlgebraicStages.low _ τ (lo α)
  clear lo
  obtain ⟨u, u0, h⟩ := SpecializationFiniteness.exists_specialization_of_adjoin_eq_top K (AlgebraicClosure K) (multiDegreeSupport s n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ multiDegreeSupport s n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun Ω _ _ _ v => ⟨(SpecializationFiniteness.fin (multiDegreeSupport s n d) fun α => ((Q α.1).map (aeval v : MvPolynomial (Fin p) ℚ →ₐ[ℚ] Ω).toRingHom).roots).toFinset, fun y hy n0 hYAvoid => ?_⟩⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, hPsiSpec, hP⟩ := h Ω y hy (left_ne_zero_of_mul n0)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at hPsiSpec
  obtain ⟨G, z, hz⟩ := CoeffPolynomial.transformed_coeffs_specialize o.linearSubst4 j (RingHom.id Ω) x y g A ψ hPsiSpec.2.1 hPsiSpec.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  rw [MvPolynomial.map_id] at hz
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨fun α => ?_, fun α a => by rw [(hz α).2.1, (hz α).2.2 a, map_zero]⟩⟩
  have k := SpecializationAndDescent.exists_specialized_polynomial_relation j (RingHom.id Ω) ψ hw (right_ne_zero_of_mul n0) hPsiSpec.1 hP (z α.1) (hQ α.1).1 (hPsiSpec.2.2.2 α.1 α.2) (by
    rw [(hz α.1).1]
    exact (hQ α.1).2)
  obtain rfl : v = fun a => RingHom.id Ω (aeval y (w a) / aeval y u₀) := funext hYAvoid
  rw [(hz α.1).2.1]
  exact SpecializationFiniteness.mem_roots_map_of_eval_eq_zero k.1 k.2
end ProjectiveVarieties2.D
