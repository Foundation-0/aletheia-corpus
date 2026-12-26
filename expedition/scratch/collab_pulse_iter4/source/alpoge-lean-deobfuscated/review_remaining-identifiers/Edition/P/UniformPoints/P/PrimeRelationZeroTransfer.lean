/- Reading edition
Shows that when a prime polynomial generates all relations of a generic point, any zero
with independent coordinates has the same vanishing ideal, and assembles a related
top-level statement.
-/

import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.AdditionalResults.U.UltraproductTranscendenceTransfer
import P.UniformPoints.V.ValuationLiftOfIndependence
import P.UniformPoints.G.GenericLinearFormSpecialization
set_option autoImplicit false
namespace UniformPoints2.ValuationBoundAssembly.S
open MvPolynomial Set
theorem aeval_eq_zero_iff_of_prime_relation {k L W σ : Type} [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {w : Option σ → W} {r : Option σ → L} {R : MvPolynomial (Option σ) k}
    (h : ∀ P, aeval w P = 0 ↔ R ∣ P) (p : Prime R) (i : AlgebraicIndependent k fun s => r (some s)) (y : aeval r R = 0) (P : MvPolynomial (Option σ) k) : aeval r P = 0 ↔ aeval w P = 0 := by
  obtain ⟨Q, -, -, hQRel, hQDvd⟩ := UniformBounds2.CommonExtensionBounds.exists_uniformizer3 r i R p.ne_zero y
  refine ⟨fun u => (h P).2 (((p.irreducible.dvd_iff.1 (hQDvd R y)).resolve_left fun v => (v.map (aeval r)).ne_zero hQRel).dvd.trans (hQDvd P u)), fun u => ?_⟩
  obtain ⟨S, rfl⟩ := (h P).1 u
  rw [map_mul, y, zero_mul]
theorem teichScale (component_count_of_linear_descent : UniformPoints2.S.componentCountBound) (degree_bound_of_iso_input : UniformPoints2.S.minimalRelationDegreeBound) (box_section_comparison_of_inputs : UniformPoints2.S.boundedRationalTranscendenceBasis) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.S.TM := by
  intro va mp hParamBounded k L _ _ _ _ _ N δ X ξ hAddLawComp id top
  refine ⟨hParamBounded va k L N δ X ξ hAddLawComp id top, fun W _ _ gt => ?_⟩
  classical
  obtain e | ⟨⟨j₀⟩⟩ := isEmpty_or_nonempty (W →ₐ[k] L)
  · exact ((ENat.card_eq_zero_iff_empty _).2 e).trans_le zero_le
  have fg := UniformBounds2.ValuationSpecialization.fg_of_adjoin_finite_eq_top top
  have := mp k L W fg gt
  obtain ⟨d, hdBound, w, tb, hSlotDegree, h⟩ := box_section_comparison_of_inputs va k L N δ X ξ hAddLawComp id top W gt ⟨j₀⟩
  obtain ⟨c, hcDef⟩ : ∃ c, (δ + 2) ^ 2 ^ (N + 16) = c := ⟨_, rfl⟩
  obtain ⟨n1, hn1Le⟩ := numeral hdBound hcDef
  refine le_trans ?_ (Nat.cast_le.2 hn1Le)
  rw [hcDef] at h
  clear hn1Le hcDef
  choose a b a1 hIndep90 prodB e using h
  have hAevalMapIff : ∀ (j : W →ₐ[k] L) (P : MvPolynomial (Option (Fin d)) k), aeval (fun o => j (w o)) P = 0 ↔ aeval w P = 0 := fun j P => by rw [← comp_aeval_apply, map_eq_zero]
  have hNotIndep : ¬ AlgebraicIndependent k w := fun q => (AlgebraicIndependent.option_iff.1
    ((_root_.funext fun o => by cases o <;> rfl : w = fun o : Option (Fin d) => o.elim (w none) (w ∘ some)) ▸ q :)).2 (tb.isAlgebraic.1 _)
  have hIndepSome : ∀ j : W →ₐ[k] L, AlgebraicIndependent k fun s => j (w (some s)) := fun j => tb.1.map' j.injective
  have r := degree_bound_of_iso_input k L N δ X ξ hAddLawComp id top c n1 (Fin d) (a j₀) (b j₀) (a1 j₀) (hIndep90 j₀)
  rw [← (_root_.funext (e j₀) : (fun o => j₀ (w o)) = _)] at r
  obtain ⟨R, r1, -, r2⟩ := r (hIndepSome j₀) fun q => hNotIndep (.of_comp j₀ q)
  have hKerDvd : ∀ P, aeval w P = 0 ↔ R ∣ P := fun P => (hAevalMapIff j₀ P).symm.trans ((SetLike.ext_iff.1 r1 P).trans Ideal.mem_span_singleton)
  have hRNeZero : R ≠ 0 := fun q => hNotIndep (algebraicIndependent_iff.2 fun P z => zero_dvd_iff.1 (q ▸ (hKerDvd P).1 z))
  have hRPrime : Prime R := (Ideal.span_singleton_prime hRNeZero).1 (r1 ▸ (RingHom.ker_isPrime _ : (BoundContext.defectIdeal k fun o => j₀ (w o)).IsPrime))
  obtain ⟨β, hβ⟩ : ∃ β : (Fin N → Fin (c + 1)) → L, ∀ a : MvPolynomial (Fin N) k, a.totalDegree ≤ c → ∃ t : _ → k, ∑ l, t l • β l = aeval ξ a := ⟨_, exists_bounded_monomial_expansion2 ξ⟩
  have : ∀ j : W →ₐ[k] L, ∃ p : Option (Option (Fin d)) × (Fin N → Fin (c + 1)) → k, ev p (blockLinearForm β none) ≠ 0 ∧ ∀ o, ev p (blockLinearForm β (some o)) / ev p (blockLinearForm β none) = j (w o) := fun j => by
    choose t ht using fun o => hβ _ (a1 j o)
    obtain ⟨u, hu⟩ := hβ _ (hIndep90 j)
    refine ⟨fun q => q.1.elim u t q.2, ?_, fun o => ?_⟩
    · rw [ev_ignoreExtra]
      exact hu.trans_ne (prodB j)
    · rw [ev_ignoreExtra, ev_ignoreExtra, e, ← ht, ← hu]
      rfl
  choose p p0 hp using this
  obtain ⟨H, h1, h2⟩ := hom R r2 (blockLinearForm β) (ignoreExtra_totalDegree_le β)
  obtain ⟨T, t1, t2⟩ := exists_base_field_equations_of_vanishing k fun _ : Unit => H
  obtain ⟨𝒵, hZSpec, hZBound, hThreeTermRatio⟩ := component_count_of_linear_descent k _ _ T fun A m => (t1 A m).elim fun _ l => l.trans h1
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at hZSpec
  choose Z m1 hMem212 using fun j => mem_sUnion.1 (hZBound.ge ((t2 (p j)).1 fun _ => (h2 _ (p0 j)).2 (by
    rw [_root_.funext (hp j)]
    exact (hAevalMapIff j R).2 ((hKerDvd R).2 dvd_rfl))))
  refine (ENat.card_le_card_of_injective (f := fun j => (⟨Z j, m1 j⟩ : 𝒵)) fun j j' q => ?_).trans hZSpec
  obtain ⟨κ, _, z, hzSpec⟩ := exists_transcendence_basis_extension2 fg (hIndepSome j)
  obtain ⟨D, coordForm, -⟩ := (hDualDerivations k L fg _ _ hzSpec).1
  obtain ⟨g, hg⟩ := one2 β (w := w) (hThreeTermRatio _ (m1 j)) (fun x m n i => exists_algHom_of_same_polynomial_relations w hSlotDegree _
    (aeval_eq_zero_iff_of_prime_relation (r := fun o => ev x (blockLinearForm β (some o)) / ev x (blockLinearForm β none)) hKerDvd hRPrime i ((h2 _ n).1 ((t2 x).2 (hZBound.le (mem_sUnion.2 ⟨_, m1 j, m⟩)) ())))) (hMem212 j) (p0 j) (fun s => D (.inl s)) fun s t => by
      rw [hp]
      exact (coordForm.dual (.inl s) (.inl t)).trans (if_congr Sum.inl_injective.eq_iff rfl rfl)
  have u : ∀ i : W →ₐ[k] L, p i ∈ Z j → ∀ o, i (w o) = g (w o) := fun i m o => by rw [← hp, hg _ m, mul_div_cancel_right₀ _ (p0 i)]
  refine AlgHom.ext fun x => ?_
  obtain ⟨s, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k w x).1 (hSlotDegree.ge trivial)
  rw [map_div₀, map_div₀, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, _root_.funext (u j (hMem212 j)),
    _root_.funext (u j' ((congrArg Subtype.val q : Z j = Z j').ge (hMem212 j')))]
end UniformPoints2.ValuationBoundAssembly.S
