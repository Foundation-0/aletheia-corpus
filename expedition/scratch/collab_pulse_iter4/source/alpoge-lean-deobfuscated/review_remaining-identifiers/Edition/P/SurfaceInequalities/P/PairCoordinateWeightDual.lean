/- Reading edition
Computes the coordinate weight of a pair {1,u} at a place as the maximum of zero and minus
the order of u, and derives the coordinate dual statement.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem IntersectionPairingAxioms.coordWeight_pair (hC : FunctionFieldInputs) (hL : CurveDivisorFacts) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] {u : F}
    (hu : u ≠ 0) (P : Place5 Ω F) : divisorOfFinset Ω {1, u} P = max 0 (-P.order3 u) := by
  obtain ⟨h1, -, h2⟩ := (hL Ω F).1 {1, u} (hasNonzero_pair_one u)
  have a1 := (P.upperTail_iff_of_ne_zero one_ne_zero).1 ((hC.spaceMono Ω F _ _).1 (h1 1 (by simp)) P)
  have a2 := (P.upperTail_iff_of_ne_zero hu).1 ((hC.spaceMono Ω F _ _).1 (h1 u (by simp)) P)
  have a3 := P.order_one13 hC.existence3
  obtain ⟨-, s, hs, -, e⟩ := h2 P
  rcases Finset.mem_insert.1 hs with rfl | hs
  · omega
  · rw [Finset.mem_singleton.1 hs] at e
    omega

theorem intersection_pairing_properties : IntersectionPairingReduction := by
  intro ⟨hC, _⟩ hV hL L Ω K _ _ _ _ _ t x ht hx B hB
  have := hx.closed
  have hSubfieldExists : ∀ S : Finset K, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
      (_ : IsCurveFunctionField Ω F) (y : F), algebraMap F K y = x ∧ ∀ s : S, ∃ a, algebraMap F K a = s := fun S =>
    let ⟨F, hF, h, hS⟩ := hV L Ω K t x ht hx S
    ⟨F, _, _, _, inferInstance, hF, ⟨x, h⟩, rfl, fun s => ⟨⟨s, hS s s.2⟩, rfl⟩⟩
  obtain ⟨F, _, _, _, _, _, y, h, -⟩ := hSubfieldExists ∅
  have key : ∀ S : Finset F, HasNonzero2 S → finrank Ω⟮y⟯ F * B (eval2 K t) (finsetDivisor K S) = (divisorOfFinset Ω S).indexWeight := fun S hS =>
    (hB.saturated_of_lift_base F y h S _ hS.coe_ne_zero2).fibre
  have d0 := (zero_lt_one.trans_le (one_le_finrank_adjoin hC hx h)).ne'
  have s1 : MutuallyComparable L Ω (eval2 K t) (finsetDivisor K ({1, algebraMap Ω F t} : Finset F)) := fun V _ => by
    rw [divisorValue_genericFiber_eq_max, budget_pair_eq_max, ← IsScalarTower.algebraMap_apply]
  have t0 : t ≠ 0 := fun e => ht.trans (e ▸ isAlgebraic_zero)
  refine ⟨mul_left_cancel₀ d0 ?_, fun D => ?_, mul_left_cancel₀ d0 ?_, s1.toMvPolynomial3.of_equivalent (effective_valClosure (hasNonzero_pair_one _)), fun D hD => ?_⟩
  · have : divisorOfFinset Ω ({1, algebraMap Ω F t} : Finset F) = 0 := Finsupp.ext fun P => by
      rw [IntersectionPairingAxioms.coordWeight_pair hC hL (by simpa using t0), hC.valZero Ω F P t t0]
      simp
    rw [s1.toMvPolynomial3.right hB, key _ (hasNonzero_pair_one _), this]
    simp [Divisor2.indexWeight]
  · induction D using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add D D' h h' =>
      obtain ⟨q, h⟩ := h
      obtain ⟨q', h'⟩ := h'
      exact ⟨q + q', by simp [h, h']⟩
    | single S q =>
      obtain ⟨F, _, _, _, _, _, y, h, hS⟩ := hSubfieldExists S.1
      choose a ha using hS
      have d0 := (zero_lt_one.trans_le (one_le_finrank_adjoin hC hx h)).ne'
      obtain ⟨s, hs, s0⟩ := S.2
      have a0 : algebraMap F K ∘ a ≠ 0 := Function.ne_iff.2 ⟨⟨s, hs⟩, by simpa [ha] using s0⟩
      have s2 : MutuallyComparable L Ω (Finsupp.single S 1) (localSelection (algebraMap F K ∘ a)) := fun V _ => by
        simp only [budget_single, budget_closure_eq_sup a0, Function.comp, ha]
        exact (Finset.sup_attach _ _).symm
      refine ⟨q * ((poleDivisor Ω a).indexWeight / finrank Ω⟮y⟯ F), ?_⟩
      rw [← Finsupp.smul_single_one, map_smul, s2.toMvPolynomial3.right hB, Rat.smul_def]
      push_cast
      rw [← (hB.saturated_of_lift_base F y h _ a fun e => a0 (by simp [e])).fibre, mul_div_cancel_left₀ _ d0]
  · have s2 : MutuallyComparable L Ω (finsetDivisor K ({1, x} : Finset K)) (finsetDivisor K ({1, y} : Finset F)) := fun V _ => by
      rw [budget_pair_eq_max, budget_pair_eq_max, h]
      rfl
    have mv := nonconstant_singleton_of_map_eq hx h _ (List.mem_singleton_self _)
    have hyNeZero : y ≠ 0 := by simpa only [map_zero] using mv 0
    have : divisorOfFinset Ω ({1, y} : Finset F) = (principalDivisor Ω y).mapRange (fun n => max 0 (-n)) (by simp) :=
      Finsupp.ext fun P => by rw [IntersectionPairingAxioms.coordWeight_pair hC hL hyNeZero, Finsupp.mapRange_apply, principal_divisor_apply2 hC.finiteSupport2 hyNeZero]
    rw [s2.toMvPolynomial3.right hB, key _ (hasNonzero_pair_one _), this, Divisor2.indexWeight, Finsupp.sum_mapRange_index fun _ => rfl, mul_one]
    exact_mod_cast (hC.poleDegree Ω F _ mv).2
  · rw [s1.toMvPolynomial3.both hB LinearlyEquivalent.rfl]
    exact pairing_closure_effective_nonneg hB (hasNonzero_pair_one _) hD

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
