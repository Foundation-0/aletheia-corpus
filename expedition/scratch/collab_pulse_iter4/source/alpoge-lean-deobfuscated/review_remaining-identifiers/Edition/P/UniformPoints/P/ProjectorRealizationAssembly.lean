/- Reading edition
Isolates an adapted valuation using a finite set containing the prescribed test elements. For a
nonzero element a, proves finiteness of the chart places where the valuation of a is less than one.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.AdditionalResults.V.ValuationAdaptedBasisProperties
import P.UniformPoints.P.PlacesAndDerivationClosure
set_option autoImplicit false

namespace UniformPoints2.PlaceDerivationClosure.C
open Set UniformBounds2 IntermediateField Classical
theorem isolation_and_finiteness_of_adapted_valuations (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hProps11 : UniformBounds2.LocalSeparationAndMonogenicity) (supportFromAdaptedValuations : UniformPoints2.W.SupportFromAdaptedValuations) (hValuationCancellation : UniformPoints2.W.ValuationCancellation) : UniformPoints2.C.ValuationIsolationAndFiniteness := by
  intro k K _ _ _ _ fg σ _ _
  refine ⟨fun O u i T d un hT => ?_, fun N x a a0 => ?_⟩
  · obtain ⟨⟨h, -, h1, h2⟩, hRest30⟩ := hProps11 k K fg σ O u i d
    obtain ⟨θ, χ, top, hRest30⟩ := hRest30 un
    obtain ⟨D, f, -⟩ := (hDualDerivations k K fg σ u d.1).1
    obtain ⟨⟨-, o⟩, uo, -⟩ := hAdaptedBasisProps k K fg σ O u i d
    obtain ⟨η, m, hEta⟩ := exists_generator_in_valuation_ring O top
    obtain ⟨A, s, hA⟩ := exists_derivation_closed_set d o f hRest30 top (insert η (insert h⁻¹ (T ∪ Finset.univ.image u))) (by
      simp only [Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]
      exact ⟨m, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), hT, fun j _ => uo j⟩)
    replace hEta : ∀ S : Set K, ↑A ⊆ S → adjoin k S = ⊤ := fun S l => hEta S (l (s (by simp))) fun j => l (s (by simp))
    refine ⟨A, fun t m => s (by simp [m]), d, un, ⟨fun j => s (by simp), D, f, fun j a m => supportFromAdaptedValuations k K fg σ u D f A
      ⟨fun y => isAlgebraic_algebraMap (⟨y, (hEta _ subset_rfl).ge trivial⟩ : adjoin k (A : Set K))⟩ _ fun U p => ?_⟩, fun a m => (hA a m).1, fun U l d' => (h2 U d').resolve_right fun v => ?_⟩
    · obtain ⟨l, w, e, q, -⟩ := id p
      have o' := (hAdaptedBasisProps k K fg σ U w e q).1.2
      exact (hValuationCancellation k K fg σ A U (D j) p).1 (Algebra.adjoin k (A : Set K)) (fun b y => Algebra.subset_adjoin y) (hEta _ Algebra.subset_adjoin)
        (fun b y => ⟨sub2 o' l b y, derivation_mem_of_mem_adjoin (D j) Algebra.subset_adjoin (fun c z => (hA c z).2 j) b y⟩) a trivial (m U o' l)
    · have := (U.valuation_le_one_iff _).2 (l h⁻¹ (s (by simp)))
      rw [map_inv₀, inv_le_one₀ (U.valuation.pos_iff.2 (O.valuation.ne_zero_iff.1 (h1.trans_ne one_ne_zero)))] at this
      exact v.not_ge this
  · refine (finite_iUnion fun z : Fin N × σ × (σ → Fin N) => finite_centered_places (u := Function.update (fun j => x (z.2.2 j) / x z.1) z.2.1 a) (i := z.2.1) fg fun O d =>
      (hProps11 k K fg σ O _ _ d).1.imp fun _ q => q.2).subset ?_
    rintro O ⟨v, c, -, -, u, i, d, q⟩
    have : Nonempty (Fin N) := ⟨c⟩
    choose! J hIndexJ using q
    refine mem_iUnion.2 ⟨(c, i, J), ?_⟩
    have := AdaptedBasisBounds.update_transcendence_coordinate d a0 v
    rwa [update_eq_of_eq_off (w := fun j => x (J j) / x c) hIndexJ] at this
end UniformPoints2.PlaceDerivationClosure.C
