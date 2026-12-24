/- Reading edition
Combines a uniform bound input and an admissible path pair to prove that ratios of regular
sections of sufficiently large weight generate the function field of a general type
extension.
-/

import P.UniformPoints.D.DeterminantControlledRatioFields
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules

set_option autoImplicit false
namespace UniformPoints2.BigradedPowerBounds.C
open IntermediateField UniformBounds2 UniformPoints2.CertificateWiring Set

theorem general_type_ratios_generate (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) (h : ControlledRatioFieldGeneration) : generalTypeRatiosGenerate := by
  intro n k K _ _ _ _ z D fg hGen tb du gt m hm
  have e : ∀ m g, isDetControlled D (fun _ => 1) m g ↔ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
      ∃ u : Fin n → O, O.valuation g ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m := fun m g => forall₃_congr fun O _ _ => by
    simp only [ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
    exact ⟨fun p => (IsDiscreteValuationRing.exists_irreducible O).elim p, fun p _ _ => p⟩
  have e' : ∀ g, GT.Regular2 D m g ↔ isDetControlled D (fun _ => 1) m g := fun g => Iff.trans (forall₃_congr fun O _ _ => exists_comm.trans (exists_congr fun u => by
    rw [← map_pow, O.valuation_le_iff]
    exact exists_congr fun _ => eq_comm)) (e m g).symm
  simp only [e']
  obtain ⟨l, -, g, hgSpec, q⟩ := (hundred_le_lam k K fg (Fin n) z D ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ _ z).1 gt
  have s : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → isDetControlled D (fun _ => 1) l (a * g) := fun a p => (e l _).2 fun O d c => by
    obtain ⟨u, u1, huBound⟩ := (q O ⟨d, c⟩).smul (γ' := 1) (mul_inv_le_one_of_le₀ (p O) zero_le)
    exact ⟨fun i => ⟨u i, u1 i⟩, huBound.trans_eq (one_mul _)⟩
  refine h n k K z D fg hGen tb du (fun _ => 1) ∅ (fun _ _ => rfl) ⟨l, ⟨fun a => (tb.isAlgebraic.1 a).tower_top_of_subalgebra_le (B := (controlledRatioField D (fun _ => 1) l).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin _ _ ⟨_, _, s _ (valuation_le_inv_height z · i), s 1 fun O => (map_one _).trans_le (one_le_height7 z O), ?_⟩))⟩⟩ m hm
  rw [one_mul, mul_div_cancel_right₀ _ hgSpec]

end UniformPoints2.BigradedPowerBounds.C
