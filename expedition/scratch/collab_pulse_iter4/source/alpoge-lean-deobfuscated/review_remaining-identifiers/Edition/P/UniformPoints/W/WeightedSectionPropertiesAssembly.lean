/- Reading edition
Combines imported bound inputs to establish the weighted section properties.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.T.TranscendenceBasisFromSubspace
set_option autoImplicit false
namespace UniformPoints2.TranscendenceHeights.C
open Set UniformBounds2 UniformPoints2.C
open DerivationHeights.Frame2.J (map_log_jacobian_det)

theorem weighted_section_properties (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) (fin : UniformBounds2.TaggedSpanBound) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (rel : UniformBounds2.ComputableRelationDegreeForRatios) : UniformPoints2.C.WeightedSectionProperties := by
  intro k K _ _ _ _ hBase σ _ _ z D hDSpec
  classical
  have mem : ∀ μ m g, g ∈ weightedSections D μ m ↔ AdaptedHeightBound D μ m (fun _ => 1) g := fun μ m g => by
    obtain ⟨U, hU⟩ := (control_assignment_properties_proof k K hBase σ z D hDSpec μ m fun _ => 1).1
    exact ⟨fun h => (hU g).1 (Submodule.span_le.2 (fun a p => (hU a).2 p) h), fun h => Submodule.subset_span h⟩
  refine ⟨fun μ m => ⟨mem μ m, fun ⟨T, hT⟩ => ?_, fun p g h O o π u => ?_, fun p n a => ⟨p, embed2 hDSpec.tb n a⟩⟩, fun ι _ b w hwSpec => ⟨?_, fun h i => (mem _ _ _).2 fun O o => ?_⟩,
    fun F τ _ _ _ _ _ _ y D' f => ?_⟩
  · obtain ⟨δ, δ0, c, n, ν, h⟩ := fin k K hBase σ z D hDSpec _ fun i => (T.equivFin.symm i : K)
    refine fg_of_nonzero_mul_mem_fg (((Submodule.fg_span ((finite_range z).insert 1)).pow _).mul (Submodule.fg_span (finite_range ν))) (pow_ne_zero _ δ0) fun g p => h m m g fun O o => ?_
    exact (((control_assignment_properties_proof k K hBase σ z D hDSpec μ m fun _ => 1).2.2 g ((mem _ _ _).1 p)).2.2 _ (fun i => (T.equivFin.symm i : K))
      (fun O o q => hT O o fun t a => by simpa using q (T.equivFin ⟨t, a⟩)) O o).mono (one_mul _).le
  · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (ex m (p O))
    rw [e, pow_add, ← mul_assoc, mul_comm]
    exact ((mem _ _ _).1 h O o π u).smul (by rw [mul_one, map_pow]; exact pow_le_one' u.2.1.le d)
  · refine ⟨((finite_range z).union (finite_range b)).toFinset, fun O _ h => max_eq_left (Nat.sInf_le ⟨one_pos, fun i π _ => ⟨z, fun j => h _ (by simp), ?_⟩⟩)⟩
    rw [ceilDiv_one, Nat.sub_self, pow_zero, mul_one, map_log_jacobian_det, show (Matrix.of fun a c => D a (z c)) = 1 from Matrix.ext fun a c => (hDSpec.dual a c).trans Matrix.one_apply.symm,
      Matrix.det_one, map_one, one_pow, mul_one]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))
  · have q := Nat.sInf_mem (s := {r | 0 < r ∧ ∀ i, UniformPoints2.P.ConductorBoundAfterTwist D (fun _ => r) O w (b i) 1}) ⟨w, hwSpec, fun i => h i O o⟩
    rw [hMeasB, max_eq_right q.1]
    exact q.2 i
  · obtain ⟨z', e, tb, rfl, h⟩ := ext hDSpec.tb f.tb
    obtain ⟨⟨E, hESpec, -⟩, r⟩ := hDualDerivations k K hBase σ z' tb
    obtain ⟨hJacobianNe, hMulJ⟩ := r z D hDSpec
    exact ⟨(map_log_jacobian_det D z')⁻¹, inv_ne_zero hJacobianNe, fun O o m g γ => ((rel k F K σ τ z' E D' e hESpec f h).2 O o m _ γ).symm.trans
      (exists_congr fun u => and_congr_right fun _ => by rw [hMulJ E hESpec u]; exact scalar_substitution O hJacobianNe g _ γ m)⟩

end UniformPoints2.TranscendenceHeights.C
