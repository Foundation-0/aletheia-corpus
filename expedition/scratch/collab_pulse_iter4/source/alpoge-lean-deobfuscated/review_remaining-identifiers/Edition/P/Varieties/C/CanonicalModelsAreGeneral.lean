/- Reading edition
Uses existence of local rings and generating charts to prove that canonically polarised
smooth models defined by degree d equations satisfy the general type condition.
-/

import P.Varieties.L.LocalRingInclusionFromCharts
import P.Varieties.T.TrivialValuationCase

noncomputable section

open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.BirationalCase2 ProjectiveVarieties2.FieldCase2 ProjectiveVarieties2.GeneralTypeCase2 DerivationHeights.Frame2.J

namespace ProjectiveVarieties2.G

theorem canonical_implies_general : GeometricInputs → LocalRingExists → CanonicalImpliesGeneral := by
  intro o hO N n d K _ _ I h
  refine ⟨h.1, h.2.1, fun R _ _ x hGenPt => ?_⟩
  obtain ⟨r, ψ, ⟨z, D, m, tb, du, m0, hDivisor, ge⟩, hLocalRingEq⟩ := h.2.2 R x hGenPt
  have fg := FieldGen.intermediateField_fg_of_adjoin_ratios hGenPt.2
  have f := ChartMaximality.transcendenceBasisWithDualDerivations_of_basis fg tb du
  have hOverTop : Over K (⊤ : ValuationSubring R) := fun _ => trivial
  have al : x ≠ 0 → ∀ a, a ∈ Local2 K x ⊤ := fun x0 a => by
    obtain ⟨B, e, hEPos, -, k⟩ := hO N K R x ⊤ x0 hOverTop
    rw [← e]
    exact TrivialValuationCase.all hGenPt.2 B (fun a m => (hEPos a m).2) (fun l hL => (k l hL).1 fun _ => trivial) a
  obtain ⟨i, hi⟩ := ge ⊤ hOverTop
  have i0 : ψ i ≠ 0 := by
    have := hi z fun j => al (TrivialValuationCase.ne_zero_of_transcendental3 hGenPt.2 (tb.1.transcendental j)) _
    rw [du, Matrix.det_one, map_one, one_pow] at this
    exact (Valuation.pos_iff _).1 (zero_lt_one.trans_le this)
  obtain ⟨B, e, -, -, k⟩ := hO r K R ψ ⊤ (Function.ne_iff.2 ⟨i, i0⟩) hOverTop
  have x0 : x ≠ 0 := ChartMaximality.ne_zero_of_transcendental3 (K := K) (O := ⊤) (a := 1) (by rw [hLocalRingEq ⊤ hOverTop, ← e]; exact B.one_mem)
  obtain ⟨z', hZMem, hz⟩ := TrivialValuationCase.exists_transcendenceBasis_in_generators tb (s := Set.range fun j => ψ j / ψ i) fun a => by
    have m := al x0 a
    rw [hLocalRingEq ⊤ hOverTop, ← e] at m
    exact (k i i0).2 (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).toSubalgebra
      (fun a m => ⟨trivial, fun _ => (IntermediateField.adjoin K (Set.range fun j => ψ j / ψ i)).inv_mem m⟩)
      (fun j => IntermediateField.subset_adjoin K _ ⟨j, rfl⟩) m
  obtain ⟨⟨D', f', -⟩, q⟩ := o.left_supplement_of_base K R fg (Fin n) z' hZMem
  obtain ⟨denomD, e'⟩ := q z D f
  have hGtQuot : ∀ j, GT.Regular2 D' m (ψ j / map_log_jacobian_det D z' ^ m) := fun j O a b => by
    obtain ⟨c, u, s⟩ := hDivisor j O a b
    exact ⟨c, u, TrivialValuationCase.div_pow_eq_mul_pow denomD (s.trans (congrArg (fun t => (c : R) * t ^ m) (e' D' f' fun j => u j)))⟩
  refine ⟨fg, n, z', D', m, ψ i / map_log_jacobian_det D z' ^ m, hZMem, Matrix.ext fun a b => (f'.dual a b).trans Matrix.one_apply.symm, m0,
    div_ne_zero i0 (pow_ne_zero _ denomD), hGtQuot i, fun a => ?_⟩
  obtain ⟨j, s⟩ := hz a
  have s' : ψ i / map_log_jacobian_det D z' ^ m * z' a = ψ j / map_log_jacobian_det D z' ^ m := by
    rw [← show ψ j / ψ i = z' a from s, div_mul_eq_mul_div, mul_div_cancel₀ _ i0]
  rw [s']
  exact hGtQuot j

end ProjectiveVarieties2.G
