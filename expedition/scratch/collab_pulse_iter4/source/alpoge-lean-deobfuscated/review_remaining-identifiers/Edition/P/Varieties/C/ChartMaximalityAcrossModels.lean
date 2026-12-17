/- Reading edition
Shows the local ring of a nonzero coordinate tuple lies in its valuation ring, and
combines local ring and chart existence to prove a maximal chart dominates Jacobians from
any other generating model.
-/

import P.Varieties.H.HeightIngredientInterfaces
import P.Varieties.H.HomogeneousFractionsLocalRing

noncomputable section

open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.GeneralTypeCase2 DerivationHeights.Frame2.J

namespace ProjectiveVarieties2.G

namespace ChartMaximality

variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R} {O : ValuationSubring R} {a : R}

theorem ne_zero_of_transcendental3 (h : a ∈ Local2 K x O) : x ≠ 0 := by
  obtain ⟨-, -, -, l, -, -, n, -⟩ := h
  exact Function.ne_iff.2 ⟨l, n⟩

theorem mem_of_mem_local (hRepr9 : LocalRingExists) (o : Over K O) (h : a ∈ Local2 K x O) : a ∈ O := by
  obtain ⟨B, e, d, -⟩ := hRepr9 N K R x O (ne_zero_of_transcendental3 h) o
  rw [← e] at h
  exact (d a h).1

theorem transcendenceBasisWithDualDerivations_of_basis {z : Fin n → R} {D : Fin n → Derivation K R R} (fg : (⊤ : IntermediateField K R).FG)
    (tb : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) : UniformBounds2.TranscendenceBasisWithDualDerivations z D :=
  ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

end ChartMaximality

open halfSupportIntegral ChartMaximality in
theorem chart_maximal_of_chart_exists : GeometricInputs → LocalRingExists → ChartExists → ChartMaximal := by
  intro o hRepr9 hChartExists N n K R _ _ _ _ x z D O v f hStepAux N' r x' ψ u u' ⟨z', D', m, tb, du, m0, hDivMem, ge⟩ ch hu
  have f' := transcendenceBasisWithDualDerivations_of_basis f.fg tb du
  have e := ((o.left_supplement_of_base K R f.fg (Fin n) z' tb).2 z D f).2 D' f'
  obtain ⟨⟨u₀, c₀, h₀⟩, -⟩ := hChartExists N n K R x z' D' O v f' hStepAux
  obtain ⟨i, hi⟩ := ge O hStepAux
  have k : O.valuation (map_log_jacobian_det D' u') ^ m ≤ O.valuation (map_log_jacobian_det D' u₀) ^ m := (hi u' hu).trans
    (((div_mem_iff_valuation_le3 (pow_ne_zero m c₀.2.1)).1 (mem_of_mem_local hRepr9 hStepAux (h₀ m _ (hDivMem i)))).trans_eq (map_pow _ _ _))
  refine le_trans ?_ (ch.2.2 u₀ c₀.1)
  rw [e u', e u₀, map_mul, map_mul]
  exact mul_le_mul' le_rfl (le_of_pow_le_pow2 m0 k)

end ProjectiveVarieties2.G
