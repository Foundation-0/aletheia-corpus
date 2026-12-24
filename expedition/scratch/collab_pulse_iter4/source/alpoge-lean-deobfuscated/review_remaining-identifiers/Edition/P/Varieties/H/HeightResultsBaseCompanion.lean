/- Reading edition
Upgrades the base companion statement to its height-results version, using the core
package, an algebraic closure centralizer argument and admissible inverse vectors for
uniformizer-type data.
-/

import P.Varieties.P.PlainAndBaseReductions
import P.AdditionalResults.J.JacobianHeightValuationBounds

set_option autoImplicit false
open IntermediateField Set UniformBounds2 UniformBounds2.JacobianHeightBounds DerivationHeights.Frame2.J

namespace ProjectiveVarieties2.K

theorem DualBasisData.iff {k K : Type} [Field k] [Field K] [Algebra k K] (fg : FinitelyGeneratedExtension k K) {n : ℕ} {O : ValuationSubring K} {u : Fin n → K}
    {i : Fin n} {D : Fin n → Derivation k K K} : HeightResults.IsAdaptedFrame O u i D ↔ IsValuationAdaptedBasis k O u i ∧ IsValuationUniformizer O (u i) ∧ TranscendenceBasisWithDualDerivations u D := by
  refine ⟨fun ⟨tb, du, un, hDual⟩ => ?_, fun ⟨hTransBasis10, un, hDual12⟩ => ⟨hTransBasis10.1, Matrix.ext fun a b => (hDual12.dual a b).trans Matrix.one_apply.symm,
    fun a => Iff.trans ⟨un.2.2 a, fun h => h.trans_lt un.2.1⟩ (div_mem_iff_valuation_le4 O un.1).symm, hTransBasis10.2.2⟩⟩
  have n0 := tb.1.ne_zero i
  have l : O.valuation (u i) < 1 := (un _).2 (by rw [div_self n0]; exact O.one_mem)
  exact ⟨⟨tb, l, hDual⟩, ⟨n0, l, fun a h => (div_mem_iff_valuation_le4 O n0).1 ((un a).1 h)⟩, fg, tb,
    fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

theorem height_base_companion_of_core : ImportedAssumptions → ControlFromVanishingBounds → HeightResults.ControlFromVanishingBounds := by
  intro o tb k K _ _ _ _ n m q z y μ π hReduced top hAdmZero m1 fin hPiNe t0 t1
  have := charZero_of_algebra (AlgebraicClosure ℚ) k
  have fg : FinitelyGeneratedExtension k K := fg_def.2 ⟨_, finite_range y, top⟩
  obtain ⟨D, hDual12⟩ := exists_homogeneousCoefficients o.left_supplement_of_base fg hAdmZero
  obtain ⟨M, M0, g, hGProp, hg⟩ := tb k K n q z D y μ hDual12 ⟨top, m1, fin⟩ n m z π hReduced hAdmZero.isAlgebraic_field hPiNe
    fun O u i D' hTransBasis10 un hDual11 I => by
      obtain ⟨β, hβ, hBetaProp, e⟩ := exists_mem_valuation_eq_height z O
      have d := (DualBasisData.iff fg).2 ⟨hTransBasis10, un, hDual11⟩
      beta_reduce
      rw [← e, ← map_inv₀, ← div_mem_iff_valuation_le4 O (inv_ne_zero hBetaProp), div_inv_eq_mul]
      rcases hβ with rfl | ⟨a, rfl⟩
      · rw [mul_one]
        exact t0 O u i D' d I _ rfl
      · convert t1 a O u i D' d I (wt I i) rfl using 1
        simp only [multilinearContract, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring
  have key : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → HeightResults.IsForm2 k μ z M (g * a) := by
    intro a ha O u i D' d
    obtain ⟨hTransBasis10, un, hDual11⟩ := (DualBasisData.iff fg).1 d
    have hSpec := (o.dvr_of_transcendence_center k K fg _ O u i hTransBasis10).1
    have h := ((o.hOrderBound9 k K fg _ z D hDual12 O hSpec).2.1 u i M _ _ hTransBasis10 un).1
      ((hg O hSpec _ un).smul (mul_inv_le_one_of_le₀ (ha O) zero_le))
    obtain ⟨hLeft, hRight⟩ := logJacobian_eq_mul o.left_supplement_of_base hDual12 hDual11
    have hDetOne : map_log_jacobian_det D z = 1 := by
      rw [map_log_jacobian_det, ← Matrix.det_one (n := Fin n)]
      exact congrArg _ (Matrix.ext fun a b => (hDual12.dual a b).trans Matrix.one_apply.symm)
    rw [one_mul, ← map_pow, ← div_mem_iff_valuation_le4 O (pow_ne_zero _ hLeft)] at h
    convert h using 1
    rw [show (Matrix.of fun a b => D' a (z b)).det = (map_log_jacobian_det D u)⁻¹ from eq_inv_of_mul_eq_one_right ((hRight z).symm.trans hDetOne)]
    ring
  exact ⟨M, M0, g, hGProp, by simpa using key 1 fun O => (map_one _).trans_le (one_le_height7 _ _), fun a => key _ fun O => valuation_le_inv_height z O a⟩

end ProjectiveVarieties2.K
