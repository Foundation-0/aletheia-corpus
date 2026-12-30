import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import ZilberPink.ModularCurves.JInvariant.Lemmas
import ZilberPink.ModularCurves.JInvariant.LatticeJInvariant
import ZilberPink.ModularCurves.GeneralField.EmbeddingExtension

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.LegendreParameterAndFactorials

noncomputable section

theorem legendre_c4_discriminant (l : ℂ) :
    (IsogenyEstimate.Leg l).c₄ = 16 * (l ^ 2 - l + 1) ∧ (IsogenyEstimate.Leg l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  constructor
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, IsogenyEstimate.Leg, IsogenyEstimate.a2]
    ring
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, IsogenyEstimate.Leg, IsogenyEstimate.a2]
    ring

open Polynomial in
theorem deg_leg : ZilberPinkModularCurves.G.LegendreParameterDegree := by
  intro F hF x hx
  set xF : F := ⟨x, hx⟩ with hxF
  set P : F[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C xF * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hP
  set Q : ℂ[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C x * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hQ
  have hPQ : P.map (algebraMap F ℂ) = Q := by
    simp [hP, hQ, hxF]
    left
    rfl
  have hdeg : Q.natDegree = 6 := by rw [hQ]; compute_degree!
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg
  have hQd : Q.degree ≠ 0 := by
    rw [degree_eq_natDegree hQ0, hdeg]; decide
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root Q hQd
  have hl' : 256 * (l ^ 2 - l + 1) ^ 3 - x * (l ^ 4 - 2 * l ^ 3 + l ^ 2) = 0 := by
    simpa [hQ, IsRoot] using hl
  have hl0 : l ≠ 0 := by
    rintro rfl; norm_num at hl'
  have hl1 : l ≠ 1 := by
    rintro rfl; norm_num at hl'
  have hP0 : P ≠ 0 := by
    intro h; apply hQ0; rw [← hPQ, h, Polynomial.map_zero]
  have haev : aeval l P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hPQ]; exact hl
  have hint : IsIntegral F l := (IsAlgebraic.isIntegral ⟨P, hP0, haev⟩)
  have hPdeg : P.natDegree ≤ 6 := by rw [hP]; compute_degree
  have hfr : Module.finrank F (IntermediateField.adjoin F {l}) ≤ 6 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F l hP0 haev)).trans hPdeg
  have hfpos : 0 < Module.finrank F (IntermediateField.adjoin F {l}) := by
    have : FiniteDimensional F (IntermediateField.adjoin F {l}) :=
      IntermediateField.adjoin.finiteDimensional hint
    exact Module.finrank_pos
  have hF0 : 0 < Module.finrank ℚ F := Module.finrank_pos
  have htow : Module.finrank ℚ ((IntermediateField.adjoin F {l}).restrictScalars ℚ) =
      Module.finrank ℚ F * Module.finrank F (IntermediateField.adjoin F {l}) := by
    rw [Module.finrank_mul_finrank ℚ F (IntermediateField.adjoin F {l})]
    rfl
  refine ⟨l, hl0, hl1, ?_, (IntermediateField.adjoin F {l}).restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, hD⟩ := legendre_c4_discriminant l
    rw [h4, hD]
    have hne : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
      have : l - 1 ≠ 0 := sub_ne_zero.2 hl1
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hl0)) (pow_ne_zero _ this)
    rw [div_eq_iff hne]
    linear_combination 16 * hl'
  · intro y hy
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {l}) (⟨y, hy⟩ : F)
  · rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self F l
  · exact Module.finite_of_finrank_pos (by rw [htow]; positivity)
  · rw [htow, mul_comm]
    exact Nat.mul_le_mul_right _ hfr


theorem leg_map {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (IsogenyEstimate.Leg l).map φ = IsogenyEstimate.Leg (φ l) := by
  simp only [IsogenyEstimate.Leg, IsogenyEstimate.a2, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem legendre_j_map {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (IsogenyEstimate.Leg (φ l)).c₄ ^ 3 / (IsogenyEstimate.Leg (φ l)).Δ = φ ((IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ) := by
  rw [← leg_map, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem legendre_j_eq_of_parameter {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (l' : AlgebraicClosure K) (hleg : IsogenyEstimate.TranscendenceArgument.IsLeg W l') :
    (IsogenyEstimate.Leg l').c₄ ^ 3 / (IsogenyEstimate.Leg l').Δ =
      algebraMap K (AlgebraicClosure K) (W.c₄ ^ 3 / W.Δ) := by
  obtain ⟨Cv, hCv⟩ := hleg
  have hu : (↑Cv.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  rw [← hCv, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀,
    map_pow]
  rcases eq_or_ne (algebraMap K (AlgebraicClosure K) W.Δ) 0 with h | h
  · rw [h]; simp
  · field_simp

theorem legendreNoCM_of (hG1b : ZilberPinkModularCurves.G.G1b) : ZilberPinkModularCurves.G.LegendreNoCM := by
  intro F hF l hncm l' hleg ι L hcub β hβ
  by_contra hne
  have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
    rintro ⟨n, rfl⟩; exact hne ⟨n, rfl⟩
  have hcm : ZilberPinkModularCurves.IsCMValue (ZilberPinkModularCurves.P.latticeJInvariant L) := (ZilberPinkModularCurves.J.isCMIffLatticeEndomorphism_holds _).2 ⟨L, rfl, β, hβ', hβ⟩
  have hj : ZilberPinkModularCurves.P.latticeJInvariant L = (ι.comp (algebraMap F (AlgebraicClosure F)))
      ((IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ) := by
    rw [ZilberPinkModularCurves.J.latticeJInvariant_holds.2.1 L (ι l') hcub, legendre_j_map, legendre_j_eq_of_parameter _ l' hleg]
    rfl
  have hx : ((IsogenyEstimate.Leg (l : ℂ)).c₄ ^ 3 / (IsogenyEstimate.Leg (l : ℂ)).Δ) =
      algebraMap F ℂ ((IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ) := legendre_j_map (algebraMap F ℂ) l
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  obtain ⟨σ, hσ⟩ := ZilberPinkModularCurves.C.embeddingExtension_holds ℚ F ((ι.comp (algebraMap F (AlgebraicClosure F))).toRatAlgHom)
    (IsScalarTower.toAlgHom ℚ F ℂ)
  have hσx : σ (ZilberPinkModularCurves.P.latticeJInvariant L) = (IsogenyEstimate.Leg (l : ℂ)).c₄ ^ 3 / (IsogenyEstimate.Leg (l : ℂ)).Δ := by
    rw [hj, hx]
    exact congrArg (fun φ : F →ₐ[ℚ] ℂ => φ ((IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ)) hσ
  obtain ⟨N, hN2, hN⟩ := (ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds _).1 hcm
  have h2 := hG1b σ.toRingHom N _ _ hN
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2
  rw [hσx] at h2
  exact hncm ((ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds _).2 ⟨N, hN2, h2⟩)

end

end ZilberPinkModularCurves.G.LegendreParameterAndFactorials

namespace ZilberPinkModularCurves.G

theorem legendreParameterDegree_holds : LegendreParameterDegree := LegendreParameterAndFactorials.deg_leg

theorem legendreNoCM_of_G1b (h : G1b) : LegendreNoCM := LegendreParameterAndFactorials.legendreNoCM_of h

end ZilberPinkModularCurves.G
