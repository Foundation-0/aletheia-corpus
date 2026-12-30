import Mathlib
import ZilberPink.ModularCurves.GeneralField.ReductionStatements
import ZilberPink.ModularCurves.GeneralField.EmbeddingExtension
import ZilberPink.ModularCurves.JInvariant.ModularPolynomial
import ZilberPink.ModularCurves.JInvariant.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C.CMPointsAlgebraic₂

open Polynomial

noncomputable section

theorem cm_countable : {x : ℂ | IsCMValue x}.Countable := by
  have hsub : {x : ℂ | IsCMValue x} ⊆ ⋃ v : ℤ × ℤ × ℤ,
      modularJ '' {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} := by
    rintro x ⟨τ, a, b, c, ha, hq, rfl⟩
    exact Set.mem_iUnion.2 ⟨(a, b, c), τ, ⟨ha, hq⟩, rfl⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun v => ?_)
  refine Set.Countable.image ?_ _
  by_cases ha : v.1 = 0
  · have : {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} = ∅ := by
      ext τ; simp [ha]
    rw [this]; exact Set.countable_empty
  · set P : Polynomial ℂ := C (v.1 : ℂ) * X ^ 2 + C (v.2.1 : ℂ) * X + C (v.2.2 : ℂ) with hP
    have hdeg : P.natDegree = 2 := by
      rw [hP]; compute_degree!
    have hP0 : P ≠ 0 := by
      intro h; rw [h] at hdeg; simp at hdeg
    have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP0
    refine Set.Countable.mono (s₂ := (fun τ : UpperHalfPlane => (τ : ℂ)) ⁻¹' {z : ℂ | P.IsRoot z}) ?_ ?_
    · rintro τ ⟨-, hq⟩
      show P.IsRoot (τ : ℂ)
      simp [hP, Polynomial.IsRoot, hq]
    · exact (hfin.preimage UpperHalfPlane.coe_injective.injOn).countable

theorem eval_diag (Φ : Polynomial (Polynomial ℂ)) (x : ℂ) :
    (Φ.eval X).eval x = evalEval x x Φ := by
  have h1 : (Φ.eval X).eval x = eval₂ (evalRingHom x) x Φ := by
    rw [← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_X]
  have h2 : evalEval x x Φ = eval₂ (evalRingHom x) x Φ := by
    rw [Polynomial.evalEval, ← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_C]
  rw [h1, h2]

theorem modularRelSelfFinite_of_modularPolynomial (hJ4 : ZilberPinkModularCurves.J.J4b) (hJ5 : ZilberPinkModularCurves.J.IsCMIffModularRelSelf) : ModularRelSelfFinite := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := hJ4 N (by omega)
  set ψ : Polynomial ℂ := Φ.eval X
  have hψ : ∀ x, ψ.eval x = 0 ↔ ModRel N x x := fun x => by
    rw [eval_diag]; exact hΦ x x
  have hψ0 : ψ ≠ 0 := by
    intro h0
    have huniv : (Set.univ : Set ℂ) ⊆ {x : ℂ | IsCMValue x} := fun x _ =>
      (hJ5 x).2 ⟨N, hN, (hψ x).1 (by rw [h0]; simp)⟩
    have hc : (Set.univ : Set ℂ).Countable := Set.Countable.mono huniv cm_countable
    exact not_countable_complex hc
  refine (Polynomial.finite_setOfPred_isRoot hψ0).subset fun x hx => ?_
  exact (hψ x).2 hx

theorem modularRelSelfAlgebraic_of_finite_of_stable (hfin : ModularRelSelfFinite) (hC1 : C1) (hst : C2stab) : ModularRelSelfAlgebraic := by
  intro N hN x hx
  by_contra hq
  have htr : Transcendental ℚ x := fun h => hq (mem_algebraicClosure_iff.2 h)
  have hmem : ∀ m : ℤ, x + (m : ℂ) ∈ {z : ℂ | ModRel N z z} := by
    intro m
    obtain ⟨σ, hσ⟩ := hC1 ℚ x htr m
    have := hst N σ.toRingHom x hx
    simpa [hσ] using this
  have hinj : Function.Injective (fun m : ℤ => x + (m : ℂ)) := by
    intro a b h
    simpa using h
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin N hN)

theorem boundedDegreeCMValuesFinite_of_largeGaloisOrbits (hfin : ModularRelSelfFinite) (hLO : LargeGaloisOrbits) : BoundedDegreeCMValuesFinite := by
  intro A B hA hU m
  obtain ⟨κ, hκ, hrest⟩ := hLO B
  obtain ⟨c, hc, hF⟩ := hrest A hA hU
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => hfin N hN.1).subset ?_
  rintro x ⟨hcm, hq, hdeg⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, hNle, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) hcm
  rw [IntermediateField.adjoin.finrank hint] at hNle
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := hNle.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdeg)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

end

end ZilberPinkModularCurves.C.CMPointsAlgebraic₂

namespace ZilberPinkModularCurves.C

theorem modularRelSelfFinite_holds : ModularRelSelfFinite := CMPointsAlgebraic₂.modularRelSelfFinite_of_modularPolynomial ZilberPinkModularCurves.J.modularPolynomialExists_holds ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds

theorem modularRelSelfAlgebraic_of_stable (h : C2stab) : ModularRelSelfAlgebraic := CMPointsAlgebraic₂.modularRelSelfAlgebraic_of_finite_of_stable modularRelSelfFinite_holds C1_holds h

theorem modularRelSelfAlgebraic_of_transport (h : ZilberPinkModularCurves.G.G1b) : ModularRelSelfAlgebraic := modularRelSelfAlgebraic_of_stable (modularRelSelfStable_of_transport h)

theorem C2_given_holds : C2_given := fun hJ4 hJ5 hG1 hC1 =>
  ⟨CMPointsAlgebraic₂.modularRelSelfFinite_of_modularPolynomial hJ4 hJ5,
    CMPointsAlgebraic₂.modularRelSelfAlgebraic_of_finite_of_stable (CMPointsAlgebraic₂.modularRelSelfFinite_of_modularPolynomial hJ4 hJ5) hC1 (modularRelSelfStable_of_transport hG1)⟩

theorem Bm_of_largeOrbit (h : LargeGaloisOrbits) : BoundedDegreeCMValuesFinite := CMPointsAlgebraic₂.boundedDegreeCMValuesFinite_of_largeGaloisOrbits modularRelSelfFinite_holds h

theorem conditionalBm_holds : BoundedDegreeCMFiniteOfLargeOrbits := fun hfin hLO => CMPointsAlgebraic₂.boundedDegreeCMValuesFinite_of_largeGaloisOrbits hfin hLO

end ZilberPinkModularCurves.C
