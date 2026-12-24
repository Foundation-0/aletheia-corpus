/- Reading edition
Shows that every nonzero common zero of the polynomial relations on the combined theta
cone is a scalar multiple of a combined coordinate vector.
-/

import P.Periods.C.CombinedThetaCoordinateIndex
import P.Periods.E.EvenThetaLevelProjectiveImmersion
import P.AdditionalResults.P.PolynomialRecognitionOfConePoints
import P.AdditionalResults.T.ThetaNormRatioBound

namespace PeriodLatticeRealization.ConcreteEstimates.LawExists

open Transcendence.K Torsion5 AbelianVarietyGalois

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {m g k : ℕ} {c : importedCharts A.X (Fin m)}
  {u : (Fin g → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))}

theorem mem_theta_cone_of_polynomial_zeros (Z : ThetaCoordinateUniformization c u k)
    (period : ∀ l, Z.cover l = 0 → ∀ a, combinedThetaCoords Z (a + l) = ex (256 * sym a l) • combinedThetaCoords Z a)
    (holomorphic : ∀ i, IsHolomorphicAtIdentity Z.Ω 256 fun a => combinedThetaCoords Z a i) (ne : ∀ a, (fun p => combinedThetaCoords Z a (.inl p)) ≠ 0)
    {v : CombinedThetaIndex g m → ℂ} (hWitness : v ≠ 0)
    (h : ∀ P : MvPolynomial (CombinedThetaIndex g m) ℂ, (∀ a (c : ℂ), MvPolynomial.eval (c • combinedThetaCoords Z a) P = 0) →
      MvPolynomial.eval v P = 0) :
    ∃ (a : V (Fin g)) (c : ℂ), v = c • combinedThetaCoords Z a := by
  classical
  obtain ⟨R, hR⟩ := Z.siegelProof.exists_differential_equiv_rat
  choose f hf e using holomorphic
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin g → ℂ) → CombinedThetaIndex g m → ℂ, ∀ z i, ψ z i = f i z := ⟨_, fun _ _ => rfl⟩
  have hPsiDiff : Differentiable ℂ ψ := differentiable_pi.2 fun i => by
    simpa only [hψ] using hf i
  have value (a : V (Fin g)) :
      combinedThetaCoords Z a = ex (((256 : ℝ) : ℂ) * (hcLe2 a.1 ⬝ᵥ remaining_condition Z.Ω a)) • ψ (R a) := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hψ, hR]
    exact e i a
  have theta (z : Fin g → ℂ) (b : LayeredIndex (Fin g) 4) : ψ z (.inr b) = thetaLevel 4 Z.Ω ((4 : ℂ) • z) b := by
    obtain ⟨a, rfl⟩ := R.surjective z
    have h2 : scaledTranslatedThetaChar 4 Z.Ω (4 • a) =
        ex (((256 : ℝ) : ℂ) * (hcLe2 a.1 ⬝ᵥ remaining_condition Z.Ω a)) • thetaLevel 4 Z.Ω ((4 : ℂ) • remaining_condition Z.Ω a) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Z.siegelProof.shifted_eq_exp_smul, Prod.smul_fst, complexify_smul, periodMap_smul]
      congr 2
      · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        push_cast
        ring
    have h1 := congrFun (value a) (.inr b)
    rw [Pi.smul_apply, smul_eq_mul, combinedThetaCoords, Sum.elim_inr, h2, Pi.smul_apply, smul_eq_mul] at h1
    rw [← hR] at h1
    exact (mul_left_cancel₀ (ex_ne_zero2 _) h1).symm
  have ne' (z : Fin g → ℂ) : ψ z ≠ 0 := by
    obtain ⟨a, rfl⟩ := R.surjective z
    intro h0
    refine ne a (funext fun p => ?_)
    have h1 := congrFun (value a) (.inl p)
    rw [h0, smul_zero] at h1
    exact h1
  obtain ⟨B, hB, cover⟩ := Torsion5.exists_compact_fundamental_domain (n := Fin g)
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have compact : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ z ∈ Set.univ, ∃ w ∈ C, ∃ c : ℂ, ψ z = c • ψ w := by
    refine ⟨(fun x => R ((k : ℝ) • x)) '' B, hB.image (R.continuous.comp (continuous_const_smul _)),
      Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨a, rfl⟩ := R.surjective z
    obtain ⟨x, hx, l, hl⟩ := cover ((k : ℝ)⁻¹ • a)
    have ha : (k : ℝ) • x + k • localShiftPoint l = a := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← smul_add, ← hl, smul_inv_smul₀ k₀]
    have p := period (k • localShiftPoint l) (Z.exponent l) ((k : ℝ) • x)
    rw [ha, value, value, smul_smul, ← eq_inv_smul_iff₀ (ex_ne_zero2 _), smul_smul] at p
    exact ⟨_, ⟨x, hx, rfl⟩, _, p⟩
  have E := theta_level_projective_immersion Z.siegelProof (by decide : Even 4) four_ne_zero
  let π : (CombinedThetaIndex g m → ℂ) →L[ℂ] (LayeredIndex (Fin g) 4 → ℂ) :=
    ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (.inr b)
  have comp : (fun z => π (ψ z)) = fun z => thetaLevel 4 Z.Ω ((4 : ℂ) • z) :=
    funext fun z => funext fun b => theta z b
  have hNoEigen (z : Fin g → ℂ) (_ : z ∈ Set.univ) (t : Fin g → ℂ) (c : ℂ) (ht : fderiv ℂ ψ z t = c • ψ z) : t = 0 := by
    have d1 : HasFDerivAt (fun z => thetaLevel 4 Z.Ω ((4 : ℂ) • z))
        ((fderiv ℂ (thetaLevel 4 Z.Ω) ((4 : ℂ) • z)).comp ((4 : ℂ) • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
      (E.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (4 : ℂ))
    have d2 : HasFDerivAt (fun z => π (ψ z)) (π.comp (fderiv ℂ ψ z)) z :=
      π.hasFDerivAt.comp z (hPsiDiff z).hasFDerivAt
    rw [comp] at d2
    have d3 := DFunLike.congr_fun (d1.unique d2) t
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ht, map_smul] at d3
    have h4 := E.hNondegenerate16 ((4 : ℂ) • z) ((4 : ℂ) • t) c (by
      rw [map_smul, d3]
      exact congrArg (c • ·) (congrFun comp z))
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have cone : Cone Set.univ ψ := ⟨isOpen_univ, isPreconnected_univ,
    analyticOnNhd_of_differentiableOn2 isOpen_univ hPsiDiff.differentiableOn, fun z _ => ne' z, compact, hNoEigen⟩
  obtain ⟨z, -, c, hc⟩ := cone.exists_defining_polynomials hWitness fun P hP => h P fun a c => by
    rw [value, smul_smul]
    exact hP _ trivial _
  obtain ⟨a, rfl⟩ := R.surjective z
  refine ⟨a, c * (ex (((256 : ℝ) : ℂ) * (hcLe2 a.1 ⬝ᵥ remaining_condition Z.Ω a)))⁻¹, ?_⟩
  rw [hc, value, smul_smul, mul_assoc, inv_mul_cancel₀ (ex_ne_zero2 _), mul_one]

end PeriodLatticeRealization.ConcreteEstimates.LawExists
