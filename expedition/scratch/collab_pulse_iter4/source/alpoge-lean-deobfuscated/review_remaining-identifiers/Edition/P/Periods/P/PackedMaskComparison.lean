/- Reading edition
Expresses level four theta vectors through scaled theta values, shows proportional theta
vectors force differences into the period lattice, and proves the packed mask matching
statement.
-/

import P.Periods.G.GeneralPipelineStatements
import P.Periods.E.EvenThetaLevelProjectiveImmersion
import P.Periods.T.ThetaConstantsAsLineBundleSections
import P.Periods.T.TorsionClassLatticeCriterion

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem ConcreteEstimates ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open scoped Polynomial AlgebraicGeometry

namespace PackedMaskComparison

variable {G : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem level_four_theta_eq_scaled {Ω : Matrix (Fin G) (Fin G) ℂ} (h : CellAssignment Ω) (a : V (Fin G)) :
    levelFourTheta Ω a = ex ((4 : ℕ) ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) • thetaLevel 4 Ω (remaining_condition Ω a) := by
  rw [← h.shifted_eq_exp_smul]
  funext i
  exact theta_const_eq_translate h _ i

theorem sub_mem_period_of_proportional (W : ArithmeticThetaSystem G 1 Γ) {a a' : V (Fin G)} {κ : ℂ}
    (e : levelFourTheta W.Ω a = κ • levelFourTheta W.Ω a') : a - a' ∈ W.periodLattice3 := by
  have E := theta_level_projective_immersion W.siegelProof (by decide : Even 4) four_ne_zero
  rw [level_four_theta_eq_scaled W.siegelProof, level_four_theta_eq_scaled W.siegelProof, smul_smul] at e
  obtain ⟨l, hl⟩ := mem_periodLattice_iff.1 ((E.fibre (remaining_condition W.Ω a) (remaining_condition W.Ω a')).1
    ⟨_, by rw [mul_smul, ← e, inv_smul_smul₀ (PiIExponential.ex_ne_zero _)]⟩)
  obtain ⟨P, hP⟩ := W.siegelProof.exists_differential_equiv_rat
  rw [← hP, ← map_sub, P.injective.eq_iff] at hl
  refine ArithmeticThetaSystem.mem_periodLattice_iff5.2 ⟨ofIntPair2 l, ?_, by rw [withTensor_ofIntPair, hl]⟩
  simpa using W.exponent _ (ofIntPair_mem_intLattice l)

end PackedMaskComparison

open PackedMaskComparison in
theorem packed_masks_match : packedMasksMatchStatement := by
  intro G Γ W σ b b' hk
  obtain ⟨d, -, hd⟩ := hk
  have form (i) : IsLatticeSection W.Ω W.lattice (4 ^ 2) (scaledThetaCoordinate 4 W.Ω i) :=
    NormalTorsionKernel.scaled_theta_invariant_form four_ne_zero (by decide) i
  have fwd (c) (hs : W.ValuesConjugate σ b c) : ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ValuesConjugate (levelFourTheta W.Ω) σ.1 b c := by
    obtain ⟨κ, -, hκ⟩ := hs 4 four_ne_zero (by decide)
    refine ⟨κ * d, funext fun i => ?_⟩
    have hTorsionMem : IsLatticeSection W.Ω W.lattice (4 ^ 2) (d • scaledThetaCoordinate 4 W.Ω i) :=
      (latticeSectionSpace W.Ω W.lattice (4 ^ 2)).smul_mem d (form i)
    have k := hκ _ _ (form i) hTorsionMem (hd i)
    simp only [Pi.smul_apply, smul_eq_mul] at k ⊢
    rw [k]
    ring
  refine ⟨fwd b', fun ⟨hFwd, h₀⟩ => ?_⟩
  obtain ⟨c, hc⟩ := packed_mask_image_of_span theta_span_embedding G 1 Γ W σ b
  obtain ⟨κ₁, h₁⟩ := fwd c hc
  obtain ⟨i, hi⟩ := (exists_normal_torsion_kernel G 1 Γ W 4 four_ne_zero (by decide)).2.1 b
  have hKappaNeZero : hFwd ≠ 0 := by
    rintro rfl
    have k := congrFun h₀ i
    simp only [zero_smul, Pi.zero_apply, map_eq_zero] at k
    exact hi k
  have e : levelFourTheta W.Ω b' = (hFwd⁻¹ * κ₁) • levelFourTheta W.Ω c := by
    rw [mul_smul, ← h₁, h₀, inv_smul_smul₀ hKappaNeZero]
  refine ((packed_mask_compatible theta_span_embedding G 1 Γ W σ).1 b c b b' hc (by rw [sub_self]; exact zero_mem _)).2 ?_
  exact sub_mem_period_of_proportional W e

end PeriodLatticeRealization.UniformExplicitBoundsForm
