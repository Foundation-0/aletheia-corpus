/- Reading edition
Combines continuity of the integral symplectic action with norm comparisons for permuted
theta coordinates to show large theta products force points into a translate of a compact
set.
-/

import Mathlib
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.S.SiegelTranslationsAndCompactReduction
import P.Siegel.T.ThetaLevelGroupStructure

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex

variable {g : ℕ}

private theorem arithmeticAction_mul4 (γ δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (γ * δ).1 τ = act2 γ.1 (act2 δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := gram_bounds g
  have hmul : intToRat (γ * δ).1 = intToRat γ.1 * intToRat δ.1 := by
    exact Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, hmul, ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1]

private theorem arithmeticAction_one2 (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := gram_bounds g
  have hMapOne : intToRat (1 : SubFamily g).1 = 1 := by simp [intToRat]
  rw [h1, hMapOne, (h3 τ).1]

private theorem arithmeticAction_mem_siegel2 (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨h1, h2, -, h4⟩ := gram_bounds g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem continuousOn_arithmeticAction2 (γ : SubFamily g) : ContinuousOn (act2 γ.1) (siegelProof g) := by
  obtain ⟨h1, h2, -, h4⟩ := gram_bounds g
  have : act2 γ.1 = rationalSymplecticAction (intToRat γ.1) := funext fun τ => h1 γ.1 τ
  rw [this]
  exact (h4 _ (h2 γ).1).1

private theorem norm_bounds_of_theta_permutation {M : ℕ} {σ τ : CoordinateFamily g} (π : LayeredIndex g M ≃ LayeredIndex g M) (ζ : LayeredIndex g M → ℂ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (s : ℂ) (h : ∀ i, thetaConstantAtLevel M σ (π i) = s * ζ i * thetaConstantAtLevel M τ i)
    (T : Finset (LayeredIndex g M)) :
    ‖thetaConstantAtLevel M σ‖ ≤ ‖s‖ * ‖thetaConstantAtLevel M τ‖ ∧
      ‖ratIndicator M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ T.card * ‖ratIndicator M T τ‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [← π.apply_symm_apply j, h, norm_mul, norm_mul, hζ, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  · simp only [ratIndicator, Finset.prod_map, Equiv.coe_toEmbedding, h, norm_prod, norm_mul, hζ,
      Finset.prod_mul_distrib, Finset.prod_const, norm_pow, one_pow, mul_one]

theorem local_log_approximation_separation : LocalLogApproximationAndSeparation := by
  intro g M 𝒯 hL ε hε
  obtain ⟨-, hnormal, hfin, -⟩ := theta_level_group_properties g M 𝒯 hL
  obtain ⟨hM, -, c, c', -, hc', hcc, -, hLevelCondition, -, hB⟩ := hL
  obtain ⟨-, hDomainProperty, hDomainBound, -, -⟩ := siegel_translation_and_compactness g
  obtain ⟨C, δ, hδ, hDecayBound⟩ := hB.decay
  set R : ℝ := -Real.log (ε * δ ^ 4 ^ g / C) / δ with hR
  set K₀ : Set (CoordinateFamily g) := {σ | IsReduced3 c' σ ∧ imaginaryTrace σ ≤ R}
  have hSubsetDomain : K₀ ⊆ siegelProof g := fun σ hσ => hσ.1.1
  set reps : Set (SubFamily g) := Set.range fun q : SubFamily g ⧸ diagonal_equalizer_stable g M => q.out
  have hRepsFinite : reps.Finite := Set.finite_range _
  refine ⟨⋃ r ∈ reps, act2 r.1 '' K₀, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun r _ => Set.image_subset_iff.2 fun σ hσ => arithmeticAction_mem_siegel2 r (hSubsetDomain hσ)
  · exact hRepsFinite.isCompact_biUnion fun r _ =>
      (hDomainBound c' R hc').image_of_continuousOn ((continuousOn_arithmeticAction2 r).mono hSubsetDomain)
  intro T hT τ hτ hineq
  obtain ⟨γ, hγ⟩ := hLevelCondition τ hτ
  have hσ : IsReduced3 c' (act2 γ.1 τ) := hDomainProperty c c' _ hc' hcc hγ
  obtain ⟨π, ζ, hζ, hPermutationAction, hs⟩ := hB.mono γ
  obtain ⟨s, -, hsi⟩ := hs τ hτ
  have hZetaNormOne : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))
  obtain ⟨hnorm, hProductNorm⟩ := norm_bounds_of_theta_permutation π ζ hZetaNormOne s hsi T
  rw [hB.card T hT] at hProductNorm
  have hScaledNormPowLe : ε * ‖thetaConstantAtLevel M (act2 γ.1 τ)‖ ^ 4 ^ g ≤ ‖ratIndicator M (T.map π.toEmbedding) (act2 γ.1 τ)‖ := by
    rw [hProductNorm]
    calc ε * ‖thetaConstantAtLevel M (act2 γ.1 τ)‖ ^ 4 ^ g ≤ ε * (‖s‖ * ‖thetaConstantAtLevel M τ‖) ^ 4 ^ g := by gcongr
      _ = ‖s‖ ^ 4 ^ g * (ε * ‖thetaConstantAtLevel M τ‖ ^ 4 ^ g) := by ring
      _ ≤ ‖s‖ ^ 4 ^ g * ‖ratIndicator M T τ‖ := by gcongr
  obtain ⟨⟨i, hi⟩, -, hDecompBound⟩ := hDecayBound _ hσ
  have hEpsilonDeltaLeDecay : ε * δ ^ 4 ^ g ≤ C * Real.exp (-(δ * imaginaryTrace (act2 γ.1 τ))) := by
    calc ε * δ ^ 4 ^ g ≤ ε * ‖thetaConstantAtLevel M (act2 γ.1 τ)‖ ^ 4 ^ g := by
          gcongr
          exact hi.trans (norm_le_pi_norm _ i)
      _ ≤ _ := hScaledNormPowLe
      _ ≤ _ := hDecompBound _ (hPermutationAction T hT)
  have hpos : 0 < ε * δ ^ 4 ^ g := by positivity
  have hC : 0 < C := by
    by_contra hC
    have : C * Real.exp (-(δ * imaginaryTrace (act2 γ.1 τ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.exp_pos _).le
    linarith
  have hHeightLeR : imaginaryTrace (act2 γ.1 τ) ≤ R := by
    have h1 : ε * δ ^ 4 ^ g / C ≤ Real.exp (-(δ * imaginaryTrace (act2 γ.1 τ))) := by
      rw [div_le_iff₀ hC]; linarith
    have h2 := Real.log_le_log (div_pos hpos hC) h1
    rw [Real.log_exp] at h2
    rw [hR, le_div_iff₀ hδ]
    linarith
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (diagonal_equalizer_stable g M) γ⁻¹
  set r : SubFamily g := (QuotientGroup.mk γ⁻¹ : SubFamily g ⧸ diagonal_equalizer_stable g M).out
  refine ⟨r * h⁻¹ * r⁻¹, hnormal.conj_mem _ (inv_mem h.2) r, act2 r.1 (act2 γ.1 τ),
    Set.mem_biUnion ⟨_, rfl⟩ ⟨_, ⟨hσ, hHeightLeR⟩, rfl⟩, ?_⟩
  have hActionMem : act2 γ.1 τ ∈ siegelProof g := hσ.1
  rw [← arithmeticAction_mul4 _ _ hActionMem, ← arithmeticAction_mul4 _ _ hτ]
  have : r * h⁻¹ * r⁻¹ * r * γ = 1 := by rw [hh, Subgroup.coe_inv]; group
  rw [this, arithmeticAction_one2]

end Siegel2
