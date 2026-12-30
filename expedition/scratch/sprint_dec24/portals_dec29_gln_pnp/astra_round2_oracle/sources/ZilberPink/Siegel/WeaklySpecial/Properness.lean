import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements
import ZilberPink.Siegel.WeaklySpecial.SymplecticAction
import ZilberPink.Siegel.WeaklySpecial.TranslationsAndCompacts
import ZilberPink.Siegel.WeaklySpecial.ThetaTransformation

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex

variable {g : ℕ}

private theorem act_mul (γ δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (γ * δ).1 τ = act γ.1 (act δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := L2_holds g
  have hmul : toQ (γ * δ).1 = toQ γ.1 * toQ δ.1 := by
    exact Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, hmul, ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1]

private theorem act_one (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := L2_holds g
  have hone : toQ (1 : Sp g).1 = 1 := by simp [toQ]
  rw [h1, hone, (h3 τ).1]

private theorem act_mem (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : act γ.1 τ ∈ siegel g := by
  obtain ⟨h1, h2, -, h4⟩ := L2_holds g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem act_continuousOn (γ : Sp g) : ContinuousOn (act γ.1) (siegel g) := by
  obtain ⟨h1, h2, -, h4⟩ := L2_holds g
  have : act γ.1 = rationalSiegelAction (toQ γ.1) := funext fun τ => h1 γ.1 τ
  rw [this]
  exact (h4 _ (h2 γ).1).1

private theorem norm_transform {M : ℕ} {σ τ : Pt g} (π : LevelCharacteristic g M ≃ LevelCharacteristic g M) (ζ : LevelCharacteristic g M → ℂ)
    (hζ : ∀ i, ‖ζ i‖ = 1) (s : ℂ) (h : ∀ i, thetaNull₂ M σ (π i) = s * ζ i * thetaNull₂ M τ i)
    (T : Finset (LevelCharacteristic g M)) :
    ‖thetaNull₂ M σ‖ ≤ ‖s‖ * ‖thetaNull₂ M τ‖ ∧
      ‖chi M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ T.card * ‖chi M T τ‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [← π.apply_symm_apply j, h, norm_mul, norm_mul, hζ, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
  · simp only [chi, Finset.prod_map, Equiv.coe_toEmbedding, h, norm_prod, norm_mul, hζ,
      Finset.prod_mul_distrib, Finset.prod_const, norm_pow, one_pow, mul_one]

theorem properOffBoundary_holds : PropernessOffBoundary := by
  intro g M 𝒯 hL ε hε
  obtain ⟨-, hnormal, hfin, -⟩ := A2_holds g M 𝒯 hL
  obtain ⟨hM, -, c, c', -, hc', hcc, -, hred, -, hB⟩ := hL
  obtain ⟨-, hdown, hcpt, -, -⟩ := siegel_translations_and_compact_sets g
  obtain ⟨C, δ, hδ, hdec⟩ := hB.decay
  set R : ℝ := -Real.log (ε * δ ^ 4 ^ g / C) / δ with hR
  set K₀ : Set (Pt g) := {σ | Reduced c' σ ∧ trIm σ ≤ R}
  have hK₀s : K₀ ⊆ siegel g := fun σ hσ => hσ.1.1
  set reps : Set (Sp g) := Set.range fun q : Sp g ⧸ stab g M => q.out
  have hreps_fin : reps.Finite := Set.finite_range _
  refine ⟨⋃ r ∈ reps, act r.1 '' K₀, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun r _ => Set.image_subset_iff.2 fun σ hσ => act_mem r (hK₀s hσ)
  · exact hreps_fin.isCompact_biUnion fun r _ =>
      (hcpt c' R hc').image_of_continuousOn ((act_continuousOn r).mono hK₀s)
  intro T hT τ hτ hineq
  obtain ⟨γ, hγ⟩ := hred τ hτ
  have hσ : Reduced c' (act γ.1 τ) := hdown c c' _ hc' hcc hγ
  obtain ⟨π, ζ, hζ, hπT, hs⟩ := hB.mono γ
  obtain ⟨s, -, hsi⟩ := hs τ hτ
  have hζn : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))
  obtain ⟨hnorm, hchi⟩ := norm_transform π ζ hζn s hsi T
  rw [hB.card T hT] at hchi
  have hratio : ε * ‖thetaNull₂ M (act γ.1 τ)‖ ^ 4 ^ g ≤ ‖chi M (T.map π.toEmbedding) (act γ.1 τ)‖ := by
    rw [hchi]
    calc ε * ‖thetaNull₂ M (act γ.1 τ)‖ ^ 4 ^ g ≤ ε * (‖s‖ * ‖thetaNull₂ M τ‖) ^ 4 ^ g := by gcongr
      _ = ‖s‖ ^ 4 ^ g * (ε * ‖thetaNull₂ M τ‖ ^ 4 ^ g) := by ring
      _ ≤ ‖s‖ ^ 4 ^ g * ‖chi M T τ‖ := by gcongr
  obtain ⟨⟨i, hi⟩, -, hdecT⟩ := hdec _ hσ
  have hlow : ε * δ ^ 4 ^ g ≤ C * Real.exp (-(δ * trIm (act γ.1 τ))) := by
    calc ε * δ ^ 4 ^ g ≤ ε * ‖thetaNull₂ M (act γ.1 τ)‖ ^ 4 ^ g := by
          gcongr
          exact hi.trans (norm_le_pi_norm _ i)
      _ ≤ _ := hratio
      _ ≤ _ := hdecT _ (hπT T hT)
  have hpos : 0 < ε * δ ^ 4 ^ g := by positivity
  have hC : 0 < C := by
    by_contra hC
    have : C * Real.exp (-(δ * trIm (act γ.1 τ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.exp_pos _).le
    linarith
  have htr : trIm (act γ.1 τ) ≤ R := by
    have h1 : ε * δ ^ 4 ^ g / C ≤ Real.exp (-(δ * trIm (act γ.1 τ))) := by
      rw [div_le_iff₀ hC]; linarith
    have h2 := Real.log_le_log (div_pos hpos hC) h1
    rw [Real.log_exp] at h2
    rw [hR, le_div_iff₀ hδ]
    linarith
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (stab g M) γ⁻¹
  set r : Sp g := (QuotientGroup.mk γ⁻¹ : Sp g ⧸ stab g M).out
  refine ⟨r * h⁻¹ * r⁻¹, hnormal.conj_mem _ (inv_mem h.2) r, act r.1 (act γ.1 τ),
    Set.mem_biUnion ⟨_, rfl⟩ ⟨_, ⟨hσ, htr⟩, rfl⟩, ?_⟩
  have hσs : act γ.1 τ ∈ siegel g := hσ.1
  rw [← act_mul _ _ hσs, ← act_mul _ _ hτ]
  have : r * h⁻¹ * r⁻¹ * r * γ = 1 := by rw [hh, Subgroup.coe_inv]; group
  rw [this, act_one]

end SiegelZilberPink
