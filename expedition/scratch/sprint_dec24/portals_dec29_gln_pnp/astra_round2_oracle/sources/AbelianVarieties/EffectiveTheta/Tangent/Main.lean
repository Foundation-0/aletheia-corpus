import AbelianVarieties.EffectiveTheta.Tangent.DominatedCoordinates
import AbelianVarieties.EffectiveTheta.Tangent.PeriodCoordinates
import AbelianVarieties.EffectiveTheta.Tangent.Heights
import AbelianVarieties.EffectiveTheta.Tangent.FourierExpansion
import AbelianVarieties.EffectiveTheta.ModularCone.Integrality
import AbelianVarieties.EffectiveTheta.ModularAction.Main
import AbelianVarieties.EffectiveTheta.Siegel.Main
import AbelianVarieties.EffectiveTheta.Fourier.Theta

namespace ThetaBound

open AnalyticThetaSeries.K Matrix

open ModularCone Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem Estimates.tangentHeight (hP : JetPeriodic) (hA : ModularAction) (hC : NullInClass) (hB : JetBound)
    (hE : JetExpansion) (h : Estimates N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    TangentHeight g N M (heightLoss (systemBound g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine tangentHeight_of_family hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β hΩ hχ hα hu hw => ?_
  have ha : Congruent M (torsion M l) 0 := congruent_zero_iff.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := exists_conjugates hP hM h₂ hN ha χ
  have red : ∀ Ω, InSiegelHalfSpace₂ Ω → ∃ s ξ, period M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      family N M (torsion M l) χ (jet Ω) = c • family N M (torsion M l) χ ((δ s).jetRow (period M ξ)) := fun Ω hΩ => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω hΩ
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' hΩ st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := exists_period_eq hM (h.siegel _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.siegel _ hF) ▸ h₃.family_eq hP hΩ (h.siegel _ hF)⟩
  have back : ∀ s Ω', InSiegelHalfSpace₂ Ω' → ∃ Ω, InSiegelHalfSpace₂ Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      family N M (torsion M l) χ ((δ s).jetRow Ω') = c • family N M (torsion M l) χ (jet Ω) := fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.family_eq (N := N) (a := torsion M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (FamilyIndex g N M) S (systemBound g M R) :=
    { domain := {ξ | InSiegelHalfSpace₂ (period M ξ)}
      reduced := {ξ | period M ξ ∈ F}
      value := fun s ξ => family N M (torsion M l) χ ((δ s).jetRow (period M ξ))
      pos := by unfold systemBound; positivity
      card_variables := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      card_conjugates := card.trans (by unfold systemBound; omega)
      isOpen := isOpen_period
      isPreconnected := isPreconnected_period
      reduced_subset := fun ξ hξ => h.siegel _ hξ
      shift_mem := fun ξ hξ t ht => period_shift hξ ht
      cyclotomicFourierSeries := fun s i => (cyclotomicFourierSeries_family hP hE hM h₂ hN ha i).mono (by unfold systemBound; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.family_eq (N := N) (a := torsion M l) (χ := χ) hP h₁ h₃
        obtain ⟨ξ', rfl⟩ := exists_period_eq hM h₃.1
        exact ⟨ξ', h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', ξ', h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', ξ', h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.imAtLeast _ hξ).shift hR (B := systemBound g M R) (by unfold systemBound; omega) ht
        refine ⟨k.sg (by positivity), fun s => (norm_family_le hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.le_norm_family (a := torsion M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (valueBound g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ familyDegree g * valueBound g M R ≤ systemBound g M R by unfold systemBound; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ systemBound g M R := by unfold systemBound; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω hΩ
  refine heightTransfer _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.siegel _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤ (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have near : ∀ᶠ t : ℂ in 𝓝 0, InSiegelHalfSpace₂ (period M (ξ + t • v)) :=
      line.continuousAt.eventually (isOpen_period.mem_nhds (by simpa using h.siegel _ hξ))
    refine eq_zero_of_period_eq_zero hM (h.eq_zero_of_hasDerivAt (a := torsion M l) (χ := χ) (γ := δ s) (c := c)
      hP hM h₂ hN hξ (isSymm_period v)
      (by simpa only [period_add_smul] using near) (fun b => ?_)
      (h.family_ne_zero hP hA hC hM h₂ hN (h.siegel _ hξ)) fun j => by simp only [← period_add_smul]; exact hd j)
    have an := (hE g M b none).choose_spec.1.analyticOnNhd isOpen_period _ near.self_of_nhds
    refine (an.differentiableAt.comp 0 line).congr_of_eventuallyEq (near.mono fun t ht => ?_)
    simp only [← period_add_smul, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.trace_le (a := torsion M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, isCompact_preimage_period hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.family_ne_zero hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem tangentBoundEff : TangentBoundEff := by
  obtain ⟨N, R, h₁, h₂, h⟩ := reduction
  refine ⟨N, fun g M => heightLoss (systemBound g M (R g)), h₁, computable_heightLoss.comp
    (computable_systemBound Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.immersion_level jetPeriodic modularAction h₃, fun M hM hN =>
    hF.tangentHeight jetPeriodic modularAction nullInClass jetBound jetExpansion h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end ThetaBound
