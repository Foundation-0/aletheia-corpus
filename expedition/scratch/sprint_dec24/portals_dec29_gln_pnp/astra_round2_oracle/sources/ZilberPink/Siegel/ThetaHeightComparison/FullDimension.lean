import ZilberPink.Siegel.SiegelMethodStatements
import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Main

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Bridge
open AbcNumberFields.ThetaHeights MvPolynomial

theorem continuous_evalPair {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => evalPair F p.1 p.2 := by
  simp only [evalPair, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finset_sum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

theorem fill_of : FillingOfHolomorphy := by
  intro hol κ _ P h n A hP hA htr hcl himm x hx hxh
  obtain ⟨d, 𝒢, hG⟩ := graphPresentationExists_holds κ P hP h fun hh => hxh (hx h hh)
  obtain ⟨g1, g2, g3, g4, -, g6, g7, g8, g9⟩ := id hG
  have hAZ : A ⊆ zeroLocus ℂ P := fun a ha p hp => by rw [← hA] at hp; exact hp a ha
  have hd : d ≤ n := by
    by_contra hc
    have hle : n + 1 ≤ d := by omega
    obtain ⟨R, hR, hm⟩ := htr fun i => 𝒢.coord (Fin.castLE hle i)
    refine g4 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) (by rw [aeval_rename]; exact hm)
    exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  have hconn : IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.coords x) 𝒢.disc ≠ 0}) := by
    have h1 := (monicCoverConnectedOf_holds hypersurfaceComplementConnected_holds linewisePolynomial_holds
      d 𝒢.eqn 𝒢.disc g1 g2 g3 g9).isPreconnected.image
      (fun p i => evalPair (𝒢.numer i) p.1 p.2 / eval p.1 𝒢.disc)
      (continuousOn_pi.2 fun i => (continuous_evalPair _).continuousOn.div
        ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1)
    have hinv : ∀ y ∈ zeroLocus ℂ P, eval (𝒢.coords y) 𝒢.disc ≠ 0 →
        (fun i => evalPair (𝒢.numer i) (𝒢.coords y) (eval y 𝒢.sep) / eval (𝒢.coords y) 𝒢.disc) = y :=
      fun y hy h0 => funext fun i => by rw [← (g7 y hy h0).2 i, mul_div_cancel_left₀ _ h0]
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      exact ⟨(𝒢.coords y, eval y 𝒢.sep), ⟨h0, g6 y hy⟩, hinv y hy h0⟩
    · rintro ⟨⟨s, u⟩, ⟨h0, hu⟩, rfl⟩
      obtain ⟨y, hy, rfl, rfl⟩ := g8 s u h0 hu
      simp only [hinv y hy h0]
      exact ⟨hy, h0⟩
  have hopen : ∀ y ∈ A, eval (𝒢.coords y) 𝒢.disc ≠ 0 → y ∈ interior (A ∪ (zeroLocus ℂ P)ᶜ) := by
    intro y hy h0
    obtain ⟨Φ, r, hr, rfl, hΦ, hinj, hm⟩ := himm y hy (g7 y (hAZ hy) h0).1
    obtain ⟨O, hO, hsub⟩ := immersionOpenIntoGraph_holds κ P h d 𝒢 hG (Fin n → ℂ) (by simpa using hd) Φ _ 0
      Metric.isOpen_ball (Metric.mem_ball_self hr) (hol n κ Φ _ Metric.isOpen_ball hΦ) hinj
      (fun w hw => hAZ (hm w hw)) h0
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hO fun z hz => ?_)
    by_cases hz' : z ∈ zeroLocus ℂ P
    · obtain ⟨w, hw, rfl⟩ := hsub ⟨hz', hz⟩
      exact Or.inl (hm w hw)
    · exact Or.inr hz'
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ A, eval (𝒢.coords a) 𝒢.disc ≠ 0 := by
    by_contra hc
    push Not at hc
    refine g4 𝒢.disc g3 ?_
    rw [← hA]
    intro a ha
    rw [← hc a ha, ← AlgHom.comp_apply, comp_aeval]
    rfl
  have hsub : zeroLocus ℂ P ∩ {x | eval (𝒢.coords x) 𝒢.disc ≠ 0} ⊆ closure A := by
    intro y hy
    by_contra hc
    obtain ⟨z, hz, z1, z2⟩ := hconn _ (closure A)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases hz' : z ∈ closure A
        · exact Or.inl (hopen z (hcl z hz' (g7 z hz.1 hz.2).1) hz.2)
        · exact Or.inr hz')
      ⟨a, ⟨hAZ ha, ha0⟩, hopen a ha ha0⟩ ⟨y, hy, hc⟩
    exact z2 (subset_closure ((interior_subset z1).resolve_right fun hn => hn hz.1))
  exact hcl x (closure_minimal hsub isClosed_closure (zeroLocusClosureOffDisc_holds κ P h d 𝒢 hP hG hx)) hxh

end SiegelZilberPink.Bridge
