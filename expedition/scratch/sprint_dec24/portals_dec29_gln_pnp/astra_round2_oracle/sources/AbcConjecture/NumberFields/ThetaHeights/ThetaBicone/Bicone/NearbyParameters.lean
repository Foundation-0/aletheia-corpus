module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.LocalParameters

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem biconeParametersNearOfPieces_holds : BiconeParametersNearOfPieces := by
  intro hCont hB hC g
  obtain ⟨Mb, hMb, hb⟩ := hB g
  obtain ⟨Mc, hMc, hc⟩ := hC g
  refine ⟨Mb * Mc, Nat.mul_pos hMb hMc, fun M hM hdiv τ z₀ hτ hz ε hε => ?_⟩
  obtain ⟨K, hK, hKs, O, hO, hKO⟩ :=
    hb M hM (dvd_trans (Dvd.intro _ rfl) hdiv) τ z₀ hτ hz
  have hcc := hc M hM (dvd_trans (Dvd.intro_left _ rfl) hdiv) τ z₀ hτ hz
  let W : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) :=
    {p | ∀ᶠ q in nhds p, Siegel q.1 →
      ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel τ'' ∧
        biconeScaled M τ'' z' s' r' = biconeScaled M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
        ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε}
  have hWo : IsOpen W := isOpen_setOfPred_eventually_nhds
  have himg : IsCompact ((fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      biconeScaled M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W)) :=
    (hK.diff hWo).image_of_continuousOn ((hCont g M).mono fun p hp => hKs p hp.1)
  have hp0 : biconeValue M τ z₀ ∉ (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      biconeScaled M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W) := by
    rintro ⟨p, ⟨hpK, hpW⟩, hfp⟩
    exact hpW (hcc p (hKs p hpK) hfp ε hε)
  refine ⟨O ∩ _, Filter.inter_mem hO (himg.isClosed.isOpen_compl.mem_nhds hp0), ?_⟩
  rintro τ' z s r hτ' ⟨hxO, hxW⟩
  obtain ⟨p, hpK, hfp⟩ := hKO τ' z s r hτ' hxO
  have hpW : p ∈ W := by
    by_contra h
    exact hxW ⟨p, ⟨hpK, h⟩, hfp⟩
  obtain ⟨τ'', z', s', r', h₁, h₂, h₃⟩ := Filter.Eventually.self_of_nhds hpW (hKs p hpK)
  exact ⟨τ'', z', s', r', h₁, h₂.trans hfp, h₃⟩

end AbcNumberFields.ThetaHeights
