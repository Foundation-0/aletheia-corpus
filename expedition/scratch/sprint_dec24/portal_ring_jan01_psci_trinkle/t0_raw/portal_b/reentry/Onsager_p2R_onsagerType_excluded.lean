/-- **Consequence of Theorem A for the library's class** (compare `isoFld_not_onsagerType`, which
concerns the two-variable series `f(t, y)`): for `y₀ ∈ ℂ` transcendental over `ℚ`, no series of
Onsager type in the single variable `ξ` is equal to `𝓕(ξ, y₀)` or to `𝓑(ξ, y₀)`. -/
theorem p2R_onsagerType_excluded (y₀ : ℂ) (hy : Transcendental ℚ y₀)
    (F : MvPowerSeries (Fin 1) ℂ) (hF : OnsagerType F) :
    p2R_one ℂ F ≠ p2Q_calF ℂ y₀ ∧ p2R_one ℂ F ≠ p2Q_calB ℂ y₀ := by
  have h := p2R_onsagerType_mem_classO F hF
  have hA := p2R_thmA_fixed y₀ hy
  exact ⟨fun h0 ↦ hA.1 (h0 ▸ h), fun h0 ↦ hA.2 (h0 ▸ h)⟩

