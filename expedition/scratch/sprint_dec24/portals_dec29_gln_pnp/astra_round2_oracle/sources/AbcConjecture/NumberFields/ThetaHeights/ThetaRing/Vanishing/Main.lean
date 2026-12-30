module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Vanishing.MaximumPrinciple
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Vanishing.AlmostMaximalTranslate
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Coefficients.Product
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Series.Moment
public import AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private theorem isThetaSeries_isFormOfDegree_of_mem_formSpan {M d : ℕ} (hM : 0 < M) {G : BaseRing g}
    (hG : G ∈ formSpan g M d) : IsThetaSeries ⊤ M G ∧ IsFormOfDegree d G := by
  induction hG using Submodule.span_induction with
  | mem F hF =>
    exact ⟨(isThetaSeries_of_mem_momentAlgebra hM (modularRing_le_momentAlgebra g M hF.1)).mono le_top, hF.2⟩
  | zero =>
    exact ⟨by simpa using isThetaSeries_algebraMap (g := g) (L := ⊤) M (Subfield.zero_mem _),
      isFormOfDegree_zero d⟩
  | add F G _ _ hF hG => exact ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  | smul a F _ hF => exact ⟨hF.1.smul (Subfield.mem_top a), hF.2.smul a⟩

private theorem eq_zero_of_vanishing {g M : ℕ} {c C : ℝ} (hL : LevelGood g c M) (hC0 : 0 ≤ C)
    (hC₁ : ∀ (H : BaseRing g) (B e : ℕ) (S : ℝ) (x₀ : baseOpen g), IsThetaSeries ⊤ M H →
      (∀ d m, exponentTrace m < B → seriesCoeff M d m H = 0) → x₀.1 none = 1 →
      SiegelSet c (baseMatrix x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (thetaNull M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : linePoint (fun p => x₀.1 (some p)) s ∈ baseOpen g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (thetaNull M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1))
    (d : ℕ) (F : BaseRing g) (hF : F ∈ formSpan g M d)
    (hvan : ∀ (Γ : ThetaSymmetry g M) (G : BaseRing g), G ∈ formSpan g M d → Γ.pullback G = F →
      ∀ m, (exponentTrace m : ℝ) ≤ C * (d + 1) → seriesCoeff M d m G = 0) : F = 0 := by
  have hsup := nearMax_translate_of_levelGood hL
  have hM0 : 0 < M := hL.pos
  by_contra hF0
  obtain ⟨Γ, G, x₀, S, hG, hΓ, hx1, hS, hG0, hlow, hup⟩ := hsup d F hF hF0
  obtain ⟨hGθ, hGd⟩ := isThetaSeries_isFormOfDegree_of_mem_formSpan hM0 hG
  have hx : 0 ≤ C * ((d : ℝ) + 1) := mul_nonneg hC0 (by positivity)
  have hcoef : ∀ d' m, exponentTrace m < ((⌊C * ((d : ℝ) + 1)⌋₊ + 1 : ℕ) : ℤ) →
      seriesCoeff M d' m G = 0 := by
    intro d' m hm
    rcases eq_or_ne d' d with rfl | hd
    · refine hvan Γ G hG hΓ m ?_
      have hle : exponentTrace m ≤ (⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) := by
        push_cast at hm
        omega
      calc (exponentTrace m : ℝ) ≤ ((⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) : ℝ) := by exact_mod_cast hle
        _ = (⌊C * ((d' : ℝ) + 1)⌋₊ : ℝ) := by push_cast; rfl
        _ ≤ C * ((d' : ℝ) + 1) := Nat.floor_le hx
    · exact seriesCoeff_eq_zero_of_isFormOfDegree hM0 hGθ hGd hd m
  have hB := hC₁ G _ d S x₀ hGθ hcoef hx1 hS hG0 hlow fun s hs => hup _
  have hlt := Nat.lt_floor_add_one (C * ((d : ℝ) + 1))
  push_cast at hB
  linarith

theorem siegel_vanishing_of_levelGood {g M : ℕ} {c : ℝ} (hL : LevelGood g c M) : ∃ C : ℝ,
    ∀ (d : ℕ) (F : BaseRing g), F ∈ formSpan g M d →
      (∀ (Γ : ThetaSymmetry g M) (G : BaseRing g), G ∈ formSpan g M d → Γ.pullback G = F →
        ∀ m, (exponentTrace m : ℝ) ≤ C * (d + 1) → seriesCoeff M d m G = 0) → F = 0 := by
  obtain ⟨C₁, hC₁⟩ := exists_le_of_nearMax_line_of_analyticGood hL.pos_c hL.pos hL.analyticGood
  refine ⟨max C₁ 0, eq_zero_of_vanishing hL (le_max_right _ _) fun H B e S x₀ hH hB hx₀ hS hne hlow hup => ?_⟩
  exact (hC₁ H B e S x₀ hH hB hx₀ hS hne hlow hup).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem siegel_vanishing_slope {g M : ℕ} (hL : LevelGood g (1 / siegelDenom g) M) (d : ℕ) (F : BaseRing g)
    (hF : F ∈ formSpan g M d)
    (h : ∀ (Γ : ThetaSymmetry g M) (G : BaseRing g), G ∈ formSpan g M d → Γ.pullback G = F →
      ∀ m, exponentTrace m ≤ (vanishingSlope g M : ℤ) * (d + 1) → seriesCoeff M d m G = 0) : F = 0 :=
  eq_zero_of_vanishing hL (Nat.cast_nonneg _) (le_vanishingSlope_of_nearMax_line hL.pos hL.analyticGood) d F hF
    fun Γ G hG hΓ m hm => h Γ G hG hΓ m (by exact_mod_cast hm)

theorem siegel_vanishing (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∃ C : ℝ,
    ∀ (d : ℕ) (F : BaseRing g), F ∈ formSpan g M d →
      (∀ (Γ : ThetaSymmetry g M) (G : BaseRing g), G ∈ formSpan g M d → Γ.pullback G = F →
        ∀ m, (exponentTrace m : ℝ) ≤ C * (d + 1) → seriesCoeff M d m G = 0) → F = 0 := by
  obtain ⟨c, M₀, hL⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hM0 h4 => siegel_vanishing_of_levelGood (hL M hM hM0 h4)⟩

end AbcNumberFields.ThetaHeights
