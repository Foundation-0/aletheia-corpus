import Mathlib
import AbelianVarieties.IsogenyEstimate.Assembly.AuxiliaryStatements
import AbelianVarieties.IsogenyEstimate.Assembly.RadicalBoundFromPlaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.PlaceAboveOnePrime

open NumberField IsDedekindDomain

noncomputable section

theorem finrank_fieldRange {E L : Type} [Field E] [Field L] [CharZero E] [CharZero L]
    (f : E →+* L) : Module.finrank ℚ f.toRatAlgHom.fieldRange = Module.finrank ℚ E :=
  ((AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq).symm

theorem finrank_Lt_le {E L : Type} [Field E] [Field L] [NumberField E] [CharZero L]
    (ι τ : E →+* L) : Module.finrank ℚ (EmbeddingCompositum₃ ι τ) ≤ Module.finrank ℚ E ^ 2 := by
  have h := IntermediateField.finrank_sup_le ι.toRatAlgHom.fieldRange τ.toRatAlgHom.fieldRange
  rw [finrank_fieldRange, finrank_fieldRange] at h
  unfold EmbeddingCompositum₃
  rw [sq]
  exact h

theorem projectiveSixVector_map {E F : Type} [Field E] [Field F] (φ : E →+* F) (y : Fin 5 → E) :
    (fun i => φ (G.projectiveSixVector y i)) = G.projectiveSixVector (fun i => φ (y i)) := by
  funext i
  fin_cases i <;> simp [G.projectiveSixVector]

theorem projectiveSixVector_ne_zero {E : Type} [Field E] (y : Fin 5 → E) : G.projectiveSixVector y ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [G.projectiveSixVector] at this

theorem tau_bound (hCore : Core.Core) (hHB4 : G.ProjectiveHeightConcatBound) (hEM : G.EvalMap)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (y0 : Fin 5 → E) (hgood : Good y0) (ht : τ (y0 0) ≠ ι (y0 0)) (Kk : ℕ) (hKk : 1024 ≤ Kk)
    (hh : ¬ hgt (y0 0) ≤ (Core.PowerBoundConstant Kk : ℝ)) (hleaf : ¬ Core.Leaf y0 (Core.PowerBoundConstant Kk)) (Bh : ℝ)
    (hB : Height.logHeight (G.projectiveSixVector y0) / (Module.finrank ℚ E : ℝ) ≤ Bh)
    (P : Finset ℕ) (w0 : ℕ → HeightOneSpectrum (𝓞 (EmbeddingCompositum₃ ι τ))) (hinj : Set.InjOn w0 P)
    (hlog : ∀ p ∈ P, Real.log p ≤
      Real.log (Core.finitePlaceAbs (w0 p) (EmbeddingCompositum₃.right ι τ (y0 0) - EmbeddingCompositum₃.left ι τ (y0 0)))⁻¹)
    (hT : ∀ p ∈ P, ∀ k ≤ Core.PowerBoundConstant Kk,
      Core.Taylor (w0 p) (fun i => EmbeddingCompositum₃.left ι τ (y0 i)) (fun i => EmbeddingCompositum₃.right ι τ (y0 i)) k) :
    ∑ p ∈ P, Real.log p ≤
      (Module.finrank ℚ (EmbeddingCompositum₃ ι τ) : ℝ) * (2 * Bh / Kk + (Core.PowerBoundConstant Kk : ℝ)) := by
  classical
  set yF : Fin 5 → EmbeddingCompositum₃ ι τ := fun i => EmbeddingCompositum₃.left ι τ (y0 i) with hyF
  set qF : Fin 5 → EmbeddingCompositum₃ ι τ := fun i => EmbeddingCompositum₃.right ι τ (y0 i) with hqF
  have gy : Good yF := (hEM E (EmbeddingCompositum₃ ι τ) (EmbeddingCompositum₃.left ι τ) y0 0).1.mpr hgood
  have gq : Good qF := (hEM E (EmbeddingCompositum₃ ι τ) (EmbeddingCompositum₃.right ι τ) y0 0).1.mpr hgood
  have ht' : qF 0 - yF 0 ≠ 0 := by
    intro h0
    apply ht
    have := congrArg Subtype.val (sub_eq_zero.mp h0)
    exact this
  have hdF : (0 : ℝ) < Module.finrank ℚ (EmbeddingCompositum₃ ι τ) := by exact_mod_cast Module.finrank_pos
  have hdE : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hK : (0 : ℝ) < Kk := by exact_mod_cast (show (0 : ℕ) < Kk by omega)
  rcases hCore (EmbeddingCompositum₃ ι τ) yF qF gy gq ht' Kk hKk with h1 | h1 | h1
  · exfalso; apply hh
    rwa [show yF 0 = EmbeddingCompositum₃.left ι τ (y0 0) from rfl, IsogenyEstimate.G.absHeightFieldMapInvariant_holds] at h1
  · exfalso; exact hleaf ((hEM E (EmbeddingCompositum₃ ι τ) (EmbeddingCompositum₃.left ι τ) y0 _).2.mp h1)
  · have hS := h1 (P.image w0) (by
      intro w hw k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact hT p hp k hk)
    have hy3 := IsogenyEstimate.G.vectorHeightFieldMapInvariant_holds E (EmbeddingCompositum₃ ι τ) (EmbeddingCompositum₃.left ι τ) (Fin 6) (G.projectiveSixVector y0) (projectiveSixVector_ne_zero y0)
    have hq3 := IsogenyEstimate.G.vectorHeightFieldMapInvariant_holds E (EmbeddingCompositum₃ ι τ) (EmbeddingCompositum₃.right ι τ) (Fin 6) (G.projectiveSixVector y0) (projectiveSixVector_ne_zero y0)
    rw [projectiveSixVector_map] at hy3 hq3
    have h4 := hHB4 (EmbeddingCompositum₃ ι τ) yF qF
    have hv : Height.logHeight (Core.v11 yF qF) / (Module.finrank ℚ (EmbeddingCompositum₃ ι τ) : ℝ) ≤ 2 * Bh := by
      rw [div_le_iff₀ hdF]
      have e1 : Height.logHeight (G.projectiveSixVector yF) =
          Height.logHeight (G.projectiveSixVector y0) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (EmbeddingCompositum₃ ι τ) := by
        rw [← hy3, div_mul_cancel₀ _ hdF.ne']
      have e2 : Height.logHeight (G.projectiveSixVector qF) =
          Height.logHeight (G.projectiveSixVector y0) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (EmbeddingCompositum₃ ι τ) := by
        rw [← hq3, div_mul_cancel₀ _ hdF.ne']
      nlinarith
    have hsum : ∑ p ∈ P, Real.log p ≤ ∑ w ∈ P.image w0, Real.log (Core.finitePlaceAbs w (qF 0 - yF 0))⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum hlog
    rw [← Finset.sum_div] at hS
    rw [div_le_iff₀ hdF] at hS
    have : Height.logHeight (Core.v11 yF qF) / (Module.finrank ℚ (EmbeddingCompositum₃ ι τ) : ℝ) / (Kk : ℝ) ≤
        2 * Bh / Kk := div_le_div_of_nonneg_right hv hK.le
    nlinarith

theorem fiber_sum {Z : Type} [DecidableEq Z] (Ps : Finset ℕ) (g : ℕ → Z) (D : ℕ)
    (hD : (Ps.image g).card ≤ D) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ Ps.image g, ∑ p ∈ Ps with g p = z, Real.log p ≤ B) :
    ∑ p ∈ Ps, Real.log p ≤ D * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Ps.image g) (g := g)
    (fun p hp => Finset.mem_image_of_mem g hp)]
  calc _ ≤ ∑ _z ∈ Ps.image g, B := Finset.sum_le_sum hB
    _ = (Ps.image g).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast hD

section Absw

variable {F : Type} [Field F] [NumberField F]

theorem finitePlaceAbs_add_le (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.finitePlaceAbs w (a + b) ≤ max (Core.finitePlaceAbs w a) (Core.finitePlaceAbs w b) := by
  rw [PlaceBoundDescent.finitePlaceAbs_eq_mk, PlaceBoundDescent.finitePlaceAbs_eq_mk, PlaceBoundDescent.finitePlaceAbs_eq_mk]
  exact FinitePlace.add_le _ _ _

theorem finitePlaceAbs_neg (w : HeightOneSpectrum (𝓞 F)) (a : F) : Core.finitePlaceAbs w (-a) = Core.finitePlaceAbs w a :=
  AbsoluteValue.map_neg _ a

theorem finitePlaceAbs_one_of_close (w : HeightOneSpectrum (𝓞 F)) {a b : F} (hb : Core.finitePlaceAbs w b = 1)
    (hab : Core.finitePlaceAbs w (a - b) < 1) : Core.finitePlaceAbs w a = 1 := by
  have h1 : Core.finitePlaceAbs w a ≤ 1 := by
    have := finitePlaceAbs_add_le w (a - b) b
    rw [sub_add_cancel, hb] at this
    exact this.trans (max_le hab.le le_rfl)
  have h2 : 1 ≤ Core.finitePlaceAbs w a := by
    have := finitePlaceAbs_add_le w (-(a - b)) a
    rw [neg_sub, sub_add_cancel, hb] at this
    have hba : Core.finitePlaceAbs w (b - a) < 1 := by rw [← neg_sub, finitePlaceAbs_neg]; exact hab
    rcases le_max_iff.mp this with h | h
    · exact absurd h (not_le.mpr hba)
    · exact h
  exact le_antisymm h1 h2

end Absw

end

end IsogenyEstimate.F.PlaceAboveOnePrime
