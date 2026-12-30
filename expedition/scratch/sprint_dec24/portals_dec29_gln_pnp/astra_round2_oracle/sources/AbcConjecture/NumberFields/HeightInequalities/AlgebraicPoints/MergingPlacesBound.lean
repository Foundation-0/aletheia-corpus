import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.BoundsFromExplicitConstants
import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas

noncomputable section
namespace AbcNumberFields.Extra.AllPoints
open AbcNumberFields.DegreeFree.Vojta

namespace MergeBound

theorem mergeConstant_le (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g : ℕ) (C : ℝ)
    (hcard : Fintype.card ζ + Fintype.card φ + A ≤ g) (hC : C ≤ g) :
    mergeConstant ζ φ A C ≤ 100 * (g + 2) ^ 4 := by
  unfold mergeConstant
  rw [Nat.ceil_le]
  have hs : ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ≤ (g : ℝ) + 2 := by
    have : Fintype.card ζ + Fintype.card φ + 2 ≤ g + 2 := by omega
    exact_mod_cast this
  have hA : (A : ℝ) + 2 ≤ (g : ℝ) + 2 := by
    have : A ≤ g := by omega
    exact_mod_cast Nat.add_le_add_right this 2
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hm : max C 0 + 1 ≤ (g : ℝ) + 2 := by
    have : max C 0 ≤ g := max_le hC hg
    linarith
  have hs₀ : (0 : ℝ) ≤ ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm₀ : (0 : ℝ) ≤ max C 0 + 1 := by have := le_max_right C 0; linarith
  calc 100 * ((A : ℝ) + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)
      ≤ 100 * ((g : ℝ) + 2) * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) := by gcongr
    _ = ((100 * (g + 2) ^ 4 : ℕ) : ℝ) := by push_cast; ring

theorem le_iterate_four {G : ℕ → ℕ} (hG : AbcNumberFields.V.EffectiveHeightInequalities.Good G) (g : ℕ) : 100 * (g + 2) ^ 4 ≤ G^[4] g := by
  have h₂ : 1000 ≤ G^[2] g := hG.thousand_le g
  have hb : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.add_two_le g) (by norm_num)
  have hp : (g + 2) ^ 4 ≤ G^[3] g := hG.pow_le hb (by omega)
  have hc : 100 ≤ G^[3] g := hG.up (i := 2) (by omega) (by norm_num)
  exact hG.mul_le hc hp

end MergeBound

open MergeBound in
theorem mergeBound : MergeBound := by
  intro h den dom com G G' hL ζ φ _ _ A g C hcard hC
  refine ⟨mergeConstant ζ φ A C, ?_, h den dom com ζ φ A C⟩
  exact hL.le ((mergeConstant_le ζ φ A g C hcard hC).trans (le_iterate_four hL.1 g)) (by norm_num)

end AbcNumberFields.Extra.AllPoints
