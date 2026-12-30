import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.BoundsFromExplicitConstants
import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas

noncomputable section
namespace AbcNumberFields.Extra.AllPoints
open AbcNumberFields.DegreeFree.Vojta

namespace StagesAlgebraBound

theorem le_iterate_six {G : ℕ → ℕ} (hG : AbcNumberFields.V.EffectiveHeightInequalities.Good G) (g : ℕ) : 16 * (g + 4) ^ 4 ≤ G^[6] g := by
  have hb : g + 4 ≤ G^[4] g := hG.add_le_iterate 4 g
  have hp : (g + 4) ^ 4 ≤ G^[5] g := hG.pow_le hb (by omega)
  have hc : 16 ≤ G^[5] g := hG.up (i := 2) ((by norm_num : 16 ≤ 1000).trans (hG.thousand_le g)) (by norm_num)
  exact hG.mul_le hc hp

theorem constant_le (N k a a' κ E g : ℕ) (h : N + k + a + a' + κ + E ≤ g) :
    (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (E + 1) * (N + 1) * (κ + 1) * (a' + 1) ≤ (g + 4) * (g + 4) * (g + 4) * (g + 4) := by
    gcongr <;> omega
  have h2 : g + 4 ≤ (g + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 4) * (g + 4) * (g + 4) * (g + 4) = (g + 4) ^ 4 := by ring
  omega

theorem degree_le (N k a a' κ E Γ g : ℕ) (h : N + k + a + a' + κ + E + Γ ≤ g) :
    16 * (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (g + 4) ^ 3 ≤ (g + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

end StagesAlgebraBound

open StagesAlgebraBound in
theorem stagesAlgebraBound : StagesAlgebraBound := by
  intro h tools G G' hL N n k a a' κ E hn
  refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k,
    hL.le ((constant_le N k a a' κ E _ (by omega)).trans (le_iterate_six hL.1 _)) (by norm_num),
    fun Γ k' hk' => h tools N n k a a' κ E hn Γ k' ?_⟩
  exact (degree_le N k a a' κ E Γ _ (by omega)).trans
    ((hL.le (le_iterate_six hL.1 _) (by norm_num)).trans hk')

end AbcNumberFields.Extra.AllPoints
