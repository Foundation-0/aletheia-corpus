/- Reading edition
Defines pair height as the infimum of admissible disc bounds and combines Weil
comparisons, completeness, and disc estimates to derive a conductor bound.
-/

import P.Curves.P.PairHeightBoundStatements
import P.Curves.P.PresentedFamilyHeights

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open Module NumberField

def discHeight2 : PairFunction2 := fun _ _ _ P => sInf {h | P.DiscLe2 h}

def DiscIsPsi2 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsFamilyHeight γ n discHeight2

def SharpMordellDisc2 (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F),
  finrank ℚ F ≤ s → 2 < 2 * P.C.genus2 + P.degree3 → P.C.genus2 + P.degree3 ≤ s →
    discHeight2 F P ≤ (1 + 1 / (s + 1)) * P.normalizedLogConductor2 + G s

theorem disc_height_family_of_comparisons (weilDiscs : WeilOfDiscs2) (discsOfWeil : DiscsOfWeil2) : DiscIsPsi2 := by
  intro γ n hn hyp Φ
  obtain ⟨c, hc⟩ := weilDiscs γ (n - 1) (by omega) Φ.toPointedFamily2 _ _ _ _ _ Φ.isAmple Φ.pos Φ.presentation
  obtain ⟨c', hc'⟩ := discsOfWeil γ (n - 1) (by omega) Φ.toPointedFamily2 _ _ _ _ _ Φ.isAmple Φ.pos Φ.presentation
  refine ⟨max c c', fun F _ _ P w gen hw => ?_⟩
  have low : w - c ∈ lowerBounds {h | P.DiscLe2 h} := fun h hh => sub_le_iff_le_add.2 (hc F P w gen hw h hh)
  have h₁ : discHeight2 F P ≤ w + c' := csInf_le ⟨_, low⟩ (hc' F P w gen hw)
  have h₂ : w - c ≤ discHeight2 F P := le_csInf ⟨_, hc' F P w gen hw⟩ low
  exact abs_le.2 ⟨by linarith [le_max_left c c'], by linarith [le_max_right c c']⟩

theorem disc_height_bound_of_disc_mordell {G : ℕ → ℕ} (all : Complete2) (weilDiscs : WeilOfDiscs2) (additional_joint_input_proof : DiscMordell2 G) :
    SharpMordellDisc2 G := by
  intro s F _ _ P deg hyp le
  obtain ⟨N, Φ, hΦ⟩ := all _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := weilDiscs _ _ hyp (Φ i).toPointedFamily2 _ _ _ _ _ (Φ i).isAmple (Φ i).pos (Φ i).presentation
  exact csInf_le ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩ (additional_joint_input_proof s F P deg le)

end ArithmeticCore.SmoothCurveData
