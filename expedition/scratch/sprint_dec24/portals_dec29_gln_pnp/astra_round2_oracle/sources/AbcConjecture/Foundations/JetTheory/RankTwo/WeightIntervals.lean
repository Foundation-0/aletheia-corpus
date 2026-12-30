module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Frobenius
public import AbcConjecture.Foundations.JetTheory.RankTwo.Mobius
import AbcConjecture.Foundations.HarderNarasimhan.RankTwoBounds.RealWeights

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory

section R
variable {p : ℕ} [Fact p.Prime]
theorem lineVal_six_eq (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < lineGap (fun _ => a) (NodesZeroTwoThree p) f g) :
    lineVal f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨ lineVal f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) :=
  RankTwoBounds.lineVal_six hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem deltaStar_small_weight (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (deltaStar N ω : ℝ) = N.card * ω - 2 ∧ (0 < deltaStar N ω → phi N ω = id) := by
  have hd := RankTwoBounds.deltaStar_of_le_one N ω h₁ h₂
  refine ⟨hd, fun h => (RankTwoBounds.star_of_id N ω ?_).2⟩
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith), ← hd]
  exact h
theorem deltaStar_small_weight' (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (deltaStar N ω : ℝ) = 4 - 3 * ω ∧ (0 < deltaStar N ω → phi N ω = id) := by
  have hd := RankTwoBounds.deltaStar_of_one_le N ω h3 h₁ h₂
  refine ⟨hd, fun h => (RankTwoBounds.star_of_id N ω ?_).2⟩
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h' : (0 : ℝ) < deltaStar N ω := h
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith
theorem deltaStar_off_windows (h3 : N.card = 3) (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * deltaStar N ω ≤ 3 * ω := by
  have := RankTwoBounds.deltaStar_le_off_windows N ω h3 h
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith
theorem phi_six (hp : 7 ≤ p) (h : 0 < deltaStar (NodesZeroTwoThree p) ω) :
    phi (NodesZeroTwoThree p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      phi (NodesZeroTwoThree p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hfg, hpos, hval⟩ := RankTwoBounds.exists_line_of_pos (NodesZeroTwoThree p) ω h
  exact hval ▸ lineVal_six_eq hp ha hfg hpos
end R

end AbcFoundations.JetTheory
