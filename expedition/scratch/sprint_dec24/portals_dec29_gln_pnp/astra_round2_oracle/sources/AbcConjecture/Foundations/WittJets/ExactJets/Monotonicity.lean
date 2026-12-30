module
public import AbcConjecture.Foundations.JetTheory.WindowJets
import AbcConjecture.Foundations.WittJets.ExactJets.Monotonicity.Meet
import AbcConjecture.Foundations.WittJets.ExactJets.Monotonicity.InductionStep

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {η l η' l' : ℝ} [W.IsDense]

theorem add_le (h : JetTheory.Par p η l) (h' : JetTheory.Par p η' l') (sub : win η' l' ⊆ win η l) (L : Levels D η l)
    (L' : Levels D η' l') (j : ℕ) : ShiftLe (L'.G j) (L.G j) := by
  induction j with
  | zero =>
    rw [L.zero, L'.zero]
    exact fun _ _ _ => rfl
  | succ j ih => exact Add.le_step h h' (L.good j) (L'.good j) ih sub (L.good (j + 1)) (L.step j) (L'.step j)

end AbcFoundations.WittJets
