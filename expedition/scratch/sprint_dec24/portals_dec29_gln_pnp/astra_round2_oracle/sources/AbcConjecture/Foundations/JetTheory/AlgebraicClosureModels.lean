module

public import AbcConjecture.Foundations.JetTheory.FlatCone
public import AbcConjecture.Foundations.JetTheory.DenseCore

@[expose] public section

noncomputable section
namespace AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem exists_ne_zero_one (p : ℕ) [Fact p.Prime] : ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure (ZMod p)))
  exact ⟨α, by simpa using hα⟩

end AbcFoundations.JetTheory
