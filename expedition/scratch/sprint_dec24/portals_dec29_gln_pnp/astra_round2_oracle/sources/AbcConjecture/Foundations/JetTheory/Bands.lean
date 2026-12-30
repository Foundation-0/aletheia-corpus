module

public import AbcConjecture.Foundations.JetTheory.Bands.Saturation
public import AbcConjecture.Foundations.JetTheory.Bands.Enlargement

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
theorem exists_bands [IsAlgClosed K] (hM : M.mass = 1) (X : Member a) : Nonempty (BandSystem X) := by
  obtain ⟨O', d, X', h, ⟨B⟩⟩ := exists_degeneration_bandSystem ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := BandedDegeneration.exists_ext_nonempty_pSystem ⟨⟨⟨M, a, hM⟩, O', d⟩, X, X', h, B⟩
  obtain ⟨B'⟩ := P.bands T.src.one
  exact B'.descend hM E.i X

end AbcFoundations.JetTheory
