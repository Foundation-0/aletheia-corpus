module

public import AbcConjecture.Foundations.JetTheory.Bands.GroupActions
public import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve
public import AbcConjecture.Foundations.HarderNarasimhan.GradedFiber

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime]
theorem mesh_ne (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
def cell₃ {n n' : M.F} (h : Fil.Opp n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : HarderNarasimhan.Cells M :=
  (exists_cells h (mesh_ne p j) θ (ϱ * p ^ j)).choose
def piece (e : HarderNarasimhan.Cells M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
structure IsMix (e c : HarderNarasimhan.Cells M) (cs : ℤ → HarderNarasimhan.Cells M) : Prop where
  keeps : Fil.Keeps e.z e.z' c.z ∧ Fil.Keeps e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ piece e m = (cs m).z.step t ⊓ piece e m ∧
    c.z'.step t ⊓ piece e m = (cs m).z'.step t ⊓ piece e m
structure Comm₂ (α α' β β' : M.F) : Prop where
  opp₁ : Fil.Opp α α'
  opp₂ : Fil.Opp β β'
  keeps : Fil.Keeps α α' β ∧ Fil.Keeps α α' β'

end AbcFoundations.JetTheory
