module

public import AbcConjecture.Foundations.Heights.Transfer.FinitePlace
public import AbcConjecture.Foundations.Heights.Transfer.RealPlace

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
def place : LimitPlaceIndex → S.LimPlace
  | .fin u => (S.exists_finPlace u).choose
  | .inf u => (S.exists_infPlace u).choose
def pt (u : ℕ → ℕ) : S.Pts → (S.place (.fin u)).B := (S.exists_finPlace u).choose_spec.choose
theorem finLink {u} (h : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) : FinLink u (S.place (.fin u)) (S.pt u) :=
  ((S.exists_finPlace u).choose_spec.choose_spec h).2
theorem infLink {u} (h : (LimitPlaceIndex.inf u).IsAdmissiblePlace R) : InfLink u (S.place (.inf u)) := ((S.exists_infPlace u).choose_spec h).2
theorem laws : ∀ {𝔭 : LimitPlaceIndex}, 𝔭.IsAdmissiblePlace R → (S.place 𝔭).Laws
  | .fin u, h => ((S.exists_finPlace u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.exists_infPlace u).choose_spec h).1
def u₀ (R : Regime) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def realIncrement (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.place (.inf (u₀ R))).auxiliaryFunction₃ y
  ((S.place (.inf (u₀ R))).ν ((R.sz fun i => Real.log (c i / a i)).toNNReal • z))
end Setup

end AbcFoundations.Heights
