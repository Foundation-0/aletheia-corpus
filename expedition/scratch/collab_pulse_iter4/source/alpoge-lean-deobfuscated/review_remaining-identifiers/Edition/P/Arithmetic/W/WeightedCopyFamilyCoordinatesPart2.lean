/- Reading edition
Sets up the coordinate index types, integer polynomial equations and evaluation point for
a weighted copy family over k+1 roots, plus a logarithmic norm sum over finite places
where some main coordinate is not a unit.
-/

module
public import P.Arithmetic.E.ExplicitSplitPointCountingReductionPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2.WeightedCopyFamily

open MvPolynomial NumberField ArithmeticCore.ReciprocalDifferenceHeights

abbrev MainCoordIdx (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := T ⊕ Fin n

abbrev AuxCoordIdx (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := {b : Fin (k + 1) // b ∉ T} ⊕ (Fin n × Fin (k + 2))

abbrev CoverCoordIdx (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := MainCoordIdx k n T ⊕ AuxCoordIdx k n T

def rootVarIdx {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (b : Fin (k + 1)) : CoverCoordIdx k n T :=
  if h : b ∈ T then .inl (.inl ⟨b, h⟩) else .inr (.inl ⟨b, h⟩)

def extendedRootVar {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) : MvPolynomial (CoverCoordIdx k n T) ℤ :=
  Fin.cases 0 (fun j => X (rootVarIdx n T j)) a

def coverEquations {k n : ℕ} (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ) :
    AuxCoordIdx k n T → MvPolynomial (CoverCoordIdx k n T) ℤ
  | .inl b => rename (rootVarIdx n T) (E b.1)
  | .inr p => X (.inr (.inr p)) - X (.inl (.inr p.1)) + extendedRootVar n T p.2

def coverPoint {k n : ℕ} {L : Type} [Field L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L) : CoverCoordIdx k n T → L
  | .inl (.inl t) => ρ t
  | .inl (.inr i) => x i
  | .inr (.inl b) => ρ b
  | .inr (.inr p) => x p.1 - prependZero ρ p.2

def weightedCopyIndex {k n : ℕ} (T : Finset (Fin (k + 1))) (a : Fin n → Fin (k + 2)) : MainCoordIdx k n T → CoverCoordIdx k n T
  | .inl t => .inl (.inl t)
  | .inr i => .inr (.inr (i, a i))

open Classical in
def nonUnitPlaceLogNorm {k n : ℕ} {L : Type} [Field L] [NumberField L] {T : Finset (Fin (k + 1))}
    (u : MainCoordIdx k n T → L) (w : FinitePlace L) : ℝ :=
  if ∃ s, w (u s) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

end ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2.WeightedCopyFamily
