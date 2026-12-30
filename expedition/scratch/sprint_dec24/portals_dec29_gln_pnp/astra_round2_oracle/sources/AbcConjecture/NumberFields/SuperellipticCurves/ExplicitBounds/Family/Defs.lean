module
public import AbcConjecture.NumberFields.SuperellipticCurves.ExplicitBounds.Statements.Family

@[expose] public section

noncomputable section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family

open MvPolynomial NumberField AbcNumberFields.CurveCount

abbrev FreeCoord (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := T ⊕ Fin n

abbrev DependentCoord (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := {b : Fin (k + 1) // b ∉ T} ⊕ (Fin n × Fin (k + 2))

abbrev Coord (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := FreeCoord k n T ⊕ DependentCoord k n T

def baseCoord {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (b : Fin (k + 1)) : Coord k n T :=
  if h : b ∈ T then .inl (.inl ⟨b, h⟩) else .inr (.inl ⟨b, h⟩)

def rootCoord {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) : MvPolynomial (Coord k n T) ℤ :=
  Fin.cases 0 (fun j => X (baseCoord n T j)) a

def systemEq {k n : ℕ} (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ) :
    DependentCoord k n T → MvPolynomial (Coord k n T) ℤ
  | .inl b => rename (baseCoord n T) (E b.1)
  | .inr p => X (.inr (.inr p)) - X (.inl (.inr p.1)) + rootCoord n T p.2

def systemPoint {k n : ℕ} {L : Type} [Field L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L) : Coord k n T → L
  | .inl (.inl t) => ρ t
  | .inl (.inr i) => x i
  | .inr (.inl b) => ρ b
  | .inr (.inr p) => x p.1 - roots ρ p.2

def frameOf {k n : ℕ} (T : Finset (Fin (k + 1))) (a : Fin n → Fin (k + 2)) : FreeCoord k n T → Coord k n T
  | .inl t => .inl (.inl t)
  | .inr i => .inr (.inr (i, a i))

open Classical in
def truncTerm {k n : ℕ} {L : Type} [Field L] [NumberField L] {T : Finset (Fin (k + 1))}
    (u : FreeCoord k n T → L) (w : FinitePlace L) : ℝ :=
  if ∃ s, w (u s) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family
