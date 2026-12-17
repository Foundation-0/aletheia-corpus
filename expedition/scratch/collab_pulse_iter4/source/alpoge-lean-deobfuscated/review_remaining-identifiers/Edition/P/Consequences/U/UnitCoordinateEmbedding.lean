/- Reading edition
Defines an enlarged coordinate system recording c, c⁻¹, 1 − c and (1 − c)⁻¹ beside each
coordinate, with defining equations, lifted chart supports, coefficients, and an explicit
embedding map.
-/

module
public import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.heightBoundTransfer
open MvPolynomial

variable (S : Type) [Fintype S] [DecidableEq S] (r : ℕ)

abbrev ExtendedCoeffIndex : Type := Option (S × Fin 4)

def dim : ℕ := Fintype.card (Fin (r + 1) × ExtendedCoeffIndex S) - 1

def leadingCoefficientSpace : Fin (r + 1) × ExtendedCoeffIndex S ≃ Fin (dim S r + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm

abbrev WittCoeffAgreement (ι : Type) : Type :=
  ((Fin (r + 1) × ExtendedCoeffIndex S) × (Fin (r + 1) × ExtendedCoeffIndex S)) ⊕ (ι × ExtendedCoeffIndex S) ⊕ (Fin (r + 1) × S × Fin 3)

variable {S r}

def Y {R : Type} [CommSemiring R] (p : Fin (r + 1) × ExtendedCoeffIndex S) : MvPolynomial (Fin (dim S r + 1)) R :=
  X (leadingCoefficientSpace S r p)

def valueOrComplementIndex (s : S) (j : Fin 2) : ExtendedCoeffIndex S := some (s, ![0, 2] j)

def den (s : S) (j : Fin 2) : ExtendedCoeffIndex S := some (s, ![1, 3] j)

variable {k : Type} [Field k] {ι : Type}

def inverseComplementRelation (l : Fin (r + 1)) (s : S) (t : Fin 3) : MvPolynomial (Fin (dim S r + 1)) k :=
  ![Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2,
    Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none),
    Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2] t

def eqns (ρ : ι → MvPolynomial (Fin (r + 1)) k) : WittCoeffAgreement S r ι → MvPolynomial (Fin (dim S r + 1)) k
  | .inl (p, q) => Y p * Y q - Y (p.1, q.2) * Y (q.1, p.2)
  | .inr (.inl (i, κ)) => rename (fun m => leadingCoefficientSpace S r (m, κ)) (ρ i)
  | .inr (.inr (l, s, t)) => inverseComplementRelation l s t

variable (S)

def coeffIndexEquiv (g : ℕ) : Fin g ⊕ (S × Fin 2) ≃ Fin (g + Fintype.card (S × Fin 2)) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

variable {S}

def liftedLambda (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (j : Fin (dim S r + 1)) : Finset (Fin (dim S r + 1)) :=
  Finset.univ.filter fun j' =>
    (((leadingCoefficientSpace S r).symm j').1 ∈ Λ ((leadingCoefficientSpace S r).symm j).1 ∧
        ((leadingCoefficientSpace S r).symm j').2 = ((leadingCoefficientSpace S r).symm j).2) ∨
      (((leadingCoefficientSpace S r).symm j).2 ≠ none ∧ ((leadingCoefficientSpace S r).symm j').1 =
          ((leadingCoefficientSpace S r).symm j).1)

def liftedCoeff (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (κ : ExtendedCoeffIndex S)
    (q : Fin (r + 1) × ExtendedCoeffIndex S) : MvPolynomial (Fin (dim S r + 1)) k :=
  if q.2 = κ then Y (b, κ) * rename (fun m => leadingCoefficientSpace S r (m, κ)) (c q.1) else 0

def unitCoordCoeff (M : ℕ) (s : S) (j : Fin 2) (b : Fin (r + 1)) (κ : ExtendedCoeffIndex S) (q : Fin (r + 1) × ExtendedCoeffIndex S) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  if q = (b, none) then -Y (b, κ) ^ (M + 1)
  else if q = (b, valueOrComplementIndex s j) then
    (if κ = none then Y (b, none) ^ M * Y (b, den s j) else Y (b, κ) ^ (M + 1))
  else 0

variable {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def coeff (ω : importedLogForms ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2))) (j j' : Fin (dim S r + 1)) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  match (coeffIndexEquiv S ω.g).symm a with
  | .inl a => liftedCoeff (ω.c a ((leadingCoefficientSpace S r).symm j).1) ((leadingCoefficientSpace S r).symm j).1
      ((leadingCoefficientSpace S r).symm j).2 ((leadingCoefficientSpace S r).symm j')
  | .inr (s, t) => unitCoordCoeff ω.M s t ((leadingCoefficientSpace S r).symm j).1 ((leadingCoefficientSpace
      S r).symm j).2 ((leadingCoefficientSpace S r).symm j')

def extendedCoeffFactor {F : Type} [Field F] (c : S → F) : ExtendedCoeffIndex S → F
  | none => 1
  | some (s, t) => ![c s, (c s)⁻¹, 1 - c s, (1 - c s)⁻¹] t

def extendedCoordinates2 {F : Type} [Field F] (z : Fin (r + 1) → F) (c : S → F) : Fin (dim S r + 1) → F :=
  fun j => z ((leadingCoefficientSpace S r).symm j).1 * extendedCoeffFactor c ((leadingCoefficientSpace S r).symm j).2

end ArithmeticResults.LogCotangent2.heightBoundTransfer
