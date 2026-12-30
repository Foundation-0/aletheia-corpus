module
public import AbcConjecture.NumberFields.SuperellipticCurves.ExplicitBounds.Statements.Point
public import AbcConjecture.NumberFields.UniformBoundedness.ExplicitConstants.Statements
public import AbcConjecture.NumberFields.Vojta.EffectiveSharp.Statement

@[expose] public section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds

open MvPolynomial

def levelSize (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => levelSize Q j + Q (levelSize Q j) * (Q (levelSize Q j) + 1)

def polyCount (m r : ℕ) : ℕ := (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)

def gridBound (m r : ℕ) : ℕ := polyCount m r * r

def familyIndex (k n s e J : ℕ) : ℕ := (k + 3) * (n + 2) * (J + 1) + (k + 2) * (n + 2) + s + e

def familyConst (G : ℕ → ℕ) (k n s e J : ℕ) : ℕ := G (familyIndex k n s e J) + e

def upperBound (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N k e K : ℕ) : ℕ :=
  let m := pointN N k K + 1
  let J := pointJ N k
  let Q := fun s => G (familyIndex k m s e J)
  B e (pointC N k e K (∑ j ∈ Finset.range (k + 1), familyConst G k m (levelSize Q j) e J)) +
    ∑ j ∈ Finset.range (k + 1), gridBound (k + 1 + m) (Q (levelSize Q j))

noncomputable section

open NumberField Height IsDedekindDomain Real Module AbcNumberFields.CurveCount AbcNumberFields.V.EffectiveHeightInequalities

def BaseLevelWith : Prop :=
  ∀ (Q : ℕ → ℕ) (k : ℕ) (F : Type) [Field F] [CharZero F] (ρ : Fin (k + 1) → F), ρ 0 = 1 →
    ∃ j ≤ k, ∃ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
      (∀ b, Bounded (levelSize Q j) (E b)) ∧ EtaleAt T E ρ ∧
        ∀ H : MvPolynomial T ℤ, Bounded (Q (levelSize Q j)) H → aeval (fun t : T => ρ t) H = 0 → H = 0

def GridWith : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (ρ : Fin (k + 1) → F) (T : Finset (Fin (k + 1))),
    (∀ H : MvPolynomial T ℤ, Bounded r H → aeval (fun t : T => ρ t) H = 0 → H = 0) →
    ∀ Y : Finset F, gridBound (k + 1 + n) r < Y.card → ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧
      ∀ H : MvPolynomial (T ⊕ Fin n) ℤ, Bounded r H → aeval (Sum.elim (fun t : T => ρ t) x) H = 0 → H = 0

def FamilyFrameWith (G : ℕ → ℕ) : Prop :=
  ∀ (k n s e J : ℕ) (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
    Normalised ρ → ∀ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded s (E b)) → EtaleAt T E ρ → ∀ x : Fin n → L, (∀ i, rootPoly ρ (x i) ≠ 0) →
      (∃ H : MvPolynomial (T ⊕ Fin n) ℤ, H ≠ 0 ∧ Bounded (G (familyIndex k n s e J)) H ∧
        aeval (Sum.elim (fun t : T => ρ t) x) H = 0) ∨
      ∑ i, configHeight ρ (x i) ≤ normSum (badSet ρ ∪ ⋃ i, meetSet ρ (x i)) +
        1 / ((J : ℝ) + 1) * (∑ i, logHeight₁ (x i) + moduliHeight ρ) + log |(discr L : ℝ)| +
          familyConst G k n s e J

def FamilyFrameWithOf : Prop := ∀ G : ℕ → ℕ, AbcNumberFields.V.EffSharp.FramesSharpWith G G → FamilyFrameWith G

def UpperOfFamilyWith : Prop :=
  ∀ (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ), FamilyFrameWith G → BaseLevelWith → GridWith → PointBoundWith →
    AbcNumberFields.UniformBound.ExplicitConstants.NorthcottWith B → UpperWith (upperBound G B)

end

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds
