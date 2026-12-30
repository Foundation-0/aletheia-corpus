import AbcConjecture.NumberFields.CurveHeightBound.FieldStatements
import AbcConjecture.NumberFields.CurveHeightBound.AffineAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def DegBox (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def dTR (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def dZeroR (G u : R[X][X]) : R[X][X] := derivative G * dTR u - dTR G * derivative u

def dehomogeniseOverRing (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

def boxPt (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def monoAt (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def coeffAt (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

def ruppertMap (G u : R[X][X]) : R[X][X] := derivative G * dZeroR G u - u * dZeroR G (derivative G)

def ruppertCols (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def sylvesterCols (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def ruppertMat (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (ruppertCols a N)) R := fun o c =>
  coeffAt (Fin.addCases (motive := fun _ => R[X][X]) (fun cu => ruppertMap G (monoAt (boxPt (N - 1) (a * N) cu)))
    (fun cw => -(G * monoAt (boxPt (2 * N) (2 * a * N) cw))) c) (boxPt (3 * N) (3 * a * N) o)

def sylvesterMat (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (sylvesterCols a N)) R := fun o c =>
  coeffAt (Fin.addCases (motive := fun _ => R[X][X]) (fun cx => monoAt (boxPt (N - 1) (a * N) cx) * G)
    (fun cy => monoAt (boxPt (N - 1) (a * N) cy) * derivative G) c) (boxPt (2 * N) (2 * a * N) o)
end Ring

def RuppertEq {K : Type} [Field K] (G u w : K[X][X]) : Prop :=
  derivative G * dZero G u - u * dZero G (derivative G) = G * w

def IrrBox : Prop :=
  ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
    DegBox N (a * N) (G.map (mapRingHom φ)) →
    ((∀ u w : K[X][X], DegBox (N - 1) (a * N) u → DegBox (2 * N) (2 * a * N) w → RuppertEq (G.map (mapRingHom φ)) u w →
        w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
      ruppertCols a N ≤ ((ruppertMat a N G).map φ).rank + 1) ∧
    (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], DegBox (N - 1) (a * N) u → DegBox (2 * N) (2 * a * N) w →
      RuppertEq (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative (G.map (mapRingHom φ))) →
      ((ruppertMat a N G).map φ).rank + 2 ≤ ruppertCols a N) ∧
    ((∀ x y : K[X][X], DegBox (N - 1) (a * N) x → DegBox (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
      sylvesterCols a N ≤ ((sylvesterMat a N G).map φ).rank) ∧
    (∀ x y : K[X][X], DegBox (N - 1) (a * N) x → DegBox (N - 1) (a * N) y →
      x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ((sylvesterMat a N G).map φ).rank < sylvesterCols a N)

def IrrCharZero : Prop :=
  KernelCharZero → ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
    Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
    (∀ u w : L[X][X], u.natDegree ≤ N - 1 → RuppertEq G u w → w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
    (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0)

def IrrCharP : Prop :=
  WeightOfFactor → ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
    G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p → HasWeightedDegreeLE a (a * N : ℕ) G →
    derivative G ≠ 0 ∧
    ((∃ u w : K[X][X], DegBox (N - 1) (a * N) u ∧ DegBox (2 * N) (2 * a * N) w ∧ RuppertEq G u w ∧
        (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
      (∃ x y : K[X][X], DegBox (N - 1) (a * N) x ∧ DegBox (N - 1) (a * N) y ∧ x * G + y * derivative G = 0 ∧
        (x ≠ 0 ∨ y ≠ 0)))

def irrSizeConst (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

def IrrSize : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ), 0 ≤ Λ →
    IsMonicWeightedForm a N Gi → (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    (∀ i j, Real.log (max 1 (house ((ruppertMat a N (dehomogeniseOverRing Gi) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (irrSizeConst a N)) ∧
    (∀ i j, Real.log (max 1 (house ((sylvesterMat a N (dehomogeniseOverRing Gi) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (irrSizeConst a N))

end AbcNumberFields.D
