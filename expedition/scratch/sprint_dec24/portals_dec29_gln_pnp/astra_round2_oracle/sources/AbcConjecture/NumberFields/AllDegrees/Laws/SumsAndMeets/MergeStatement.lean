import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.SumMeetStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Statement

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.Box
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def colIndex (A : Host) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.B.bar ℓ ((y ⊞₂ z).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.bar ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))

def ColEqSum : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
    A.B.col ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (colIndex A ℓ y z R i).toReal

def ColIndexFinite : Prop :=
  ∀ (A : Host) (y z : A.M.F) (R : ℕ) (i : ℤ), A.Fin' y → A.Fin' z → HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
    (∀ ℓ, colIndex A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (colIndex A ℓ y z R i).toReal

def BoxLawSum : Prop :=
  ∀ (A : Host) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.Fin' y → A.Fin' z → HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
    LogSum (fun ℓ => A.B.col ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R))

def RedBoxStep : Prop :=
  ∀ (A : Host) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.O →+* Witt P)) (i : ℤ), A.Fin' y →
    A.Fin' z → HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
    ∑ τ ∈ s, ValLat.rel ((A.reduceFiltration₂ ⟨P, τ⟩ (y ⊞₂ z)).step (i : ℝ)) ((A.reduceFiltration₂ ⟨P, τ⟩ y ⊞₂ A.reduceFiltration₂ ⟨P, τ⟩ z).step (i : ℝ)) ≤
      A.dim * (colIndex A P y z R i).toReal

def RedBoxL1 : Prop :=
  ∀ (A : Host) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.O →+* Witt P)), A.Fin' y → A.Fin' z →
    HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂Fil.law2 (A.reduceFiltration₂ ⟨P, τ⟩ (y ⊞₂ z)) (A.reduceFiltration₂ ⟨P, τ⟩ y ⊞₂ A.reduceFiltration₂ ⟨P, τ⟩ z) ≤
      A.dim * (2 * A.B.col P y z)

def RedBoxLaw : Prop :=
  ∀ (A : Host) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.Fin' y → A.Fin' z → HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
    A.Below (fun P => dist (A.reduceFiltration₂ P (y ⊞₂ z)) (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P z) ^ 2) (fun ℓ => 8 * R * A.B.col ℓ y z) ∧
    A.Below (fun P => ip (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P z) - ip y z) (fun ℓ => 4 * R * A.B.col ℓ y z)

end AbcNumberFields.DegreeFree.Laws.Box
