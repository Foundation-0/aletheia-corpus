module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Reduction
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Congruence
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.OneIndex
public import AbcConjecture.Foundations.WittJets.Definitions.Word
public import AbcConjecture.Foundations.Places.Volume
public import AbcConjecture.Foundations.Places.JoinDegree.Defs
public import AbcConjecture.Foundations.Preliminaries.Filtrations.SublatticeCone
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.OnePrime
public import AbcConjecture.Foundations.Heights.Transfer.LimitCone
public import AbcConjecture.Foundations.Places.Words
public import AbcConjecture.Foundations.Places.Heights
public import AbcConjecture.Foundations.Places.Places
public import AbcConjecture.Foundations.Places.Torsion
public import AbcConjecture.Foundations.HarderNarasimhan.Forms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AbcNumberFields.E.Steps
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets HCone ValLat
open AbcFoundations.Heights.Setup (supp)

def lenAt (A : Arith) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ supp m, Real.log ℓ * WindowLength.windowLengthAtPrime ℓ (φ * m.factorization ℓ) U U'

theorem setup_lenAt_eq {R : Regime} (S : Setup R) (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) :
    S.lenAt m φ U U' = lenAt S.A m φ U U' := rfl

def iotaAt (A : Arith) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.supDef ℓ U U'

def nAt {α : Type} : LatticeWord α → ℕ
  | .atom _ => 1
  | .sup x y => nAt x + nAt y
  | .inf x y => nAt x + nAt y

def sumAt {α : Type} (g : α → ℝ) : LatticeWord α → ℝ
  | .atom a => g a
  | .sup x y => sumAt g x + sumAt g y
  | .inf x y => sumAt g x + sumAt g y

def redDef (A : Arith) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : LatticeWord α → ℝ
  | .atom _ => 0
  | .sup x y => redDef A P f x + redDef A P f y + A.supDef P (x.eval f) (y.eval f)
  | .inf x y => redDef A P f x + redDef A P f y + A.supDef P (x.eval f) (y.eval f)

def E1 : Prop := ∀ (A : Arith) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ lenAt A m φ U U' ∧ lenAt A m φ U U' ≤ Real.log m * φ * rel U U'

def E2 : Prop := ∀ (A : Arith) (m : ℕ) (φ : ℝ) (U U' U'' : A.M.Sub Unit), 0 ≤ φ →
  lenAt A m φ U U'' ≤ lenAt A m φ U U' + lenAt A m φ U' U''

def E3 : Prop := ∀ (A : Arith) (d : Degree A) (m : ℕ) (φ : ℝ) (U U' V : A.M.Sub Unit), 0 ≤ φ → A.Word U → A.Word U' →
  lenAt A m φ (U ⊔ U') V ≤ lenAt A m φ U V + lenAt A m φ U' V + iotaAt A U U' ∧
  lenAt A m φ V (U ⊓ U') ≤ lenAt A m φ V U + lenAt A m φ V U' + iotaAt A U U'

def E3' : Prop := ∀ (A : Arith) (d : Degree A) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ → A.Word U → A.Word U' →
  Real.log m * φ * rel U U' - lenAt A m φ U U' ≤ iotaAt A U U'

def E4 : Prop := ∀ (A : Arith) (d : Degree A) (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ) (U U' : A.M.Sub Unit),
  (∀ f, 0 ≤ φ f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) → A.Word U → A.Word U' →
  ∑ f, (Real.log (m f) * φ f * rel U U' - lenAt A (m f) (φ f) U U') ≤ iotaAt A U U'

def I1 : Prop := ∀ (A : Arith) (d : Degree A) (U U' : A.M.Sub Unit), A.Word U → A.Word U' →
  0 ≤ iotaAt A U U' ∧ iotaAt A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')

def W1 : Prop := ∀ (A : Arith) (d : Degree A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : LatticeWord α),
  x.All (fun a => A.Word (f a) ∧ -D ≤ d.deg (f a)) → A.Word (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤ nAt x * (D + 4)

def MarkovOverPrimes : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) → Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η

def MarkovFinitePrimeSum : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η

def R1 : Prop := ∀ (A : Arith) (d : Degree A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.Word U → A.Word U' →
  d1 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.supDef P U U' ∧
  d1 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.supDef P U U'

def R2 : Prop := ∀ (A : Arith) (d : Degree A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : LatticeWord α), x.All (fun a => A.Word (f a)) →
  d1 (A.red P (x.eval f)) (x.eval V) ≤ sumAt (fun a => d1 (A.red P (f a)) (V a)) x + redDef A P f x

def M2 : Prop := ∀ (A : Arith) (d : Degree A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : LatticeWord α),
  x.All (fun a => A.Word (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ nAt x * (4 + nAt x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → redDef A P f x ≤ nAt x * η

end AbcNumberFields.E.Steps
