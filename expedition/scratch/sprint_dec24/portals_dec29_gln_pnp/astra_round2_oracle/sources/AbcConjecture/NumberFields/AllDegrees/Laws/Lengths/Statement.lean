import AbcConjecture.NumberFields.AllDegrees.Laws.LengthStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.LengthLaws₂
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcNumberFields.DegreeFree.Laws

def BarInf : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.bar ℓ (U ⊓ U') = A.B.bar ℓ U ⊓ A.B.bar ℓ U'

def SupDefSummable : Prop :=
  ∀ (A : Host) (U U' : A.M.Sub Unit), A.Word U → A.Word U' →
    (∀ ℓ : Nat.Primes, (A.pl ℓ).T.rel (A.B.bar ℓ (U ⊔ U')) (A.B.bar ℓ U ⊔ A.B.bar ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.supDef ℓ U U'

def SupDefSumLe : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.Word U → A.Word U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.supDef ℓ U U' ≤ A.B.iotaOff q U U'

def LenModLe : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) (a : A.O) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.lenMod ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ValLat.rel U U'

def LenModSup : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) (a : A.O) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Word U → A.Word U' →
    A.B.lenMod ℓ a (U ⊔ U') V ≤ A.B.lenMod ℓ a U V + A.B.lenMod ℓ a U' V + A.B.supDef ℓ U U'

def LenModInf : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) (a : A.O) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Word U → A.Word U' →
    A.B.lenMod ℓ a V (U ⊓ U') ≤ A.B.lenMod ℓ a V U + A.B.lenMod ℓ a V U' + A.B.supDef ℓ U U'

def LenModLower : Prop :=
  ∀ (A : Host) (ℓ : Nat.Primes) (a : A.O) (U U' : A.M.Sub Unit), a ≠ 0 → A.Word U → A.Word U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ValLat.rel U U' ≤
      A.B.lenMod ℓ a U U' + A.B.supDef ℓ U U'

def LogNormSum : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    logNorm a = ∑ ℓ ∈ Heights.Setup.supp (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    depthOff q a = ∑ ℓ ∈ (Heights.Setup.supp (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def BoundFromParts : Prop := LenModLe → LogNormSum → LengthBound

def IndexFromParts : Prop := LenModSup → LenModInf → LenModLower → LogNormSum → SupDefSumLe → LengthIndex

end AbcNumberFields.DegreeFree.Laws.LengthLaws₂
