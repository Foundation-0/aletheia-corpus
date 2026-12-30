import AbcConjecture.NumberFields.AllDegrees.SingleScale.NumberFieldModel
import AbcConjecture.NumberFields.AllDegrees.ExactJets
import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryPrimeLattice
import AbcConjecture.Foundations.Heights.FiberClasses.Reduction

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)

namespace Host
variable (A : Host)
def Obj (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y R ∧ A.D y ≤ D
def Below (f : A.FieldPair → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.O →+* Witt P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
structure Curve (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.IntegerNodeData₂ k
  gz : ∀ v, E.gz v = FiberClasses.node (N v)
  lab : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  H_eq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
def Curve.fib {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) (s : A.O) : A.M.F :=
  C.E.fib ((s : A.F), 1)
end Host

def LogSum (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
def curveMargin (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))

variable (A : Host) (c : ℝ)
structure BoxLaws : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.Fin' y → A.Fin' z → HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
    LogSum (fun ℓ => A.B.col ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + c * R * Real.log (2 * R)) ∧
    A.Below (fun P => dist (A.reduceFiltration₂ P (y ⊞₂ z)) (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P z) ^ 2) (fun ℓ => 8 * R * A.B.col ℓ y z) ∧
    A.Below (fun P => ip (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P z) - ip y z) (fun ℓ => 4 * R * A.B.col ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.Word U → A.Word U' →
    LogSum (fun ℓ => A.B.supDef ℓ U U') (4 - A.deg U - A.deg U') ∧
    A.deg U + A.deg U' - 4 ≤ A.deg (U ⊔ U') ∧ A.deg U + A.deg U' - 4 ≤ A.deg (U ⊓ U') ∧
    A.Below (fun P => ValLat.d1 (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U')) (fun ℓ => A.B.supDef ℓ U U') ∧
    A.Below (fun P => ValLat.d1 (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U')) (fun ℓ => A.B.supDef ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.Fin' y → HarderNarasimhan.IsIntegerLabel y R → -A.deg (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.Fin' y → HarderNarasimhan.IsIntegerLabel y R → A.Obj R (A.d₀.D y) (A.B.extendFiltration y)

structure TwistLaws : Prop where
  inv : ∀ (q : Nat.Primes) (g : GG) (n : A.X q), (∀ T, A.Word T → A.Phi q (g • n) (A.mvS g T) = A.Phi q n T) ∧
    ∀ y, A.Fin' y → A.TwistedHeight q (g • n) (g • y) = A.TwistedHeight q n y
  lip : ∀ (q : Nat.Primes) (n n' : A.X q), (A.pl q).vol n = 0 → (A.pl q).vol n' = 0 →
    (∀ T, |A.Phi q n T - A.Phi q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.TwistedHeight q n y - A.TwistedHeight q n' y| ≤ Real.log q * (nrm y.ctr * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.bAt q S n - A.B.bAt q T n| ≤ √(ValLat.d1 S T) * dist n Chain.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.pl q).vol n = 0 →
    A.TwistedHeight q n (x • Fil.ind T) = -(x * A.Phi q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.pl q).vol n = 0 → 1 ≤ R → A.Fin' y → A.Fin' z →
    HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R → A.TwistedHeight q n (y ⊞₂ z) ≤ A.TwistedHeight q n y + A.TwistedHeight q n z + c * R * Real.log (2 * R)
  super : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.Word S → A.Word T → 0 ≤ A.B.iotaOff q S T ∧
    A.Phi q n S + A.Phi q n T + A.B.iotaOff q S T ≤ A.Phi q n (S ⊔ T) + A.Phi q n (S ⊓ T) + 4
  window : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.pl q).vol n = 0 → A.Fin' y → HarderNarasimhan.IsIntegerLabel y R →
    0 < L → A.Obj (R + L) (A.D y) (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) ∧
    nrm (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).ctr ≤ nrm y.ctr ∧
    (∀ P, A.reduceFiltration₂ P (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) = Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) (A.reduceFiltration₂ P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.TwistedHeight q n (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) - A.TwistedHeight q n y ≤ L * A.Phi q n (y.step l)
  ray : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.pl q).b T ((A.pl q).nu x) + ip T.ctr Θ.ctr -
    nrm T.ctr * √(2 * A.B.crossDefect q Θ x) ≤ (A.pl q).b T ((A.pl q).nu (x ⊞₂ Θ))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.Fin' w → A.Fin' Θ → HarderNarasimhan.IsIntegerLabel w R → HarderNarasimhan.IsIntegerLabel Θ R →
    0 < N → A.B.crossDefect q (m • Θ) (m • w) ≤ m * (A.B.col q ((N : ℝ≥0) • w) Θ + m * nrm Θ.ctr ^ 2 / (2 * N))

structure LengthLaws : Prop where
  le : ∀ (q : Nat.Primes) (a : A.O) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.lenOff q a U U' ∧ A.B.lenOff q a U U' ≤ logNorm a * ValLat.rel U U'
  tri : ∀ (q : Nat.Primes) (a : A.O) (U U' U'' : A.M.Sub Unit), a ≠ 0 →
    A.B.lenOff q a U U'' ≤ A.B.lenOff q a U U' + A.B.lenOff q a U' U''
  index : ∀ (q : Nat.Primes) (a : A.O) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Word U → A.Word U' →
    A.B.lenOff q a (U ⊔ U') V ≤ A.B.lenOff q a U V + A.B.lenOff q a U' V + A.B.iotaOff q U U' ∧
    A.B.lenOff q a V (U ⊓ U') ≤ A.B.lenOff q a V U + A.B.lenOff q a V U' + A.B.iotaOff q U U' ∧
    depthOff q a * ValLat.rel U U' - A.B.lenOff q a U U' ≤ A.B.iotaOff q U U'

structure CurveLaws : Prop where
  exist : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.Fin' (z v) ∧ HarderNarasimhan.IsIntegerLabel (z v) R) → Nonempty (A.Curve k R H N z)
  height : ∀ {k R H N z} (C : A.Curve k R H N z) (s : A.O), (∀ v, s ≠ N v) → A.Obj (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * lh s + 2 * (k * R) * fieldLoss A.F + curveMargin c k R H) (C.fib s)
  red : ∀ {k R H N z} (C : A.Curve k R H N z), ∃ (f : A.FieldPair → ℝ) (g : Nat.Primes → ℝ), A.Below f g ∧
    LogSum g (2 * (k * R) * (∑ v, A.D (z v) + curveMargin c k R H)) ∧ ∀ (P : A.FieldPair) (s : A.O), 2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : Witt P.1))) → dist (A.reduceFiltration₂ P (C.fib s))
        (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => A.reduceFiltration₂ P (z v)) (residuePoint (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  gain : ∀ {k R H N z} (C : A.Curve k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.fib u) ≤ ∑ v, A.D (z v) +
    Real.log u * (nrm (C.fib u).ctr * (∑ v, nrm (z v).ctr - nrm (C.fib u).ctr)) + (k + 1) * twistedFiberError c k R H
  step : ∀ {k R H N z} (C : A.Curve k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    LogSum g (∑ v, A.D (z v) + curveMargin c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.pl q).nu ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.fib 0)) ((A.pl q).nu ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.fib ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.Curve k R H N z) (q : Nat.Primes) (s u : A.O) (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.lenOff q (u ^ G) ((C.fib 0).step a) ((C.fib s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.fib 0) + curveMargin c k R H

structure Laws : Prop where
  nonneg : 0 ≤ c
  box : BoxLaws A c
  twist : TwistLaws A c
  len : LengthLaws A
  curve : CurveLaws A c

def NumberFieldModelLaws : Prop := ∀ A : Host, Laws A 2000

end AbcNumberFields.DegreeFree.Layer
