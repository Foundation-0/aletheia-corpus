import AbcConjecture.NumberFields.AllDegrees.SingleScale.Laws

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def TwistInvariant : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (g : GG) (n : A.X q), (∀ T, A.Word T → A.Phi q (g • n) (A.mvS g T) = A.Phi q n T) ∧
    ∀ y, A.Fin' y → A.TwistedHeight q (g • n) (g • y) = A.TwistedHeight q n y

def TwistLipschitz : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (n n' : A.X q), (A.pl q).vol n = 0 → (A.pl q).vol n' = 0 →
    (∀ T, |A.Phi q n T - A.Phi q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.TwistedHeight q n y - A.TwistedHeight q n' y| ≤ Real.log q * (nrm y.ctr * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.bAt q S n - A.B.bAt q T n| ≤ √(ValLat.d1 S T) * dist n Chain.o

def TwistIndicator : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.pl q).vol n = 0 →
    A.TwistedHeight q n (x • Fil.ind T) = -(x * A.Phi q n T)

def TwistBoxLaw : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.pl q).vol n = 0 → 1 ≤ R → A.Fin' y →
    A.Fin' z → HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
    A.TwistedHeight q n (y ⊞₂ z) ≤ A.TwistedHeight q n y + A.TwistedHeight q n z + 2000 * R * Real.log (2 * R)

def TwistSupermodular : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.Word S → A.Word T → 0 ≤ A.B.iotaOff q S T ∧
    A.Phi q n S + A.Phi q n T + A.B.iotaOff q S T ≤ A.Phi q n (S ⊔ T) + A.Phi q n (S ⊓ T) + 4

def TwistWindow : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.pl q).vol n = 0 → A.Fin' y →
    HarderNarasimhan.IsIntegerLabel y R → 0 < L → A.Obj (R + L) (A.D y) (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) ∧
    nrm (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).ctr ≤ nrm y.ctr ∧
    (∀ P, A.reduceFiltration₂ P (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) = Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) (A.reduceFiltration₂ P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.TwistedHeight q n (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) - A.TwistedHeight q n y ≤ L * A.Phi q n (y.step l)

def TwistRay : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (x Θ T : A.M.F), (A.pl q).b T ((A.pl q).nu x) + ip T.ctr Θ.ctr -
    nrm T.ctr * √(2 * A.B.crossDefect q Θ x) ≤ (A.pl q).b T ((A.pl q).nu (x ⊞₂ Θ))

def TwistCrossDefect : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.Fin' w → A.Fin' Θ → HarderNarasimhan.IsIntegerLabel w R →
    HarderNarasimhan.IsIntegerLabel Θ R → 0 < N →
    A.B.crossDefect q (m • Θ) (m • w) ≤ m * (A.B.col q ((N : ℝ≥0) • w) Θ + m * nrm Θ.ctr ^ 2 / (2 * N))

end AbcNumberFields.DegreeFree.Laws
