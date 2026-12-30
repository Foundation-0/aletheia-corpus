import AbcConjecture.NumberFields.AllDegrees.SingleScale.Laws

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def CurveExists : Prop :=
  ∀ (A : Host) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.Fin' (z v) ∧ HarderNarasimhan.IsIntegerLabel (z v) R) → Nonempty (A.Curve k R H N z)

def CurveHeight : Prop :=
  ∀ (A : Host) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) (s : A.O), (∀ v, s ≠ N v) →
    A.Obj (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * lh s + 2 * (k * R) * fieldLoss A.F +
      curveMargin 2000 k R H) (C.fib s)

def CurveReduction : Prop :=
  ∀ (A : Host) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z),
    ∃ (f : A.FieldPair → ℝ) (g : Nat.Primes → ℝ), A.Below f g ∧
    LogSum g (2 * (k * R) * (∑ v, A.D (z v) + curveMargin 2000 k R H)) ∧ ∀ (P : A.FieldPair) (s : A.O), 2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : Witt P.1))) → dist (A.reduceFiltration₂ P (C.fib s))
        (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => A.reduceFiltration₂ P (z v)) (residuePoint (P.2 s))) ^ 2 ≤
          4 * (k * R) * f P

def CurveGain : Prop :=
  ∀ (A : Host) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) (u : ℕ), 0 < u →
    (∀ v, N v < 0) → A.D (C.fib u) ≤ ∑ v, A.D (z v) +
      Real.log u * (nrm (C.fib u).ctr * (∑ v, nrm (z v).ctr - nrm (C.fib u).ctr)) + (k + 1) * twistedFiberError 2000 k R H

def CurveStep : Prop :=
  ∀ (A : Host) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z), 2 ≤ k → (∀ v, N v < 0) →
    ∃ g : Nat.Primes → ℝ,
    LogSum g (∑ v, A.D (z v) + curveMargin 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.pl q).nu ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.fib 0))
        ((A.pl q).nu ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.fib ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)

def CurveLevel : Prop :=
  ∀ (A : Host) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) (q : Nat.Primes) (s u : A.O)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L →
    ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.lenOff q (u ^ G) ((C.fib 0).step a) ((C.fib s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.fib 0) + curveMargin 2000 k R H

end AbcNumberFields.DegreeFree.Laws
