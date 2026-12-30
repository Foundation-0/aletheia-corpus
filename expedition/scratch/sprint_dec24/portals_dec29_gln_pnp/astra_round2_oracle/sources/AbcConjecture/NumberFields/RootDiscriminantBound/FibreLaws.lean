import AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeCalculusStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)

def degreeLoss (F : Type) [Field F] [NumberField F] : ℝ := 100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def fibAt {A : Host} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) (s : A.O) (Q : ℕ) : A.M.F :=
  C.E.fib ((s : A.F), (Q : A.F))

structure SharpLaws (A : Host) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.Curve k R H N z) (s : A.O) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.Fin' (fibAt C s Q) ∧ HarderNarasimhan.IsIntegerLabel (fibAt C s Q) (k * R)
  gain : ∀ {k R H N z} (C : A.Curve k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.O) (y : A.M.F), A.Fin' y → HarderNarasimhan.IsIntegerLabel y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.O) ^ m) → 2 * house (s : A.F) ≤ ((q : ℕ) : ℝ) ^ m →
    A.TwistedHeight q ((A.pl q).nu y) (fibAt C s (q ^ m)) ≤ ∑ v, A.TwistedHeight q ((A.pl q).nu y) (z v) +
      m * Real.log (q : ℕ) * (nrm (fibAt C s (q ^ m)).ctr * (∑ v, nrm (z v).ctr - nrm (fibAt C s (q ^ m)).ctr)) +
      (k + 1) * twistedFiberError c k R H + (k * R : ℝ) ^ 2 * degreeLoss A.F
  red : ∀ {k R H N z} (C : A.Curve k R H N z), ∃ (f : A.FieldPair → ℝ) (g : Nat.Primes → ℝ), A.Below f g ∧
    LogSum g (2 * (k * R) * (∑ v, A.D (z v) + curveMargin c k R H)) ∧ ∀ (P : A.FieldPair) (s : A.O) (Q : ℕ) (σ : Witt P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : Witt P.1) → Q * σ = P.2 s → (∀ v, IsUnit (σ - (N v : Witt P.1))) →
      dist (A.reduceFiltration₂ P (fibAt C s Q))
        (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => A.reduceFiltration₂ P (z v)) (residuePoint σ)) ^ 2 ≤ 4 * (k * R) * f P

def ExistsSharpDegree : Prop := ∀ (A₀ : Arith) (d₀ : Degree A₀) (F : Type) [Field F] [NumberField F], FrobeniusLaw A₀ →
  ∃ (B : ArithOver A₀ F) (dg : DegreeOver d₀ B), SharpLaws ⟨F, A₀, d₀, B, dg⟩ 2000

end AbcNumberFields.DegreeFree.Layer.Bounded
