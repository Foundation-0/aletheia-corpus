import AbcConjecture.NumberFields.Effective.Representatives.Defs
import AbcConjecture.Foundations.Heights.FiberClasses.Reduction
import AbcConjecture.Foundations.Heights.GoodPrimes.FiberContact

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Fiber
open AbcFoundations AbcFoundations.Heights HCone

variable {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ]

structure Datum (Z : σ → IVar) (α γ : σ) (y : A.M.F) (ρ k : ℕ) (N : Fin k → ℤ) (H : ℕ) (π' : ℝ) where
  g : Fin k → GG
  one : ∀ v, N v = 0 → g v = 1
  off : ∀ v, Off (mvF (g v) Z) (variableShear Z α γ 1 (N v)) π'
  E : Arith.IntegerNodeData A k
  gz : ∀ v, E.gz v = FiberClasses.node (N v)
  lab : ∀ v, E.z v = g v • y
  range : ∀ v, E.R v = ρ
  H_eq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H

namespace Datum
variable {Z : σ → IVar} {α γ : σ} {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}
variable (F : Datum Z α γ y ρ k N H π')
def fib (s : ℤ × ℤ) : A.M.F := F.E.fib (qq s)
def IsAdmissibleFiberPoint (_F : Datum Z α γ y ρ k N H π') (s : ℤ × ℤ) : Prop := IsCoprime s.1 s.2 ∧ s.2 ≠ 0 ∧ ∀ v, s.1 ≠ N v * s.2
def tot (_F : Datum Z α γ y ρ k N H π') {d : Degree A} {n : ℕ} (S : Lev d n) : ℝ :=
  k * d.D y + S.c₀ * (k * ρ : ℝ) ^ 2 * Real.log (2 * H * (k * ρ))
end Datum
end AbcNumberFields.E.Fiber
