import PCurvature.Basic.Operations
import PCurvature.Hull.Statement
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real Module
open scoped PowerSeries

variable {F μ κ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ]

def Close (r : ℝ) (W : ℕ) (y z : ℂ⟦X⟧) : Prop := ∀ k < W, ‖PowerSeries.coeff k y - PowerSeries.coeff k z‖ ≤ r

def Size (d : ℕ) (r : ℝ) (f : ℂ[X]) : Prop := f.natDegree ≤ d ∧ ∀ k, ‖f.coeff k‖ ≤ r

def seriesAt (f : ℂ → ℂ) (a : ℂ) : ℂ⟦X⟧ := .mk fun n => iteratedDeriv n f a / n.factorial

def expansion (Y : ℂ → Matrix μ κ ℂ) (a : ℂ) : Matrix μ κ ℂ⟦X⟧ := .of fun i j => seriesAt (Y · i j) a

def Realises (q : ℂ[X]) (c Y : ℂ → ℂ → Matrix μ μ ℂ) : Prop :=
  ∀ a, q.eval a ≠ 0 → (∀ i j, AnalyticAt ℂ (Y a · i j) a) ∧ IsUnit (Y a a) ∧ ∀ᶠ z in 𝓝 a, ∀ᶠ x in 𝓝 z, Y a x = Y z x * c a z

def SolvesNear (q : ℂ[X]) (A : Matrix μ μ ℂ[X]) (Y : ℂ → Matrix μ κ ℂ) (a : ℂ) : Prop :=
  ∀ᶠ x in 𝓝 a, ∀ i j, q.eval x * deriv (Y · i j) x = (A.map (eval x) * Y x) i j

def Has (S : Sys ℂ μ) (q : ℂ[X]) (c : ℂ → ℂ → Matrix μ μ ℂ) : Prop :=
  q.eval 0 ≠ 0 ∧ ∃ Y, Realises q c Y ∧ ∀ a, q.eval a ≠ 0 → S.q.eval a ≠ 0 ∧ SolvesNear S.q S.A (Y a) a

def conj (e : F →+* ℂ) (τ : F ≃ₐ[ℚ] F) (c : ℂ → ℂ → Matrix μ μ F) (a z : ℂ) : Matrix μ μ ℂ := (c a z).map fun x => e (τ x)

def Rigid (y : μ → ℂ⟦X⟧) : Prop :=
  ∃ (w : ℕ) (C : ℝ), ∀ N ≥ 1, ∀ (h : μ → ℂ[X]) (r : ℝ), 0 ≤ r → (∀ i, (h i).natDegree ≤ N) → Close r (w * N) (∑ i, (h i : ℂ⟦X⟧) * y i) 0 →
    ∀ i k, ‖(h i).coeff k‖ ≤ exp (C * N) * r

def Approximable (e : F →+* ℂ) (q : ℂ[X]) (y : μ → ℂ⟦X⟧) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ w : ℕ in atTop, ∃ a : ℝ, ∀ L : ℝ, ∀ᶠ N : ℕ in atTop, ∃ n ≤ N, (Fintype.card μ - η) * N ≤
    finrank F (Submodule.span F {v : Fin (w * N) → F | Hull.Low (exp (a * N)) v ∧ ∃ h : μ → ℂ[X], (∀ i, (h i).natDegree ≤ (1 + η) * N) ∧
      ∀ k, ‖e (v k) - PowerSeries.coeff k (((q : ℂ⟦X⟧) ^ n)⁻¹ * ∑ i, (h i : ℂ⟦X⟧) * y i)‖ ≤ exp (-L * N)})

def Framed (e : F →+* ℂ) (q : ℂ[X]) (y : μ → ℂ⟦X⟧) : Prop :=
  ∃ d : ℕ, ∀ᶠ w : ℕ in atTop, ∃ a : ℝ, ∀ L : ℝ, ∀ᶠ N : ℕ in atTop, ∃ (v : μ → F⟦X⟧) (H : Matrix μ μ ℂ[X]),
    (∀ i, Hull.Low (exp (a * N)) fun k : ℕ => PowerSeries.coeff k (v i)) ∧
    (∀ i j, Size (d * N) (exp (a * N)) (H i j)) ∧ (∃ k, exp (-a * N) ≤ ‖H.det.coeff k‖) ∧
    ∀ i, Close (exp (-L * N)) (w * N) (PowerSeries.map e (v i)) (((q : ℂ⟦X⟧) ^ N)⁻¹ * ∑ j, (H i j : ℂ⟦X⟧) * y j)

def Galochkin (q : ℂ[X]) (A : Matrix μ μ ℂ[X]) : Prop :=
  q ≠ 0 ∧ (∀ k, IsAlgebraic ℤ (q.coeff k) ∧ ∀ i j, IsAlgebraic ℤ ((A i j).coeff k)) ∧
    ∃ C : ℕ, ∀ n, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ n ∧ ∀ m < n, ∀ i j k, IsIntegral ℤ (D * (higher q A m i j).coeff k / m.factorial)

def defect {R : Type*} [CommRing R] (q : R[X]) (A : Matrix μ μ R[X]) (q' : R[X]) (A' : Matrix μ μ R[X]) (Δ : R[X]) (P : Matrix μ μ R[X]) :
    Matrix μ μ R[X] := (q * q') • (Δ • P.map derivative - derivative Δ • P) + Δ • (q' • (P * A) - q • (A' * P))

def Equivalent (q : ℂ[X]) (A : Matrix μ μ ℂ[X]) (q' : ℂ[X]) (A' : Matrix μ μ ℂ[X]) : Prop :=
  ∃ Δ P, Δ ≠ 0 ∧ P.det ≠ 0 ∧ defect q A q' A' Δ P = 0

def NearlyEquivalent (q : ℂ[X]) (A : Matrix μ μ ℂ[X]) (q' : ℂ[X]) (A' : Matrix μ μ ℂ[X]) : Prop :=
  ∃ C : ℝ, ∀ L : ℝ, ∃ᶠ N : ℕ in atTop, ∃ Δ P, Size N (exp (C * N)) Δ ∧ (∀ i j, Size N (exp (C * N)) (P i j)) ∧
    (∃ k, exp (-C * N) ≤ ‖Δ.coeff k‖) ∧ (∃ k, exp (-C * N) ≤ ‖(det P).coeff k‖) ∧ ∀ i j k, ‖(defect q A q' A' Δ P i j).coeff k‖ ≤ exp (-L * N)

end PCurvatureTheory.Conjugate
