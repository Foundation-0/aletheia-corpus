import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import ZilberPink.ModularCurves.Statement
import ZilberPink.Modular.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticPowers

open NumberField MvPolynomial

noncomputable section

def ellipticGaussMap {K σ : Type} [Field K] (F : MvPolynomial (Option σ) ℤ) (x y : Option σ → K) (i : Option σ) : K :=
  y i * aeval x (pderiv i F) / (y none * aeval x (pderiv none F))

def LegendreCurveHypothesis : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (l : k), l ≠ 0 → l ≠ 1 →
    ∀ (σ : Type) [Fintype σ] (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    ∃ (G : MvPolynomial σ ℤ) (A : ℝ) (B : ℕ), G ≠ 0 ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] (x y : Option σ → K),
        (∀ i, y i ^ 2 = x i * (x i - 1) * (x i - algebraMap k K l)) → aeval x F = 0 →
        y none * aeval x (pderiv none F) ≠ 0 → aeval (fun s => x (some s)) G ≠ 0 → ∀ i,
          IsogenyEstimate.hgt (ellipticGaussMap F x y i) ≤ ε * ∑ j, IsogenyEstimate.hgt (x j) +
            A * (IsogenyEstimate.logRootDiscriminant K + (Module.finrank ℚ K : ℝ) ^ B)

structure LegendreCurveWithLattice where
  l : ℂ
  L : PeriodPair
  alg : IsAlgebraic ℚ l
  ne0 : l ≠ 0
  ne1 : l ≠ 1
  g2 : L.g₂ = 4 / 3 * (l ^ 2 - l + 1)
  g3 : L.g₃ = 4 / 27 * ((l + 1) * (l - 2) * (2 * l - 1))

variable (E : LegendreCurveWithLattice)

def legendreX (z : ℂ) : ℂ := E.L.weierstrassP z + (1 + E.l) / 3

def legendreY (z : ℂ) : ℂ := E.L.derivWeierstrassP z / 2

def legendrePoint {n : ℕ} (z : Fin n → ℂ) : Fin (n + n) → ℂ := Fin.append (fun i => legendreX E (z i)) fun i => legendreY E (z i)

def IsRel {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) (α : Fin n → ℂ) : Prop :=
  (∀ i, ∀ w ∈ E.L.lattice, α i * w ∈ E.L.lattice) ∧
    ∀ z : Fin n → ℂ, (∀ i, z i ∉ E.L.lattice) → legendrePoint E z ∈ Y → ∑ i, α i * z i ∈ E.L.lattice

def relRank {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {α : Fin n → ℂ | IsRel E Y α})

def Sub (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, X (Fin.natAdd n i) ^ 2 -
    X (Fin.castAdd n i) * (X (Fin.castAdd n i) - 1) * (X (Fin.castAdd n i) - C E.l) ∈ q

def defect (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : ℤ :=
  (n : ℤ) - (relRank E (ZilberPinkModularCurves.ComplexZeroSet q) : ℤ) - (ZilberPinkModular.transcendenceDimension q : ℤ)

def ZilberPinkAtypicalInEllipticPowers : Prop :=
  LegendreCurveHypothesis → ∀ (E : LegendreCurveWithLattice) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (n + n)) ℂ)),
      (∀ q ∈ Qs, Sub E n q ∧ p ≤ q ∧ defect E n q < e) ∧
        ∀ q, Sub E n q → p ≤ q → defect E n q < e → ∃ q' ∈ Qs, q' ≤ q

def FiniteOptimalInEllipticPowers : Prop :=
  LegendreCurveHypothesis → ∀ (E : LegendreCurveWithLattice) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    {q | Sub E n q ∧ p ≤ q ∧ ∀ q', Sub E n q' → p ≤ q' → q' < q → defect E n q < defect E n q'}.Finite

def LegendreLatticeExists : Prop := ∀ l : ℂ, IsAlgebraic ℚ l → l ≠ 0 → l ≠ 1 → ∃ E : LegendreCurveWithLattice, E.l = l

end

end EllipticPowers
