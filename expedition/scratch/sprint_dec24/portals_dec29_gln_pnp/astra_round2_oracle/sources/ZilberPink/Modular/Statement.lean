import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import ZilberPink.ModularCurves.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular

noncomputable section

def transcendenceDimension {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℕ :=
  (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q)).toNat

def LiesInSpecialDimLe {n : ℕ} (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ZilberPinkModularCurves.IsCMValue c ∧ ∀ x ∈ Y, x i = c) ∨
      ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, ZilberPinkModularCurves.ModRel N (x a) (x i)

def defect {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | LiesInSpecialDimLe (ZilberPinkModularCurves.ComplexZeroSet q) r} : ℕ) : ℤ) - (transcendenceDimension q : ℤ)

def modularJComplex (z : ℂ) : ℂ := if h : 0 < z.im then ZilberPinkModularCurves.modularJ ⟨z, h⟩ else 0

def modularJTuple {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => modularJComplex (z i)

def ZeroSet {n : ℕ} (Gs : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {y | ∀ F ∈ Gs, MvPolynomial.eval y F = 0}

def MemModularRelationSet {n : ℕ} (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (Cm : Finset (Fin n))
    (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin n → ℂ) : Prop :=
  modularJTuple z ∈ ZeroSet Gs ∧ ∀ i : Fin n,
    |(z i).re| ≤ 1 / 2 ∧ 1 ≤ ‖z i‖ ∧ 0 < (z i).im ∧ 0 < (g i).det ∧
      ((g i 0 0 : ℝ) : ℂ) * z (a i) + ((g i 0 1 : ℝ) : ℂ) =
        z i * (((g i 1 0 : ℝ) : ℂ) * z (a i) + ((g i 1 1 : ℝ) : ℂ)) ∧
      (i ∈ Cm → a i = i ∧ g i 1 0 ≠ 0)

def Arc {n : ℕ} (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (Cm : Finset (Fin n))
    (p : Fin n → ℂ) : Prop :=
  ∃ (g : ℂ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ → Fin n → ℂ),
    (∀ (i : Fin n) (r s : Fin 2), AnalyticOnNhd ℂ (fun w => g w i r s) (Metric.ball 0 2)) ∧
    (∀ i : Fin n, AnalyticOnNhd ℂ (fun w => z w i) (Metric.ball 0 2)) ∧
    z 0 = p ∧ (∃ w ∈ Metric.ball (0 : ℂ) 2, z w ≠ z 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 2, modularJTuple (z w) ∈ ZeroSet Gs ∧ ∀ i : Fin n,
      0 < (z w i).im ∧ (g w i).det ≠ 0 ∧
        g w i 0 0 * z w (a i) + g w i 0 1 = z w i * (g w i 1 0 * z w (a i) + g w i 1 1) ∧
        (i ∈ Cm → g w i 1 0 ≠ 0)) ∧
    ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 2, MvPolynomial.eval ![g w i r s, g w i' r' s'] H = 0

def PilaWilkieCount : Prop :=
  ∀ (n : ℕ) (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (Cm : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ Cm → i ∈ Cm) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (Sg : Finset (Fin n → ℂ)),
      (∀ z ∈ Sg, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ MemModularRelationSet Gs a Cm g z) →
      c * T ^ ε < (Sg.card : ℝ) → ∃ p ∈ Sg, Arc Gs a Cm p

def AbcImpliesZilberPinkAtypicalFinite : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ defect q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → defect q < e →
            ∃ q' ∈ Qs, q' ≤ q

def AbcImpliesOptimalSubvarietiesFinite : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
        ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
          defect q < defect q'}.Finite

def AndreOortModularCurves : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ defect q ≤ 0) ∧
          ∀ x ∈ ZilberPinkModularCurves.ComplexZeroSet p, (∀ i : Fin n, ZilberPinkModularCurves.IsCMValue (x i)) → ∃ q ∈ Qs, x ∈ ZilberPinkModularCurves.ComplexZeroSet q

def rk (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (s : Set F) : ℕ∞ :=
  (AlgebraicIndependent.matroid C F).eRk s

def jInvariantOfEisenstein {ι F : Type} [Field F] (Q R : ι → F) (i : ι) : F :=
  1728 * Q i ^ 3 / (Q i ^ 3 - R i ^ 2)

def AxSchanuelModularJ : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      (Fintype.card ι : ℕ∞) + 1 ≤ rk C (Set.range t) + rk C (Set.range (jInvariantOfEisenstein Q R)) ∨
        ∃ i k : ι, i ≠ k ∧ rk C {t i, t k} ≤ 1 ∧ rk C {jInvariantOfEisenstein Q R i, jInvariantOfEisenstein Q R k} ≤ 1

end

end ZilberPinkModular
