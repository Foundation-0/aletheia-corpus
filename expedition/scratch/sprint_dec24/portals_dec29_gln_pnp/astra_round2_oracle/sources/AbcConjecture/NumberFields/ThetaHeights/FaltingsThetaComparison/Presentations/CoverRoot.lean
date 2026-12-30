module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Rationality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

def CoverContinuousRootRational : Prop :=
  ∀ (d : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℂ)) (D : MvPolynomial (Fin d) ℂ),
    F.Monic → Irreducible F → D ≠ 0 →
    (∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable) →
    ∀ (Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ))) (v : (Fin d → ℂ) × ℂ → ℂ), Q.Monic →
      (∀ p : (Fin d → ℂ) × ℂ, eval p.1 D ≠ 0 → evalPair F p.1 p.2 = 0 →
        (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0) →
      ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ evalPair F p.1 p.2 = 0} →
      ∃ (B : MvPolynomial (Fin d) ℂ) (A : Polynomial (MvPolynomial (Fin d) ℂ)), B ≠ 0 ∧
        ∀ p : (Fin d → ℂ) × ℂ, eval p.1 D ≠ 0 → evalPair F p.1 p.2 = 0 →
          eval p.1 B * v p = evalPair A p.1 p.2

def BaseContinuousRootPolynomial : Prop :=
  ∀ (d : ℕ) (D : MvPolynomial (Fin d) ℂ) (Q : Polynomial (MvPolynomial (Fin d) ℂ))
    (f : (Fin d → ℂ) → ℂ), D ≠ 0 → Q.Monic →
    (∀ s : Fin d → ℂ, eval s D ≠ 0 → (Q.map (MvPolynomial.eval s)).eval (f s) = 0) →
    ContinuousOn f {s : Fin d → ℂ | eval s D ≠ 0} →
      ∃ c : MvPolynomial (Fin d) ℂ, ∀ s : Fin d → ℂ, eval s D ≠ 0 → f s = eval s c

def CoverContinuousRootRationalOf : Prop :=
  BaseContinuousRootPolynomial → CoverContinuousRootRational

def ContinuousRootRationalOf : Prop :=
  CoverContinuousRootRational → ContinuousRootRational

end AbcNumberFields.ThetaHeights
