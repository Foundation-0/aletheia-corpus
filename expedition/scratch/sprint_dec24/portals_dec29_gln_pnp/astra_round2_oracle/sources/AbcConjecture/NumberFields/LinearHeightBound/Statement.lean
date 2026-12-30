import AbcConjecture.NumberFields.CurveHeightBound.Statement

noncomputable section
namespace AbcNumberFields.Linear
open NumberField Polynomial D

def CurveAffineAt (a N d : ℕ) (A B : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F), Data a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        AbcVojtaHyperbolicity.ht t ≤ A * (1 + hG G + AbcVojtaHyperbolicity.ht α + AbcVojtaHyperbolicity.ht β + hP lam + Real.log |(discr F : ℝ)|) + B

def CurveWritten : Prop := ∀ a N d : ℕ,
  CurveAffineAt a N d ((15 * a * N * d : ℝ) ^ (10 ^ 13 * d ^ 3)) ((15 * a * N * d : ℝ) ^ (10 ^ 38 * d ^ 3))

def SuperWritten : Prop := ∀ N m d : ℕ, SuperellipticDegree N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcVojtaHyperbolicity.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + hU f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (10 ^ 38 * d ^ 3)

def SmoothWritten : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      AbcVojtaHyperbolicity.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 13 * d ^ 3) * (1 + hP G + Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (2 * 10 ^ 38 * d ^ 3)

end AbcNumberFields.Linear
