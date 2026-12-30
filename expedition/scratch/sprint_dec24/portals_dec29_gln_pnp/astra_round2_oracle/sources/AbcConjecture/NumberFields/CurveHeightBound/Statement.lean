import Mathlib
import AbcConjecture.NumberFields.Foundations.Statement

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial

abbrev BinaryFormRing (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

structure Form (a N : ℕ) (G : (BinaryFormRing F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

def res (G H : (BinaryFormRing F)[X]) : BinaryFormRing F := Algebra.norm (BinaryFormRing F) (AdjoinRoot.mk G H)

def dv (i : Fin 2) (G : (BinaryFormRing F)[X]) : (BinaryFormRing F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def fD (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F) : (BinaryFormRing F)[X] :=
  C (MvPolynomial.C α) * dv 0 G + C (MvPolynomial.C β) * dv 1 G + C lam * derivative G

structure Data (a N : ℕ) (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : Form a N G
  dataLamIsHomogeneous : lam.IsHomogeneous (a - 1)
  irr : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : BinaryFormRing F, h ∣ res G (derivative G) → h ∣ res G (fD G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def Smooth (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0

def SuperellipticDegree (N m : ℕ) : Prop := 2 ≤ N ∧ ∃ a : ℕ, 3 ≤ a * (N - 1) ∧ (m = a * N ∨ m + 1 = a * N)

end Defs

section Heights
variable {F : Type} [Field F] [NumberField F]
def hP {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, AbcVojtaHyperbolicity.ht (P.coeff m)
def hG (G : (BinaryFormRing F)[X]) : ℝ := ∑ i ∈ G.support, hP (G.coeff i)
def hU (f : F[X]) : ℝ := ∑ i ∈ f.support, AbcVojtaHyperbolicity.ht (f.coeff i)
end Heights

def CurveAt (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F), Data a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        AbcVojtaHyperbolicity.ht t ≤ A * (1 + hG G + AbcVojtaHyperbolicity.ht α + AbcVojtaHyperbolicity.ht β + hP lam + Real.log |(discr F : ℝ)|)

def CurveBound : Prop := ∀ a N d : ℕ, ∃ A : ℝ, CurveAt a N d A

def CurveBoundAt (A0 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a N d, CurveAt a N d (A0 a N d)

def CurveBoundEff : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ CurveBoundAt A

def SuperAt (N m d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcVojtaHyperbolicity.ht t ≤ A * (1 + hU f + Real.log |(discr F : ℝ)|)

def SuperBound : Prop := ∀ N m d : ℕ, SuperellipticDegree N m → ∃ A : ℝ, SuperAt N m d A

def SuperBoundAt (A0 : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ N m d, SuperellipticDegree N m → SuperAt N m d (A0 N m d)

def SuperBoundEff : Prop :=
  ∃ A : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) ∧ SuperBoundAt A

def SmoothAt (N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth N G → ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 →
      ∀ i j, P i ≠ 0 → AbcVojtaHyperbolicity.ht (P j / P i) ≤ A * (1 + hP G + Real.log |(discr F : ℝ)|)

def SmoothBound : Prop := ∀ N d : ℕ, 4 ≤ N → ∃ A : ℝ, SmoothAt N d A

def SmoothBoundAt (A0 : ℕ → ℕ → ℕ) : Prop := ∀ N d, 4 ≤ N → SmoothAt N d (A0 N d)

def SmoothBoundEff : Prop := ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ SmoothBoundAt A

end AbcNumberFields.D
