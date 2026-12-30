import AbcConjecture.NumberFields.TowerBound.Statements
import AbcConjecture.NumberFields.Effective.PolynomialLifts.Statement
import AbcConjecture.NumberFields.Elimination.Bounds

namespace AbcNumberFields.Three
open E UniformInequality Elimination
def lengthBound (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * LiftsP.scaleOrder n)
def machineBound (a k : ℕ) : ℕ := lengthBound a (2 * k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * k ^ 4))
def templateSize (a k : ℕ) : ℕ := (2 * k + 2) ^ (20 * (a + 1) ^ 4)
def localBound (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (templateSize a k) + 1) * templateSize a k
def calcBound : ℕ → ℕ → ℕ := Tower.homogBound (localBound machineBound)
def size (d t : ℕ) : ℕ := integralCoordDegreeBound (kOf Cert.s0 Cert.mOf certificateDegree d t)
def fieldBound (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  aN F.fieldStageConst d t (B (Tower.shape d t) (size d t)) ((B (Tower.shape d t) (size d t) + 1) * size d t)
end AbcNumberFields.Three

noncomputable section
namespace AbcNumberFields.Three
open E UniformInequality AbcFoundations Tower Elimination E.LiftsP

def LevelExists : Prop := ∀ {A : Arith} (d : Degree A), d.HeightLaws 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ scaleOrder n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) →
  100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : Lev d n, Num S (liftOrder n) J t ∧
    Big n (liftOrder n) (liftOrder n * heightOrder n) S.c₀ J t ∧ S.sizes = 𝔖
def LevelOf : Prop := PolyLifts → LevelExists
def MachineOf : Prop := LevelExists → MachineBelow machineBound
def LocalOf : Prop := SpanWith gridBound → ∀ F, MachineBelow F → ShapesBelow CalcQ (Three.localBound F)
def FieldOf : Prop := CertificateWith Cert.s0 Cert.mOf certificateDegree → ∀ B, ShapesBelow Calc B →
  ∀ d t : ℕ, AbcVojtaHyperbolicity.HeightBoundAtDegree d (1 / (t + 1)) (Three.fieldBound B d t)
def TowerBound : Prop := ∀ d t : ℕ, Three.fieldBound Three.calcBound d t < AbcVojtaHyperbolicity.tower 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2) - 1)
def NatTowerOf : Prop := ∀ n A x : ℕ, A < AbcVojtaHyperbolicity.tower 2 x → AbcVojtaHyperbolicity.HeightBoundAtDegree 1 (1 / (n + 1)) A →
  AbcVojtaHyperbolicity.NatAt (1 / (n + 1)) (AbcVojtaHyperbolicity.tower 3 (x + 1) : ℕ)

theorem natAt_three (hS : SpanWith gridBound) (hC : CertificateWith Cert.s0 Cert.mOf certificateDegree) (hL : PolyLifts)
    (h₀ : LevelOf) (h₁ : Three.MachineOf) (h₂ : Three.LocalOf) (h₃ : HomogOf) (h₄ : Three.FieldOf) (h₅ : Three.TowerBound)
    (h₆ : Three.NatTowerOf) (n : ℕ) :
    AbcVojtaHyperbolicity.NatAt (1 / (n + 1)) (AbcVojtaHyperbolicity.tower 3 (5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1) : ℕ) :=
  h₆ n _ _ (h₅ 1 n) (h₄ hC _ (h₃ _ (h₂ hS _ (h₁ (h₀ hL)))) 1 n)

end AbcNumberFields.Three
