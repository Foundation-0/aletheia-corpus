import AbcConjecture.NumberFields.CurveHeightBound.Main
import AbcConjecture.NumberFields.PlaneModel.Statements
import AbcConjecture.NumberFields.AllDegrees.BalancedDenominator

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Polynomial Module AbcFoundations AbcNumberFields.D UniformInequality
open AbcFoundations.JetTheory (Kb)

def dataHeight {F : Type} [Field F] [NumberField F] (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F) : ℝ :=
  hG G + AbcVojtaHyperbolicity.ht α + AbcVojtaHyperbolicity.ht β + hP lam

def CurvePolylogAt (a N B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F), Data a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 → AbcVojtaHyperbolicity.ht t ≤ B * dataHeight G α β lam + threshold B F

def CurvePolylogWith (B : ℕ → ℕ → ℕ) : Prop := ∀ a N, CurvePolylogAt a N (B a N)

def PlanePolylogWith (B : ℕ → ℕ) : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.Qb) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel.High (MvPolynomial.map i G) → (∀ m, AbcVojtaHyperbolicity.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcVojtaHyperbolicity.ht (P j) ≤ B δ * H + threshold (B δ) K

section Integral
variable {F : Type} [Field F] [NumberField F] (a N : ℕ) (Λ : ℝ) (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
structure IntegralForm : Prop where
  nonneg : 0 ≤ Λ
  form : IsMonicWeightedForm a N G
  size : ∀ i m, lh ((G.coeff i).coeff m) ≤ Λ
  lead : MvPolynomial.eval ![0, 1] (res (toFieldPoly G) (derivative (toFieldPoly G))) ≠ 0
structure IntegralData (α β : 𝓞 F) (lam : MvPolynomial (Fin 2) (𝓞 F)) : Prop extends IntegralForm a N Λ G where
  data : Data a N (toFieldPoly G) (α : F) (β : F) (lam.map (algebraMap (𝓞 F) F))
  small : lh α ≤ Λ ∧ lh β ≤ Λ ∧ ∀ m, lh (lam.coeff m) ≤ Λ
structure IntegralPoint (h : ℝ) (m₀ : 𝓞 F) (z : Fin 5 → 𝓞 F) : Prop where
  rel : ∀ i, (rho G m₀ i).totalDegree ≤ kP a N ∧ (∀ m, lh ((rho G m₀ i).coeff m) ≤ Λ) ∧
    MvPolynomial.eval z (rho G m₀ i) = 0
  slow : lh m₀ ≤ Λ
  size : ∀ l, lh (z l) ≤ wt a l * (h + Λ)
  norm : h - Λ ≤ logNorm (z 0)
  ne : m₀ ≠ 0 ∧ z 0 ≠ 0
  off : MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (res (toFieldPoly G) (derivative (toFieldPoly G))) ≠ 0
end Integral

def CurveModel (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F) (Λ : ℝ), Data a N G α β lam →
    Λ = c a N * (dataHeight G α β lam + fieldError F) → ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    AbcVojtaHyperbolicity.ht t ≤ Λ ∨ ∃ (G' : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α' β' : 𝓞 F) (lam' : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      IntegralData a N Λ G' α' β' lam' ∧
      MvPolynomial.eval ![1, t'] (res (toFieldPoly G') (derivative (toFieldPoly G'))) ≠ 0 ∧
      (toFieldPoly G').eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧ AbcVojtaHyperbolicity.ht t ≤ AbcVojtaHyperbolicity.ht t' + Λ ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def CurvePoint (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s t : F) (Λ : ℝ), 1 ≤ a → 2 ≤ N →
    IntegralForm a N Λ G → MvPolynomial.eval ![1, t] (res (toFieldPoly G) (derivative (toFieldPoly G))) ≠ 0 →
    (toFieldPoly G).eval₂ (MvPolynomial.eval ![1, t]) s = 0 → (∀ w : InfinitePlace F, w t ≤ 2) →
    ∃ m₀ z, IntegralPoint a N (c a N * (Λ + fieldError F)) G (AbcVojtaHyperbolicity.ht t) m₀ z

def RankMinor : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l → (∀ i j, lh (A i j) ≤ l) →
    ∃ E : 𝓞 F, E ≠ 0 ∧ lh E ≤ (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 → (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def SurvivesReduction (c : ℕ → ℕ → ℕ)
    (Q : ℕ → ℕ → ∀ (p : ℕ) [Fact p.Prime], (BinaryFormRing (Kb p))[X] → Kb p → Kb p → BinaryFormRing (Kb p) → Prop) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α β : 𝓞 F)
    (lam : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), IntegralData a N Λ G α β lam →
    ∃ E : 𝓞 F, E ≠ 0 ∧ lh E ≤ c a N * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* Witt p), IsUnit (σ E) → kP a N < p →
      Q a N p (reduceAt σ G) (wittReduction (σ α)) (wittReduction (σ β)) (lam.map (wittReduction.comp σ))

def IrreducibleSurvives (c : ℕ → ℕ → ℕ) : Prop := SurvivesReduction c fun _ _ _ _ G _ _ _ => Irreducible G
def DivisorBoundSurvives (c : ℕ → ℕ → ℕ) : Prop := SurvivesReduction c fun a N _ _ G α β lam =>
  ∀ h, h ∣ res G (derivative G) → h ∣ res G (fD G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)
def DataSurvive (c : ℕ → ℕ → ℕ) : Prop := SurvivesReduction c fun a N _ _ G α β lam => IrreducibleCurveData a N G α β lam

def PointSurvives (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ h : ℝ) (m₀ : 𝓞 F)
    (z : Fin 5 → 𝓞 F), IntegralForm a N Λ G → IntegralPoint a N Λ G h m₀ z →
    ∃ E : 𝓞 F, E ≠ 0 ∧ lh E ≤ c a N * (1 + Λ) + 2 * (a * N ^ 2 + 1) * (h + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* Witt p), IsUnit (σ E) → IsMonicWeightedForm a N (G.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (res (reduceAt σ G) (derivative (reduceAt σ G))) ≠ 0 ∧
        MvPolynomial.eval ![wittReduction (σ (z 0)), wittReduction (σ (z 2))] (res (reduceAt σ G) (derivative (reduceAt σ G))) ≠ 0 ∧
        wittReduction (σ (z 0)) ≠ 0 ∧ wittReduction (σ m₀) ≠ 0

def PlaneModelExists : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.Qb) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel.High (MvPolynomial.map i G) → (∀ m, AbcVojtaHyperbolicity.ht (G.coeff m) ≤ H) →
    ∃ (M : PlaneModel.Model K δ ((δ + 2) ^ 16 * (H + fieldError K))) (Ω : Type) (_ : Field Ω) (_ : Algebra PlaneModel.Qb Ω)
      (C : PlaneModel.Curve Ω) (y : Ω) (g : ℕ), M.Generic i C y ∧ C.SimplePoles ∧ 2 ≤ g ∧ PlaneModel.Genus Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcVojtaHyperbolicity.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, PlaneModel.value (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcVojtaHyperbolicity.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + AbcVojtaHyperbolicity.ht t₀)

def PlaneDataExist : Prop :=
  ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.Qb) (G : MvPolynomial (Fin 2) K) (H : ℝ),
    G.totalDegree ≤ δ → PlaneModel.High (MvPolynomial.map i G) → (∀ m, AbcVojtaHyperbolicity.ht (G.coeff m) ≤ H) →
    ∃ N ≤ δ, ∃ (G' : (BinaryFormRing K)[X]) (α β : K) (lam : BinaryFormRing K), Data (28 * δ ^ 9) N G' α β lam ∧
      dataHeight G' α β lam ≤ (δ + 2) ^ 210 * (H + fieldError K) ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcVojtaHyperbolicity.ht (P j) ≤ (δ + 2) ^ 210 * (H + fieldError K) ∨
        ∃ s t : K, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧ AbcVojtaHyperbolicity.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1 + AbcVojtaHyperbolicity.ht t)
end AbcNumberFields.DegreeFree

namespace AbcNumberFields.DegreeFree
open AbcNumberFields.D
def curveBound (cm cq cd cp : ℕ → ℕ → ℕ) (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  8 * kP a N * (cm a N + 1) * (cq a N + 1) * (cd a N + cp a N + 1) * (B (kP a N) + 1)
def planeBound (B : ℕ → ℕ → ℕ) (δ : ℕ) : ℕ := 4 * (δ + 2) ^ 216 * (∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N + 1)

def DataSurviveOf : Prop := ∀ ci cg, IrreducibleSurvives ci → DivisorBoundSurvives cg → DataSurvive fun a N => ci a N + cg a N
def CurvePolylogOf : Prop := ∀ cm cq cd cp B, ThresholdLaws → CurveModel cm → CurvePoint cq → DataSurvive cd →
  PointSurvives cp → AlgOne → CalcOneWith B → CurvePolylogWith (curveBound cm cq cd cp B)
def CurveAllDegreesOf : Prop := ∀ B, ThresholdLe → CurvePolylogWith B →
  CurveBoundAt fun a N _ => 9 * B a N * (B a N).factorial
def PlaneDataExistOf : Prop := PlaneModelExists → PlaneModel.Uniformiser → PlaneModel.GoodFunction →
  PlaneModel.CharacteristicForm → PlaneModel.Denominator → PlaneModel.DataOf → PlaneDataExist
def PlanePolylogOf : Prop := ∀ B, ThresholdLaws → PlaneDataExist → CurvePolylogWith B → PlanePolylogWith (planeBound B)
end AbcNumberFields.DegreeFree
