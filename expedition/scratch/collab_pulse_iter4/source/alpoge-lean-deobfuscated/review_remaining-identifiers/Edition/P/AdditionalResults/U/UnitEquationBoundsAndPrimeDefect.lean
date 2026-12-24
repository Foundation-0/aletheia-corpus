/- Reading edition
Defines a normalized logarithmic conductor and height bounds for unit equations over
number fields, and the multiplicative defect of torus-avoiding prime ideals, stating
finiteness of minimal defect-dropping primes.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TorusUnlikelyIntersections

open NumberField IsDedekindDomain

noncomputable section

open Classical in
def badPrimeConductor2 (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if ∃ i j : ι, v.valuation K (x i) ≠ v.valuation K (x j) then (Ideal.absNorm v.asIdeal : ℝ) else 1

def normalizedLogConductor3 (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  Real.log (badPrimeConductor2 K x) / (Module.finrank ℚ K : ℝ)

def unitEquationHeightBound2 (A : ℝ) (B : ℕ) (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    {ι : Type} (x : ι → K) : ℝ :=
  A * (normalizedLogConductor3 K x + CyclicIsogenyBounds.normalizedLogDiscriminant K) + A * (Module.finrank ℚ K : ℝ) ^ B * (1 + CyclicIsogenyBounds.normalizedLogDiscriminant K₀)

def RelativeUnitEquationBound : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, (∀ i, x i ≠ 0) →
      ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧ CyclicIsogenyBounds.affineHeight2 (x i / x j) ≤ unitEquationHeightBound2 A B K₀ K x

def AbsoluteUnitEquationBound : Prop :=
  ∀ m : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K : Type) [Field K] [NumberField K] (x : Fin (m + 1) → K),
    (∀ i, x i ≠ 0) → ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧
      CyclicIsogenyBounds.affineHeight2 (x i / x j) ≤ A * (normalizedLogConductor3 K x + CyclicIsogenyBounds.normalizedLogDiscriminant K + (Module.finrank ℚ K : ℝ) ^ B)

def NondegenerateUnitEquationBound : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, ∑ i, x i = 0 →
      (∀ S : Finset (Fin (m + 1)), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, x i ≠ 0) →
        ∀ i j : Fin (m + 1), CyclicIsogenyBounds.affineHeight2 (x i / x j) ≤ unitEquationHeightBound2 A B K₀ K x

def NondegenerateImpliesRelativeBound : Prop := NondegenerateUnitEquationBound → RelativeUnitEquationBound

def AbsoluteImpliesRelativeBound : Prop := AbsoluteUnitEquationBound → RelativeUnitEquationBound

def laurentMonomial {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : F := ∏ i, x i ^ a i

def DiagonalTorsion {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, MvPolynomial.X i ∉ q

def torusZeroLocus2 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ ModularUnlikelyIntersections.complexZeroLocus q ∧ ∀ i, x i ≠ 0}

def relationRankOfSet {n : ℕ} (Y : Set (Fin n → ℂ)) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {a : Fin n → ℤ | ∀ x ∈ Y, laurentMonomial a x = 1})

def sectionMassDefect {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  (n : ℤ) - (relationRankOfSet (torusZeroLocus2 q) : ℤ) - (ModularFiniteness.quotientTranscendenceDegree q : ℤ)

def FiniteRelationWitnesses : Prop :=
  RelativeUnitEquationBound → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), DiagonalTorsion p →
    ∃ S : Finset (Fin n → ℤ), (∀ a ∈ S, a ≠ 0) ∧
      ∀ (Λ : Submodule ℤ (Fin n → ℤ)) (q : Ideal (MvPolynomial (Fin n) ℂ)), DiagonalTorsion q → p ≤ q →
        (∀ a ∈ Λ, ∀ x ∈ torusZeroLocus2 q, laurentMonomial a x = 1) →
        ModularFiniteness.quotientTranscendenceDegree p < ModularFiniteness.quotientTranscendenceDegree q + Module.finrank ℤ Λ →
          ∃ a ∈ S, ∀ x ∈ torusZeroLocus2 q, laurentMonomial a x = 1

def FiniteCoverBelowDefect : Prop :=
  RelativeUnitEquationBound → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), DiagonalTorsion p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, DiagonalTorsion q ∧ p ≤ q ∧ sectionMassDefect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), DiagonalTorsion q → p ≤ q → sectionMassDefect q < e → ∃ q' ∈ Qs, q' ≤ q

def OptimalSubgroupDescent : Prop :=
  RelativeUnitEquationBound → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), DiagonalTorsion p →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | DiagonalTorsion q ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), DiagonalTorsion q' → p ≤ q' → q' < q →
        sectionMassDefect q < sectionMassDefect q'}.Finite

theorem bot_isTorusPrime (n : ℕ) : DiagonalTorsion (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) :=
  ⟨Ideal.isPrime_bot, fun i h => MvPolynomial.X_ne_zero i (Ideal.mem_bot.1 h)⟩

theorem monomial_add2 {F : Type} [Field F] {n : ℕ} (a b : Fin n → ℤ) (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    laurentMonomial (a + b) x = laurentMonomial a x * laurentMonomial b x := by
  unfold laurentMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem monomial_zero2 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : laurentMonomial 0 x = 1 := by
  simp [laurentMonomial]

end

end TorusUnlikelyIntersections
