import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import ZilberPink.ModularCurves.Statement
import ZilberPink.Modular.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkTori

open NumberField IsDedekindDomain

noncomputable section

open Classical in
def projectiveRadicalNorm (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if ∃ i j : ι, v.valuation K (x i) ≠ v.valuation K (x j) then (Ideal.absNorm v.asIdeal : ℝ) else 1

def logProjectiveRadical (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  Real.log (projectiveRadicalNorm K x) / (Module.finrank ℚ K : ℝ)

def relBound (A : ℝ) (B : ℕ) (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    {ι : Type} (x : ι → K) : ℝ :=
  A * (logProjectiveRadical K x + IsogenyEstimate.logRootDiscriminant K) + A * (Module.finrank ℚ K : ℝ) ^ B * (1 + IsogenyEstimate.logRootDiscriminant K₀)

def TermsRel : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, (∀ i, x i ≠ 0) →
      ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧ IsogenyEstimate.hgt (x i / x j) ≤ relBound A B K₀ K x

def TermsAbs : Prop :=
  ∀ m : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K : Type) [Field K] [NumberField K] (x : Fin (m + 1) → K),
    (∀ i, x i ≠ 0) → ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧
      IsogenyEstimate.hgt (x i / x j) ≤ A * (logProjectiveRadical K x + IsogenyEstimate.logRootDiscriminant K + (Module.finrank ℚ K : ℝ) ^ B)

def NondegenerateSumInequality : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, ∑ i, x i = 0 →
      (∀ S : Finset (Fin (m + 1)), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, x i ≠ 0) →
        ∀ i j : Fin (m + 1), IsogenyEstimate.hgt (x i / x j) ≤ relBound A B K₀ K x

def RelativeOfNondegenerateSumInequality : Prop := NondegenerateSumInequality → TermsRel

def RelOfAbs : Prop := TermsAbs → TermsRel

def mon {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : F := ∏ i, x i ^ a i

def Tor {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, MvPolynomial.X i ∉ q

def TorusZeroLocus {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ ZilberPinkModularCurves.ComplexZeroSet q ∧ ∀ i, x i ≠ 0}

def relRank {n : ℕ} (Y : Set (Fin n → ℂ)) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {a : Fin n → ℤ | ∀ x ∈ Y, mon a x = 1})

def defect {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  (n : ℤ) - (relRank (TorusZeroLocus q) : ℤ) - (ZilberPinkModular.transcendenceDimension q : ℤ)

def IntersectionsWithTori : Prop :=
  TermsRel → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), Tor p →
    ∃ S : Finset (Fin n → ℤ), (∀ a ∈ S, a ≠ 0) ∧
      ∀ (Λ : Submodule ℤ (Fin n → ℤ)) (q : Ideal (MvPolynomial (Fin n) ℂ)), Tor q → p ≤ q →
        (∀ a ∈ Λ, ∀ x ∈ TorusZeroLocus q, mon a x = 1) →
        ZilberPinkModular.transcendenceDimension p < ZilberPinkModular.transcendenceDimension q + Module.finrank ℤ Λ →
          ∃ a ∈ S, ∀ x ∈ TorusZeroLocus q, mon a x = 1

def ZilberPinkAtypicalInTori : Prop :=
  TermsRel → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), Tor p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, Tor q ∧ p ≤ q ∧ defect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), Tor q → p ≤ q → defect q < e → ∃ q' ∈ Qs, q' ≤ q

def FiniteOptimalInTori : Prop :=
  TermsRel → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), Tor p →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | Tor q ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), Tor q' → p ≤ q' → q' < q →
        defect q < defect q'}.Finite

theorem tor_bot (n : ℕ) : Tor (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) :=
  ⟨Ideal.isPrime_bot, fun i h => MvPolynomial.X_ne_zero i (Ideal.mem_bot.1 h)⟩

theorem mon_add {F : Type} [Field F] {n : ℕ} (a b : Fin n → ℤ) (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    mon (a + b) x = mon a x * mon b x := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem mon_zero {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : mon 0 x = 1 := by
  simp [mon]

end

end ZilberPinkTori
