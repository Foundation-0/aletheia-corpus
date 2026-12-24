/- Reading edition
Defines frame derivatives, multi-indices and generalized Wronskians, then states auxiliary
analytic and algebraic principles. These include Wronskian change of frame, Łojasiewicz,
rationality of tame functions, integrality of bounded quotients and sublinear auxiliary
heights.
-/

import P.MixedShimura.U.UltraproductDerivationStatements
import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements
import P.MixedShimura.A.AnalyticUniformizationFramework
import P.Siegel.R.RamificationHeightStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z
open Matrix MvPolynomial Filter Topology Metric
open Siegel2.F (AlgNumbers definingIdealOver)
open MixedShimura2 (Over IsAlgebraicUltralimit)
open MixedShimura2.Special2 (UltraHeightData projectiveHeight)
variable {s : ℕ} {κ : Type}

abbrev smallCols (s : ℕ) := Fin s → ℂ
def saturation5 (A : smallCols s → Fin s → smallCols s) : List (Fin s) → (smallCols s → ℂ) → smallCols s → ℂ
  | [], f => f
  | a :: l, f => fun p => fderiv ℂ (saturation5 A l f) p (A p a)
def DerivBounded (A : smallCols s → Fin s → smallCols s) (i : ℕ) (f : smallCols s → ℂ) (p : smallCols s) (x : ℝ) : Prop := ∀ l : List (Fin s), l.length ≤ i → ‖saturation5 A l f p‖ ≤ x
abbrev MultiIndex2 (s i : ℕ) := {ν : Fin s → Fin (i + 1) // ∑ a, (ν a : ℕ) ≤ i}
def generated_app {i : ℕ} (ν : MultiIndex2 s i) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν.1 a) a
def generalizedWronskian {i : ℕ} (A : smallCols s → Fin s → smallCols s) (f : MultiIndex2 s i → smallCols s → ℂ) (p : smallCols s) : ℂ := (of fun ν μ => saturation5 A (generated_app ν) (f μ) p).det
def standard_statement (s : ℕ) : smallCols s → Fin s → smallCols s := fun _ a => Pi.single a 1
abbrev combinedVector (η : κ → ℂ) : Set (κ → ℂ) := zeroLocus ℂ (definingIdealOver AlgNumbers η)
def IntegralBasisChange (η : κ → ℂ) (I : Fin s → κ) : Prop :=
  AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (η j)
variable [Fintype κ]
def coefficientSpace (η : κ → ℂ) (I : Fin s → κ) (β : smallCols s → κ → ℂ) (w : smallCols s) : Prop :=
  AnalyticAt ℂ β w ∧ ∀ᶠ w' in 𝓝 w, β w' ∈ combinedVector η ∧ β w' ∘ I = w'
def HasBoundedAuxiliaryFunction {ι : Type} (η : κ → ℂ) (I : Fin s → κ) (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (smallCols s → κ → ℂ) → smallCols s → ℂ) (m i e : ℕ) (C : ℝ), eval η h ≠ 0 ∧
    (∀ β w, coefficientSpace η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → DerivBounded A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, coefficientSpace η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0

def WronskianDeterminant : Prop := ∀ s i, ∃ m : ℕ, ∀ (A : smallCols s → Fin s → smallCols s) (h : smallCols s → ℂ) (f : MultiIndex2 s i → smallCols s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    generalizedWronskian A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (MultiIndex2 s i) * generalizedWronskian (standard_statement s) f p
def DerivativeBoundComposition : Prop := ∀ i N, ∃ c : ℕ, ∀ s (A : smallCols s → Fin s → smallCols s) p (z : smallCols s → smallCols N) (r B x : ℝ), AnalyticAt ℂ A p →
  AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x →
  (∀ F : smallCols N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) →
    (∀ j, DerivBounded A i (fun w => z w j - z p j) p x) → DerivBounded A i (fun w => F (z w)) p ((2 * B * x / r) ^ c)) ∧
  ∀ U : smallCols N → smallCols N, AnalyticOnNhd ℂ U (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖U v‖ ≤ B) → r ≤ ‖(fderiv ℂ U (z p)).det‖ →
    (∀ j, DerivBounded A i (fun w => U (z w) j) p x) → ∀ j, DerivBounded A i (fun w => z w j - z p j) p ((2 * B * x / r) ^ c)
def WronskianNonvanishing : Prop := ∀ s N ρ (e : Fin ρ → smallCols s → ℂ) (z : smallCols s → smallCols N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ (i ρ' : ℕ) (σ : MultiIndex2 s i ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    generalizedWronskian (standard_statement s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) p ≠ 0
def AnalyticCurveStatement : Prop := ∀ s (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ), IntegralBasisChange η I → ∃ h, eval η h ≠ 0 ∧
  ∀ y ∈ combinedVector η, eval y h ≠ 0 → ∃ β, coefficientSpace η I β (y ∘ I) ∧ (∀ᶠ y' in 𝓝 y, y' ∈ combinedVector η → y' = β (y' ∘ I)) ∧
    ∀ P, (∀ᶠ w in 𝓝 (y ∘ I), eval (β w) P = 0) → P ∈ definingIdealOver AlgNumbers η
def TameAnalyticIsRational : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h (f : (κ → ℂ) → ℂ) (N : ℕ) (C : ℝ), P.IsPrime →
  h ∉ P → (∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ N ∧
    ∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ zeroLocus ℂ P → f y' = F y') →
  ∃ a b, b ∉ P ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → eval y h ≠ 0 ∧ f y = eval y a / eval y b
def ThetaHeightBoundOfGeneratingSet : Prop := ∀ (κ : Type) [Fintype κ], (∀ (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
    zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}) ∧ ∀ E : Set (κ → ℂ), IsClosed E →
  (∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), eval z h ≠ 0 → z ∈ E) →
    zeroLocus ℂ (vanishingIdeal ℂ E) ⊆ E
def DefiningIdealOfGaloisVanishing : Prop := ∀ (κ : Type) [Fintype κ] (η : κ → ℂ) P,
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgNumbers, σ a = a) → eval (fun j => σ (η j)) P = 0) → P ∈ definingIdealOver AlgNumbers η
def integralityProp : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (E : Set (κ → ℂ)) (f : ι → MvPolynomial κ ℤ),
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgNumbers, σ a = a) → ∀ e ∈ E, (fun j => σ (e j)) ∈ E) →
  (∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), ∃ i, aeval z (f i) ≠ 0) → ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring ℂ,
    O.valuation (N : ℂ) = 1 → ∀ e ∈ E, (∀ j, e j ∈ O) → ∃ i, O.valuation (aeval e (f i)) = 1
def InertiaImpliesRamifiedDiscriminant : Prop := ∀ (k : MixedShimura2.Special2.ComplexSubfield) [NumberField k] (p : ℕ) (O : ValuationSubring ℂ) σ, p.Prime → O.valuation (p : ℂ) < 1 →
  Siegel2.uniformHeightOrSubspace.IsInertiaOnAlgebraic O σ → (∃ a ∈ k, σ a ≠ a) → (p : ℤ) ∣ NumberField.discr k
def BoundedQuotientIntegralOver : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) → ‖eval y a / eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R => y j) (eval y a / eval y b) = 0
def FieldEnlargementBound : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (η : κ → ℂ) a b (g : τ → MvPolynomial κ ℚ) (R : τ → Set κ),
  a ∉ definingIdealOver AlgNumbers η → b ∉ definingIdealOver AlgNumbers η → (∀ t, ∃ Q : Polynomial (MvPolynomial (R t) ℂ), Q.Monic ∧ ∀ y ∈ combinedVector η, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R t => y j) (eval y a * aeval y (g t) / eval y b) = 0) →
  ∃ x ∈ Subfield.closure (Set.range η), x ≠ 0 ∧ ∃ r, 0 < r ∧ ∀ t, IsIntegral (Algebra.adjoin ℚ (η '' R t)) (x * aeval η (g t) ^ r)
def AuxiliaryHeightSublinear : Prop := ∀ (S : UltraHeightData) s (κ ι : Type) [Fintype κ] [Fintype ι] (ξ : κ → ∀ m, S.k m) (η : κ → ℂ) (I : Fin s → κ)
  (J : ι → κ), (∀ a, S.hgZero2 (ξ (I a)) ∈ S.CoordPolynomial) → IsAlgebraicUltralimit AlgNumbers S.𝒰 (fun m j => (ξ j m : ℂ)) η → IntegralBasisChange η I → (∃ c, η (J c) = 1) → HasBoundedAuxiliaryFunction η I J →
    ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), projectiveHeight (fun c => (ξ (J c) m : ℂ)) ≤ ε * S.h m
def AuxiliaryHeightAssembly : Prop := MixedShimura2.Special2.DerivationHeightStatement → MixedShimura2.Special2.hNeg → MixedShimura2.Special2.GlobalSections2 → Siegel2.F.hMulBound6 → AnalyticCurveStatement → TameAnalyticIsRational → BoundedQuotientIntegralOver → FieldEnlargementBound → AuxiliaryHeightSublinear
def LocalLojasiewiczInequality : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ) p,
  (∀ i, AnalyticAt ℂ (f i) p) → AnalyticAt ℂ h p → (∀ᶠ x in 𝓝 p, (∀ i, f i x = 0) → h x = 0) →
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ x in 𝓝 p, ‖h x‖ ^ N ≤ C * ∑ i, ‖f i x‖

end PureShimura2.Z
