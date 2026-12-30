import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def C2f : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (Tot g d e)) (Γ : Subgroup (Sp g)), IsCov h S Γ → IsPreconnected S → ∀ F F' : Tot g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def C2f_of : Prop := C2c → C2f
def F1 : Prop := ∀ (m d : Type) [Fintype m] [Fintype d] (Z : Set (m → ℂ)) (i : d → m) (Q : SeparableEquationSystem d m),
  IndOn Z (fun z => z ∘ i) → (∀ z ∈ Z, ∀ j, evP (Q.P j) (z ∘ i) (z j) = 0) →
    ∀ w, MvPolynomial.eval w Q.h ≠ 0 →
      ∃ z ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z), z ∘ i = w
def F2 : Prop := ∀ (m : Type) [Fintype m] (n : ℕ) (P : Ideal (MvPolynomial m ℂ)) (i : Fin n → m), P.IsPrime →
  IndOn (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, AlgOn (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) →
    (∀ f, f ∉ P → ∃ R : MvPolynomial (Fin n) ℂ, R ≠ 0 ∧ ∀ z ∈ MvPolynomial.zeroLocus ℂ P,
      MvPolynomial.eval z f = 0 → MvPolynomial.eval (z ∘ i) R = 0) ∧
    ∀ q : Fin (n + 1) → MvPolynomial m ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ MvPolynomial.aeval q R ∈ P
def F3 : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : Unif g m) (Q : SeparableEquationSystem d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, evP (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (w0 : d → ℂ) (σ : (d → ℂ) → Fib g Empty), AnalyticAt ℂ σ w0 ∧
      ∀ᶠ w in 𝓝 w0, Sol U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def F3_of : Prop := C2o → C1c → F3
def F4 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : Unif g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (Tot g (Fin n) Empty)) (Γ : Subgroup (Sp g)), P.IsPrime →
    IndOn (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, AlgOn (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → IsCov h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def F4_of : Prop := ImmersedSubsetFillsVariety → F2 → F4
def FixedPartUniformisation : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : Unif g m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ)
    (S : Set (Tot g (Fin n) Empty)) (Γ : Subgroup (Sp g)), Γ ≤ U.Γ ∧ IsCov h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def FixedPartUniformisationOfParts : Prop := N3a → N3b → C1 → C2a → C2c → F1 → F3 → F4 → FixedPartUniformisation
def F5 : Prop := ∀ (g M : ℕ) (c₀ : LevelCharacteristic g M) (T : Finset (LevelCharacteristic g M)), T.card = 4 ^ g →
  (∀ f : MvPolynomial (Option (LevelCharacteristic g M)) ℂ, ∃ F ∈ thForms M, ∀ v ∈ HS g,
    (F (sym v) ≠ 0 ↔ v ∈ ThetaModelDomain M c₀ T ∧ MvPolynomial.eval (thetaAffineCoord M c₀ T v) f ≠ 0)) ∧
  ∀ F ∈ thForms M, ∃ f : MvPolynomial (Option (LevelCharacteristic g M)) ℂ, ∀ v ∈ ThetaModelDomain M c₀ T,
    (F (sym v) = 0 ↔ MvPolynomial.eval (thetaAffineCoord M c₀ T v) f = 0)
def F6 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ W : Set (Pt g), Subvariety (thForms M) W →
  (∃ v ∈ ThetaModelDomain M c₀ T, sym v ∈ W) → ∃ P : Ideal (MvPolynomial (Option (LevelCharacteristic g M)) ℂ), P.IsPrime ∧
    MvPolynomial.zeroLocus ℂ P ⊆ thetaAffineCoord M c₀ T '' ThetaModelDomain M c₀ T ∧
    ∀ v ∈ ThetaModelDomain M c₀ T, (thetaAffineCoord M c₀ T v ∈ MvPolynomial.zeroLocus ℂ P ↔ sym v ∈ W)
def ThetaImagePrimeIdealImplication : Prop := J2 → F5 → F6
def FP_of : Prop := GoodLevelExists → J2 → J2g → M0c → M2 → F5 → F6 → FixedPartUniformisation → C2f → MonodromyAlgebraOfCovering → TightIdealNormalised → SiegelZilberPink.FixedPartForBranch

theorem fp_of_parts (lvl : GoodLevelExists) (fill : ImmersedSubsetFillsVariety) (j2 : J2) (j2g : J2g) (m0c : M0c) (m2 : M2) (mon : MonodromyAlgebraOfCovering) (tight : TightIdealNormalised)
    (n3a : N3a) (n3b : N3b) (c1 : C1) (c1c : C1c) (c2o : C2o) (c2a : C2a) (c2c : C2c) (c2f : C2f_of) (f1 : F1)
    (f2 : F2) (f3 : F3_of) (f4 : F4_of) (fpu : FixedPartUniformisationOfParts) (f5 : F5) (f6 : ThetaImagePrimeIdealImplication) (fp : FP_of) : SiegelZilberPink.FixedPartForBranch :=
  fp lvl j2 j2g m0c m2 f5 (f6 j2 f5) (fpu n3a n3b c1 c2a c2c f1 (f3 c2o c1c) (f4 fill f2)) (c2f c2c) mon tight
end SiegelZilberPink.AxSchanuelOnArc
