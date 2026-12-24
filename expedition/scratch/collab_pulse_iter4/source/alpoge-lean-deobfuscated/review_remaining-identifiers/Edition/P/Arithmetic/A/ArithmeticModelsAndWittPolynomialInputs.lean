/- Reading edition
Defines inertia invariance, algebraic model constraints and quantitative conditions
governing Witt polynomial evaluation, differentiation, variable embeddings and
homogenization.
-/

import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates
import P.AdditionalResults.U.UniformNumberFieldAbcStatementsPart3
import P.Arithmetic.W.WittRuleSystemDimensionGains
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Core
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField IsDedekindDomain

abbrev pairConsistencyIndicator (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def ord2 (w : pairConsistencyIndicator L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : pairConsistencyIndicator L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def normalizedValue2 (w : pairConsistencyIndicator L) (q : ℕ) (y : L) : ℝ := (ord2 w y : ℝ) / (ord2 w (q : L) : ℝ)
def ActsTriviallyOnResidueField2 (w : pairConsistencyIndicator L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def IsFixedByInertia (w : pairConsistencyIndicator L) (y : L) : Prop := ∀ g, ActsTriviallyOnResidueField2 w g → g y = y
end

def evalParameters {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def evalConstraintExpr {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (evalParameters c x) Θ
def WittCoeffAgreement2 {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def IsTranslationBound {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ SmallHeight2 κ m J H ∧ aeval t H = 0

structure MonicPolynomialData (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  liftPoly17 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  factorPoly2 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  auxPoly5 : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  isReal3 : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (factorPoly2 f i).Monic
namespace MonicPolynomialData
variable {γ σ ν η ζ φ : Type} (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def IsGradeExposed : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (evalParameters c x 𝒜.D) →
    evalConstraintExpr c x Θ 𝒜.W = 0 →
  IsUnit (evalConstraintExpr c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i,
      evalConstraintExpr c x (evalConstraintExpr c x Θ (𝒜.liftPoly17 f i)) (𝒜.factorPoly2 f i) = 0
def CoordDual (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n)
    (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S) (Θ : WittVector p S)
      (Y : η → S)
    (Z : CoordinateFamily p ζ S) (β : S), IsUnit ((evalParameters c x 𝒜.D).coeff 0) → WittCoeffAgreement2 n (evalConstraintExpr c x Θ 𝒜.W) 0 →
    (∀ i, (evalParameters c x 𝒜.D).coeff 0 * Y i = (evalConstraintExpr c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, WittCoeffAgreement2 n (evalParameters c x 𝒜.D * Z i) (evalConstraintExpr c x (evalConstraintExpr c x Θ (𝒜.liftPoly17 f i)) (𝒜.auxPoly5 f i))) →
    (evalParameters c x 𝒜.D).coeff 0 * β = (evalConstraintExpr c x Θ (𝒜.be f)).coeff 0 →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _
          (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
end MonicPolynomialData
structure ImportedModel (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  twistedBlock : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  rk_le : ∀ β, rk β ≤ s
  rk_root : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace ImportedModel
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def IsGradeExposed : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S),
    IsUnit (evalParameters c T 𝓜.dl) →
  evalConstraintExpr c T Θ 𝓜.W = 0 → (∀ f, evalParameters c T 𝓜.dl * v f = evalConstraintExpr c T Θ (𝓜.el f)) →
  IsUnit (evalConstraintExpr c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ evalConstraintExpr c T (evalConstraintExpr c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.twistedBlock 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, evalParameters c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * evalParameters c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * evalParameters c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.twistedBlock β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.twistedBlock (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  evalConstraintExpr c (fun i => (t i : L)) ϑ (𝓜.el f) / evalParameters c (fun i => (t i : L)) 𝓜.dl
open Classical in
def firstErrorBound (t : Fin s → ℚ) (ϑ : L) (w : pairConsistencyIndicator L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end ImportedModel
end ArithmeticCore.UniformSelection.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Core
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem null_mono_of_rescale (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → CoordPolynomial K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c)
        (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, weightAtMost p (fun _ : ν => n) K 1 k ≤ weightAtMost p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, weightAtMost p (fun _ : ι => n) K τ x ≤
      weightAtMost p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    have e : indexWeight p (fun l => τ l / c) a = indexWeight p τ a / c := by
      simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mem_weightAtMost_iff.1 h a ha) hc.le
  have rel : relationSpace p K n k r ≤ relationSpace p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))

end ArithmeticCore.UniformSelection.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.WittPolynomialInputs
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev WittCoordinatePolynomial (ι : Type) : Type := CoordPolynomial K fun _ : ι => n
def evalWittPolynomial {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
        eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : WittCoordinatePolynomial K n σ →ₐ[K] WittCoordinatePolynomial K n ι := ev K _ fun s => wittVariables p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : CoordinateFamily p β (WittCoordinatePolynomial K n (α ⊕ β)) := fun l =>
  evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) den * wittVariables p _ K (.inr l) - evalWittPolynomial p K
      (fun a => wittVariables p _ K (.inl a)) (num l)
def denominatorFrobeniusPower : WittCoordinatePolynomial K n (α ⊕ β) := (evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) den).coeff
    0 ^ p ^ (n - 1)
def VanishesOnGraph (A : WittCoordinatePolynomial K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : CoordinateFamily p (α ⊕ β) S),
  (evalWittPolynomial p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, evalWittPolynomial p K (x ∘ .inl) den * x (.inr l) = evalWittPolynomial p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def squareThickening {ι κ : Type} (t : ℝ) (k : ℕ) (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) : Submodule K (WittCoordinatePolynomial K n ι) :=
  (weightAtLeast p (fun _ : κ => n) K 1 t ⊓ weightAtMost p (fun _ : κ => n) K 1 k).map
      (ev K (fun _ : κ => n) r).toLinearMap

def DenominatorClearingOperator [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  denominatorFrobeniusPower p K n (β := β) den ≠ 0 → ∃ T : WittCoordinatePolynomial K n (α ⊕ β) →ₗ[K] WittCoordinatePolynomial K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 =
        denominatorFrobeniusPower p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weightAtMost p _ K τ γ →
      T A ∈ weightAtMost p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ weightAtMost p _ K 1 b → VanishesOnGraph p K n den num A →
      denominatorFrobeniusPower p K n den ^ (n * (b - t)) * T A ∈ squareThickening p K n t b (rel p K n den num) * weightAtMost p _ K 1
          (b + n * c * b : ℕ)
def HasRelationDerivativeBound : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : WittMultiIndex fun _ : ι => n) (A : WittCoordinatePolynomial K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ squareThickening p K n t k (fun i => evalWittPolynomial p K (wittVariables p _ K) (F i)) * weightAtMost p _ K 1 b →
  D p K I A ∈ squareThickening p K n (t - indexWeight p 1 I) k (fun i => evalWittPolynomial p K (wittVariables p _ K) (F i)) * weightAtMost p _ K 1
      (b + c * k)
def HasPowerDerivativeBounds : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ)
    (A : WittCoordinatePolynomial K n ι)
  (I : WittMultiIndex fun _ : ι => n), 0 < n → F.totalDegree ≤ c → indexWeight p 1 I < e →
  let g := (evalWittPolynomial p K (wittVariables p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', indexWeight p 1 I' ≤ indexWeight p 1 I ∧ x = D p K I' (g * A)} *
      weightAtMost p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ weightAtMost p _ K 1 b →
      D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weightAtMost p _ K 1 (b + c * e)
def HasInjectivePullbackProperties : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ weightAtMost p _ K (τ ∘ e) γ → pull p K n e A ∈ weightAtMost p _ K τ γ) ∧
  (∀ I, ∃ I', indexWeight p 1 I' = indexWeight p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S) A, ev K _ x (pull p K n e A) =
      ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (wittFrobeniusSubstitution p _ K h) = wittFrobeniusSubstitution p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : CoordinateFamily p κ (WittCoordinatePolynomial K n σ)) (r' : CoordinateFamily p κ' (WittCoordinatePolynomial K n ι)) (k : ℕ),
      Function.Injective e' →
    (∀ i, WittCoeffAgreement2 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (relationSpace p K n k r).map (pull p K n e).toLinearMap ≤ relationSpace p K n k r'
def HomogenizationProperty : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : WittCoordinatePolynomial K n ζ), 0 < n → R ∈ weightAtMost p _ K 1 k →
  ∃ R' : WittCoordinatePolynomial K n (Option ζ), R' ∈ exactWeight p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : CoordinateFamily p (Option ζ) S) (y : CoordinateFamily p ζ S),
        (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' =
          ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def leftVariableFrobeniusPower (a : α) : WittCoordinatePolynomial K n (α ⊕ β) := (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
end

def QuantitativeInputs : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)),
    DenominatorClearingOperator p K n den num) ∧ HasRelationDerivativeBound p K n ∧ HasPowerDerivativeBounds p K n ∧ HasInjectivePullbackProperties p K n ∧ HomogenizationProperty p K n
end ArithmeticCore.UniformSelection.WittPolynomialInputs

end

end
