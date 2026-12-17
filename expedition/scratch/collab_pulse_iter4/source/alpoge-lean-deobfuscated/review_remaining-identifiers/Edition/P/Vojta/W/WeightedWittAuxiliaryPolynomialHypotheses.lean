/- Reading edition
Defines weighted auxiliary polynomials and states how counting inequalities, perturbation
formulas and normal degree bounds lead to an adapted basis formula.
-/

import P.Vojta.E.EffectivePolynomialSizePredicates
import P.Arithmetic.C.ChartWeightSeriesAndLowerTailBounds
import P.Arithmetic.W.WittReductionFramework
import P.Arithmetic.A.ArithmeticModelsAndWittPolynomialInputs

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.UniformSelection.Approximation3 ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement2)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def wittLevelWeight (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def RationalPairAbove {ι S : Type} [CommRing S] (w : ℕ) (P : CoordPolynomial S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => wittLevelWeight p m v.1.2) a

def coordinateSubmodule {ι S : Type} [CommRing S] (w : ℕ) (P : CoordPolynomial S fun _ : ι => m + 1) : CoordPolynomial S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => wittLevelWeight p m v.1.2) w P

def ratio_scalar_descends {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (CoordPolynomial S fun _ : ι => m + 1) →ₐ[S] CoordPolynomial S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S) (Q : WittCoordinatePolynomial K (m + 1) ι) :
    CoordPolynomial S fun _ : ι => m + 1 := ev K _ (CoordinateFamily.map (C : S →+* CoordPolynomial S fun _ : ι => m + 1) x + wittVariables p _ S) Q

def HasWeightedLinearPart {ι κ S : Type} [Fintype κ] [CommRing S] (x : CoordinateFamily p ι S) (J : ι → κ → S)
    (x' : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1)) : Prop :=
        ∀ v : CoordIndex fun _ : ι => m + 1, RationalPairAbove p m (wittLevelWeight p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - ratio_scalar_descends p m J (X v))

def HasWeightedApproximation (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', HasWeightedLinearPart p m x J x' ∧ ∀ f : WittCoordinatePolynomial K (m + 1) ι, ev K _ x f = 0 →
        RationalPairAbove p m t (ev K _ x' f)

def jacobianDet9 {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def MemJacobianSaturatedWittIdeal (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E : ℕ, (evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (jacobianDet9 ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i => evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ weightAtLeast p (fun _ : ν => m + 1) K 1 θ})

def HasWeightedRescaling (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : WittCoordinatePolynomial K (m + 1) ι) (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ weightAtMost p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : CoordinateFamily p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, WittCoeffAgreement2 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def AdmissibleRescalingExponents {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def IsWeightedWittAuxiliary (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, slotDegree p a l ≤ (D + 1) * p ^ m) ∧ MemJacobianSaturatedWittIdeal p m K ρ θ Q ∧
    ∀ e ε N, AdmissibleRescalingExponents p D W e ε N → HasWeightedRescaling p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def ChartRowLowerTailBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
    0 < x → x < 1 →
  x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * chartWeightSeries p (m := 2 ^ l) x
        (fun b => Finsupp.weight (rowPrimePowerWeight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      16 * chartWeightSeries p (s := s) (m := 2 ^ l) x (fun _ => True)

def WeightedChartCountBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
    64 * s * H ≤ 2 ^ 2 ^ y →
  ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (rowPrimePowerWeight p i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (rowPrimePowerWeight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def NewtonLiftPolynomialsExist : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → ChartPolynomial (MvPolynomial (Fin s) K) s m, (∀ v, WeightedDegreeAtMost (chartVariableWeight p) (chartVariableWeight p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * chartVariableWeight p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : CoordinateFamily p (Fin s) A) (v : Fin s × Fin m),
      (evalWittPolynomial p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * chartVariableWeight p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (evalWittPolynomial p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def WeightedWittAuxiliaryExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
      (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
    ∃ Q, IsWeightedWittAuxiliary p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10))
        (card ν * (l - y - 4)) Q

def LeadingComponentPullback : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : WittCoordinatePolynomial K (m + 1) ι) (x : CoordinateFamily p ι S) (J : ι → κ → S)
      (x' : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1)) (w : ℕ),
  RationalPairAbove p m w (shift p m x Q) → HasWeightedLinearPart p m x J x' →
    RationalPairAbove p m w (ev K _ x' Q) ∧ coordinateSubmodule p m w (ev K _ x' Q) = ratio_scalar_descends p m J (coordinateSubmodule p m w (shift p m x Q))

def WeightedLinearPartCalculus : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : CoordinateFamily p ι S) (J : ι → κ → S), (HasWeightedLinearPart p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * wittVariables p (fun _ : κ => m + 1) S k) ∧
    ∀ x', HasWeightedLinearPart p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      HasWeightedLinearPart p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def WittApproximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : CoordinateFamily p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, WittCoeffAgreement2 (m + 1) (eval x (ρ i)) 0) →
  IsRegularSystemAt T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', HasWeightedLinearPart p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        RationalPairAbove p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def GenericWittApproximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : CoordinateFamily p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, WittCoeffAgreement2 (m + 1) (evalWittPolynomial p K x (ρ i)) 0) →
  IsRegularSystemAt T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (evalWittPolynomial p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    HasWeightedApproximation p m K x J

def CoordinateSubmoduleTranslationInvariance : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : WittCoordinatePolynomial K (m + 1) ι) (x : CoordinateFamily p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  RationalPairAbove p m w (shift p m x Q) → HasWeightedApproximation p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), ratio_scalar_descends p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((coordinateSubmodule p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          ratio_scalar_descends p m ν ((coordinateSubmodule p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def NormalDegreeLowerBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) (x : CoordinateFamily p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), MemJacobianSaturatedWittIdeal p m K ρ θ Q →
      (∀ i, WittCoeffAgreement2 (m + 1) (evalWittPolynomial p K x (ρ i)) 0) →
  (evalWittPolynomial p K x (jacobianDet9 ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (evalWittPolynomial p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
      RationalPairAbove p m w (shift p m x Q) →
    ∀ I ∈ (ratio_scalar_descends p m (fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0)
        (coordinateSubmodule p m w (shift p m x Q))).support,
      θ * p ^ m ≤ ∑ k, slotDegree p I (.inr k)

def Basic2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : CoordPolynomial S fun _ : Fin n => m + 1)
  (I : WittMultiIndex fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (slotDegree p I') ≤ toLex (slotDegree p I)) →
  (∀ i j, j < i → a i j = 0) → (ratio_scalar_descends p m a P).coeff I = (∏ i, a i i ^ slotDegree p I i) * P.coeff I

def ScaledComponentRepresentation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : WittCoordinatePolynomial K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : WittMultiIndex fun _ : μ => m + 1),
  HasWeightedRescaling p m K Q D k e ε N → indexWeight p 1 I ≤ θ →
      ∃ R ∈ weightAtMost p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
    ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : CoordinateFamily p ι Ω) (u : WittVector p Ω)
        (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      RationalPairAbove p m w (shift p m x Q) → Finsupp.weight (fun v => wittLevelWeight p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (ratio_scalar_descends p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
              (coordinateSubmodule p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev SystemVarIndex (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def IsAdaptedRescaling {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l

def AdaptedRescalingRepresentation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ Fin r))
  (x : CoordinateFamily p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), IsWeightedWittAuxiliary p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, evalWittPolynomial p K x (ρ i) = 0) → (evalWittPolynomial p K x (jacobianDet9 ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (HasWeightedApproximation p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (evalWittPolynomial p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ weightAtMost p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
      ev K _ (Sum.elim x ν) Q' ≠ 0 ∧
    ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), AdmissibleRescalingExponents p D W e ε N → ¬ (p : ℤ) ∣ e₀ →
      ∃ R ∈ weightAtMost p (fun _ : SystemVarIndex (σ ⊕ Fin r) r' r => m + 1) K 1
          (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ),
        ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra Ω Ω'] [IsScalarTower K Ω Ω']
            (u' t : CoordinateFamily p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := CoordinateFamily.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          IsAdaptedRescaling (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def ChartCountFromTailBounds : Prop := (∀ (p : ℕ) [Fact p.Prime], ChartWeightSeriesBounds p) → ChartRowLowerTailBound → WeightedChartCountBound
def NewtonReduction : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    PowerSubstitutionPreservesFiltration p K ∧
  ZeroExponentWittReduction p K ∧ PivotWittReduction p K ∧ UnitShiftWittReduction p K) → WeightedChartCountBound → NewtonLiftPolynomialsExist →
      WeightedWittAuxiliaryExists
def WittApproximationFromChainRule : Prop := WeightedLinearPartCalculus → WittApproximation
def GenericApproximationFromWittApproximation : Prop := WittApproximation → GenericWittApproximation
def TranslationInvarianceFromPullback : Prop := WeightedLinearPartCalculus → LeadingComponentPullback → CoordinateSubmoduleTranslationInvariance
def NormalDegreeFromWittApproximation : Prop := WeightedLinearPartCalculus → LeadingComponentPullback → WittApproximation → NormalDegreeLowerBound
def ScaledComponentFromPullback : Prop := WeightedLinearPartCalculus → LeadingComponentPullback → ScaledComponentRepresentation
def AdaptedRescalingFromLeadingFormBounds : Prop := CoordinateSubmoduleTranslationInvariance → NormalDegreeLowerBound → Basic2 → ScaledComponentRepresentation →
    AdaptedRescalingRepresentation

end ArithmeticCore.V.FourPointHypotheses
