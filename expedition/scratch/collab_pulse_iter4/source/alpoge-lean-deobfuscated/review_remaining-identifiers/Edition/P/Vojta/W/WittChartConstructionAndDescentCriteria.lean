/- Reading edition
Defines weighted chart homogenization, Jacobian substitutions, and criteria for
constructing Witt coordinate polynomials and descending localized ideal membership after
partial evaluation.
-/

import P.Vojta.W.WeightedWittAuxiliaryPolynomialHypotheses

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.UniformSelection.Approximation3 ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open Fintype (card)

def zeroCoordIdx5 {ι : Type} (m : ℕ) (i : ι) : CoordIndex fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def succCoordIdx {ι : Type} (m : ℕ) (v : ι × Fin m) : CoordIndex fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def homogenizedWittLift (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : ChartPolynomial (MvPolynomial (Fin n) K) n m) : WittCoordinatePolynomial K (m + 1) ι :=
  ∑ b ∈ q.support, rename (fun i => zeroCoordIdx5 m (e.symm i)) (q.coeff b) *
    (∏ i, X (zeroCoordIdx5 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b)) *
    ∏ v ∈ b.support, X (succCoordIdx m (e.symm v.1, v.2)) ^ b v

def wittCoeffSpace (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def reindexPolynomials {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) :
        MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def reductionDet {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def reducedCoeffs (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → ChartPolynomial (MvPolynomial (Fin n) K) n m) (q : ChartPolynomial (MvPolynomial (Fin n) K) n m) :
    ChartPolynomial (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (chartVariableWeight p) b)) * ∏ v ∈ b.support, η v ^ b v

def GenusPowerBound : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def positiveCharSpecialization : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), PowerSubstitutionPreservesFiltration p K → WeightedChartCountBound →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    ChartPolynomial (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, WeightedDegreeAtMost (chartVariableWeight p) (chartVariableWeight p v) (η v) ∧ ∀ b, ((η v).coeff b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * chartVariableWeight p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : ChartPolynomial (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈ wittCoeffSpace p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ (l + 10 * n + 10) * p ^ m) ∧
    WeightedDegreeAtMost (chartVariableWeight p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, WeightedDegreeAtMost (rowPrimePowerWeight p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (wittPowerSubstitution p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (rowPrimePowerWeight p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (reducedCoeffs p K D (W * p ^ m) (reductionDet (p := p) (reindexPolynomials e ρ)) η
          q).coeff b = 0

def positiveCharPolynomialStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : ChartPolynomial (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ wittCoeffSpace p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ D * p ^ m) →
    ∀ a ∈ (homogenizedWittLift p K e m D q).support, ∀ l, slotDegree p a l ≤ (D + 1) * p ^ m

def WittReductionStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : ChartPolynomial (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ D * p ^ m) → q ≠ 0 → homogenizedWittLift p K e m D q ≠ 0

def WittSpecializationStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
      ChartPolynomial (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : CoordinateFamily p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (evalWittPolynomial p K x (Matrix.of fun i j => pderiv j (reindexPolynomials e ρ i)).det).coeff
        0 ^ (2 * chartVariableWeight p v) *
      (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (evalWittPolynomial p K x (reindexPolynomials e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : ChartPolynomial (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ D * p ^ (2 ^ l)) → WeightedDegreeAtMost (chartVariableWeight p) w q →
  (∀ b, (∃ i, Finsupp.weight (rowPrimePowerWeight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (reducedCoeffs p K D w (reductionDet (p := p) (reindexPolynomials e ρ)) η q).coeff b = 0) →
  MemJacobianSaturatedWittIdeal p (2 ^ l) K ρ (card ν * (l - y - 4)) (homogenizedWittLift p K e (2 ^ l) D q)

def WittSpecializationEstimate : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  ZeroExponentWittReduction p K ∧ PivotWittReduction p K ∧ UnitShiftWittReduction p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : ChartPolynomial (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W →
      (∀ b, q.coeff b ∈ wittCoeffSpace p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ D * p ^ m) → WeightedDegreeAtMost (chartVariableWeight p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, WeightedDegreeAtMost (rowPrimePowerWeight p i₀) ((l + 10 * card ι + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (wittPowerSubstitution p _ m e' i₀ q)) →
  ∀ e' ε N, AdmissibleRescalingExponents p D W e' ε N →
    HasWeightedRescaling p m K (homogenizedWittLift p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def auxiliaryCountingReduction : Prop := positiveCharSpecialization → positiveCharPolynomialStatement → WittReductionStatement →
  WittSpecializationStatement → WittSpecializationEstimate → NewtonReduction

end ArithmeticCore.V.FourPointHypotheses

end

end

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement2)

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def coordPoly (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : WittCoordinatePolynomial K (m + 1) ι :=
  (evalWittPolynomial p K (wittVariables p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def wittCoord (x : CoordinateFamily p ι Ω) (v : CoordIndex fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def partialSpecialization (T : Finset ι) (x : CoordinateFamily p ι Ω) :
    WittCoordinatePolynomial K (m + 1) ι →ₐ[K] MvPolynomial (CoordIndex fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (wittCoord (m := m) x v) else X v
end Defs

def wittFamilyCoordinateStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : CoordinateFamily p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (coordPoly (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def WittLiftStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : CoordinateFamily p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (WittCoordinatePolynomial K (m + 1) ι)) (f : WittCoordinatePolynomial K (m + 1) ι) (s : MvPolynomial (CoordIndex fun _ : ι => m + 1) Ω),
    eval (wittCoord x) s ≠ 0 →
    s * partialSpecialization T x f ∈ Ideal.span (partialSpecialization T x '' G) →
    ∃ s' : WittCoordinatePolynomial K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def GenericLiftingReduction : Prop := wittFamilyCoordinateStatement → WittLiftStatement → GenericApproximationFromWittApproximation

end ArithmeticCore.V.FourPointHypotheses

end

end
