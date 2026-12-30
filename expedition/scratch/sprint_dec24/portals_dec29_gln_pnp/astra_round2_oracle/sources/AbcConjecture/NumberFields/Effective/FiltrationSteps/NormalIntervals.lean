module

public import AbcConjecture.NumberFields.Effective.FiltrationSteps.Defs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AbcNumberFields.E.Steps
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets HCone ValLat
open AbcFoundations.Heights.Setup (supp)

def NormalTailLipschitz : Prop := ∀ (d b b' : ℝ), 0 < d →
  |normalTail d b - normalTail d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def NormalLawStepLength : Prop := ∀ (L : Type) [RkLat L] (y : Fil L) (v : ℝ≥0), 0 < v →
  y.law = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = normalTail (Real.sqrt v) c

def NearNormalSteps : Prop := ∀ (L : Type) [RkLat L] (x w : Fil L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.law = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  d1 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def NearNormalStepsModPrime : Prop := ∀ (A : Arith) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.law = ProbabilityTheory.gaussianReal 0 v → dist (A.reduceFiltration P y) w ≤ e →
  d1 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def WeightedCauchySchwarz : Prop := ∀ (m : ℕ) (δ : Nat.Primes → ℝ), 2 ≤ m →
  ∑ ℓ ∈ supp m, Real.log ℓ * δ ℓ ≤
    Real.log m * Real.sqrt ((∑ ℓ ∈ supp m, Real.log ℓ / m.factorization ℓ * δ ℓ ^ 2) / Real.log m)

def StepLengthBound : Prop := ∀ (A : Arith) (m : ℕ) (w w' : A.M.F), (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → lenAt A m φ (w.ctr.step a) (w'.ctr.step (a - φ)) ≤ ∑ ℓ ∈ supp m, Real.log ℓ *
    dist ((A.pl ℓ).nu ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).nu ((m.factorization ℓ : ℝ≥0) • w'))

def StepCongruenceComparison : Prop := ∀ (A : Arith) (m : ℕ) (w w' : A.M.F), 2 ≤ m → (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → lenAt A m φ (w.ctr.step a) (w'.ctr.step (a - φ)) ≤ Real.log m * Real.sqrt
    ((∑ ℓ ∈ supp m, Real.log ℓ / m.factorization ℓ *
      dist ((A.pl ℓ).nu ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).nu ((m.factorization ℓ : ℝ≥0) • w')) ^ 2) / Real.log m)

def IntervalCutFinite : Prop := ∀ (A : Arith) (y : A.M.F) (a : ℤ) (k : ℕ), A.Fin' y →
  A.Fin' (FiltrationInterval.centeredMid (a : ℝ) (k : ℝ≥0) y) ∧ A.Fin' (FiltrationInterval.shiftedRest (a : ℝ) (k : ℝ≥0) y)

def IntervalCutDegreeAdd : Prop := ∀ (A : Arith) (d : Degree A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), HarderNarasimhan.IsIntegerLabel y ρ →
  d.D (FiltrationInterval.shiftedRest (a : ℝ) (k : ℝ≥0) y) + d.D (FiltrationInterval.centeredMid (a : ℝ) (k : ℝ≥0) y) = d.D y

def ExistsBestStep : Prop := ∀ (A : Arith) (d : Degree A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), A.Fin' y → HarderNarasimhan.IsIntegerLabel y ρ → 0 < k →
  ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ (k : ℝ) * -d.deg (y.step j) ≤ d.D (FiltrationInterval.centeredMid (a : ℝ) (k : ℝ≥0) y)

end AbcNumberFields.E.Steps

namespace AbcNumberFields.E.Steps

def W1_of : Prop := I1 → W1
def M2_of : Prop := MarkovOverPrimes → I1 → W1 → M2
def R2_of : Prop := R1 → R2
def NearNormalStepsOf : Prop := NormalTailLipschitz → NormalLawStepLength → NearNormalSteps
def NearNormalStepsModPrimeOf : Prop := NearNormalSteps → NearNormalStepsModPrime
def CC_of : Prop := WeightedCauchySchwarz → StepLengthBound → StepCongruenceComparison

end AbcNumberFields.E.Steps
