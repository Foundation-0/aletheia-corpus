module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.TorusTowers
open MvPolynomial NumberField AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def InLattice {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def LatticeGain {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ) (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, InLattice q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def IsTangent {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) : Prop :=
  (∀ a b, V a (.inl b) = if a = b then 1 else 0) ∧ ∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0

def TorusAt (K k g κ m T : ℕ) : Prop :=
  ∀ (s r X : ℕ) (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (J : ℝ), 0 < s → 0 < r → s + r ≤ K → 2 ≤ X → (∀ i, Small X g (ρ i) ∧ aeval x (ρ i) = 0) →
    aeval x (AbcNumberFields.V.Four.jacobian ρ) ≠ 0 → (∀ l, x l ≠ 0) → IsTangent ρ x V → T * Real.log X ≤ J →
    ∑ l, Height.logHeight₁ (x l) ≤ K * J → LatticeGain x V (J / k) → Rel κ m J fun i => x (.inl i)

def nextLog (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def TorusWith : Prop := ∀ K k L m : ℕ, 0 < k → k ≤ 2 ^ L →
  TorusAt K k (2 ^ 2 ^ L) (2 ^ 2 ^ nextLog K k L) m ((m + 2) ^ 2 ^ 2 ^ nextLog K k L)

def HasArcs {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ) (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def symbolSize (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def Symbols : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ symbolSize d ∧
  (∀ i, Small 2 (symbolSize d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → LinearIndependent ℚ v.row →
    HasArcs ξ (charCoeff d x₀) v →
    LatticeGain (fun i : {i // aeval (charCoeff d x₀) (ξ i) ≠ 0} => aeval (charCoeff d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (charCoeff d x₀) (pderiv l (ξ i)) * v b l)
      (s * (AbcVojtaHyperbolicity.ht x₀ - AbcVojtaHyperbolicity.normalizedLogRadical x₀ - Real.log |(discr F : ℝ)| / d) - symbolSize d)

end AbcNumberFields.TorusTowers
