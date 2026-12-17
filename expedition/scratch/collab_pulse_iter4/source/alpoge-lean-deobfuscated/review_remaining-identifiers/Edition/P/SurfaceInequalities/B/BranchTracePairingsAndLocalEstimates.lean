/- Reading edition
Defines trace pairings at branch values, valuation norms and divided difference
determinants, then packages linearity, norm comparison and two local estimates.
-/

import P.SurfaceInequalities.U.UniformFrameSplitSlopeBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped NNReal Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k)

def translateWitt (φ : K) : k[X] := Classical.epsilon fun p => aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K φ

def indexWeight : ℕ := finrank k⟮X.x⟯ K

def exists_conjugating : K := ∏ i, (X.x - algebraMap k K (b i))

structure GoodReductionData : Prop where
  inj : Function.Injective b
  two : 2 ≤ s
  ramificationIndex : ∀ y : Place5 k K, y.OrderAtLeast3 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b
  inf : ∀ y : Place5 k K, y.OrderAtLeast3 (-1) X.x

def taylorGaussNorm (p : k[X]) (c : k) (ρ : ℝ) : ℝ := ⨆ j, v ((taylor c p).coeff j) * ρ ^ j

def auxiliaryImage (w : ℕ) (φ : K) (c : k) (ρ : ℝ) : ℝ :=
  (⨆ i : Fin (indexWeight X), taylorGaussNorm v (translateWitt X ((φ * exists_conjugating X b ^ w) ^ (i.1 + 1))) c ρ ^ (1 / (i.1 + 1 : ℝ))) *
    (ρ / ∏ j, max ρ (v (c - b j))) ^ w

def maxPairwiseEqualityExponent (w : ℕ) (φ : K) : ℝ := ⨆ π : Fin s × Fin s, auxiliaryImage v X b w φ (b π.1) (v (b π.1 - b π.2))

def pair2 (u : Fin s → k) (φ : K) : k :=
  ∑ i, u i * (translateWitt X (φ * exists_conjugating X b)).eval (b i) / ∏ j ∈ Finset.univ.erase i, (b i - b j)

def dividedDifference4 (u : Fin s → k) (π : Fin s × Fin s) : k := (u π.1 - u π.2) / (b π.1 - b π.2)

def logSupDividedDifferenceDet (u : Fin r → Fin s → k) (n : ℕ) : ℝ := Real.log (⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
  v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det)

abbrev dim (g w : ℕ) : ℕ := (2 * w - 1) * (g - 1)

def LocalCondition2 (w : ℕ) {n : ℕ} (e : Fin n → K) (δ : ℝ) : Prop := Submodule.span k (.range e) = X.R w 0 ∧ ∀ a : Fin n → k,
  (⨆ i, v (a i)) ≤ Real.exp δ * maxPairwiseEqualityExponent v X b w (∑ i, a i • e i) ∧ maxPairwiseEqualityExponent v X b w (∑ i, a i • e i) ≤ Real.exp δ * ⨆ i, v (a i)

def linearCombinations (A : Set K) : Set K :=
  {φ | ∃ (n : ℕ) (c : Fin n → k) (q : Fin n → K), (∀ i, q i ∈ A ∧ v (c i) ≤ 1) ∧ φ = ∑ i, c i • q i}

def localContribution2 (q : k) : ℝ := max 0 (-Real.log (v q))

section

variable {g : ℕ} (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k) (ν : ℕ)

def quadraticMultiplierSet : Set K := {η | η ∈ linearCombinations v (.range (G 2)) ∧ ∀ j, η * G (2 * n₀ + n₁ - 1) j ∈ linearCombinations v
  ({φ | ∃ i i' l, φ = (G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l} ∪
    {φ | ∃ (i : Fin (dim g 2)) (l : _), ν ≤ i ∧ φ = G 2 i * G (2 * n₀ + n₁ - 1) l} ∪
    .range fun i => q • G (2 * n₀ + n₁ + 1) i)}

structure ApproximationCondition (u : Fin r → Fin s → k) (δ θ : ℝ) : Prop where
  ne : q ≠ 0
  controlled_approx_of_same_point : ∀ w ∈ ({2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1} : Finset ℕ), LocalCondition2 v X b w (G w) δ
  op : ∀ η ∈ quadraticMultiplierSet v X n₀ n₁ G q ν, ∀ a, v (pair2 X b (u a) η) ≤ Real.exp θ

end

def ForAllBranchFrames (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (_ : Frame Ω F)
    (_ : Valuation Ω ℝ≥0) (s : ℕ), (Fin s → Ω) → Prop) : Prop :=
  holdsForAllPlaces fun L Ω F _ _ _ _ _ _ X β => 2 ≤ genus2 Ω F → ∀ (s : ℕ) (b : Fin s → Ω), GoodReductionData X b → p L Ω F X β s b

def TracePairingAndDerivation : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K) (s : ℕ)
  (b : Fin s → k), GoodReductionData X b → (∀ u, ∃ ξ : K →ₗ[k] k, ∀ η ∈ X.R 2 0, ξ η = pair2 X b u η) ∧
    ∀ (d : Derivation ℤ k k) a, ExtendsDerivation d a → ∀ η ∈ X.R 2 0, derivationResidueSum X a η = -pair2 X b (fun i => d (b i)) η

def BranchNormAgreement : Prop := ForAllBranchFrames fun _ _ _ _ _ _ _ _ X β _ b => ∀ w : ℕ, 0 < w → ∀ φ ∈ X.R w 0,
  maxPairwiseEqualityExponent (fun a => β a) X b w φ = gaussSupNorm X w β φ

def LocalMinorBound : Prop := ForAllBranchFrames fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω), (∀ a, ∀ η ∈ X.R 2 0, ξ a η = pair2 X b (u a) η) →
    PolynomialEstimates L X β ξ ((2 * genus2 Ω F - 2) * logSupDividedDifferenceDet (fun a => β a) b u r)

def RefinedLocalMinorBound : Prop := ∀ g : ℕ, ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℝ,
  ForAllBranchFrames fun L Ω F _ _ _ _ _ X β s b => genus2 Ω F = g → ∀ (r ν : ℕ) (u : Fin r → Fin s → Ω)
    (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω) (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ →
    (∀ a, ∀ η ∈ X.R 2 0, ξ a η = pair2 X b (u a) η) → ApproximationCondition (fun a => β a) X b n₀ n₁ G q ν u δ θ →
      PolynomialEstimates L X β ξ ((2 * g - 2) * (θ + logSupDividedDifferenceDet (fun a => β a) b u r - logSupDividedDifferenceDet (fun a => β a) b u 1) +
        3 * ν * localContribution2 (fun a => β a) q + A * δ)

def LocalData : Prop := TracePairingAndDerivation ∧ BranchNormAgreement ∧ LocalMinorBound ∧ RefinedLocalMinorBound

end ArithmeticCore.BogomolovMiyaokaYauTheory
