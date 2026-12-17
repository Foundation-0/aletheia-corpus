/- Reading edition
Defines differential, geometric, approximation, and counting hypotheses and combines them
to derive bounds for nonsingular zeros and points with bounded integral coordinates.
-/

import Mathlib
import P.AdditionalResults.P.PfaffianChainsAndCountingBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PfaffianCounting

open Filter Topology Set

noncomputable section

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def coordWeight (v : ι → hasGraphSizeBound ι) (f : hasGraphSizeBound ι) : hasGraphSizeBound ι := ∑ j, v j * partialDeriv j f
def Condition (f : hasGraphSizeBound ι) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def IsIntegralCurve (v : ι → hasGraphSizeBound ι) (s : hasGraphSizeBound ι) (γ : ℝ → ι → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, s (γ t) ≠ 0 ∧ HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t
def HasBoundedPartials (α : ℕ) (L : List (hasGraphSizeBound ι)) : Prop := ∀ φ ∈ L, Condition φ ∧ ∀ j, partialDeriv j φ ∈ W L ^ α
end
def pull {ι κ : Type} (e : ι → κ) (f : hasGraphSizeBound ι) : hasGraphSizeBound κ := fun x => f (x ∘ e)

structure SchemeClass (c : ℕ) where
  ok : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℕ → List (hasGraphSizeBound ι) → Prop
  two : 2 ≤ c
  out : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ} {L : List (hasGraphSizeBound ι)}, ok S L →
    16 ≤ S ∧ Fintype.card ι ≤ S ∧ HasBoundedPartials S L ∧ (∀ S', S ≤ S' → ok S' L) ∧
    ok (ι := Option (ι ⊕ ι)) (2 * S + 1) (L.map (pull (some ∘ .inl)) ++ L.map (pull (some ∘ .inr))) ∧
    ∀ (H : ι → hasGraphSizeBound ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ weightedSimplex H p) →
      P.card ≤ slotDegree c S

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def Scheme2 {c : ℕ} (K : SchemeClass c) {A : Type} (S : ℕ) (L : List (hasGraphSizeBound ι)) (H : ι → hasGraphSizeBound ι) (freeIndices : Finset ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  K.ok S L ∧ (∀ i, H i ∈ W L ^ S) ∧ ∀ a ∈ P, (∀ i, i ∉ freeIndices → H i (pt a) = 0) ∧ weightedSimplex H (pt a)
def Control {A μ : Type} [Fintype μ] (S : ℕ) (L : List (hasGraphSizeBound ι)) (F : μ → hasGraphSizeBound ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  Fintype.card μ ≤ S ∧ (∀ l, F l ∈ W L ^ S) ∧ ∀ a ∈ P, ∀ l, |F l (pt a)| < 1
end
def IsLargeSubset {A : Type} (K : ℝ) (P P' : Finset A) : Prop := P' ⊆ P ∧ (P.card : ℝ) ≤ K * P'.card
def NearLowDimensionalSubspace {A μ : Type} (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ V : Submodule ℝ (μ → ℝ), Module.finrank ℝ V ≤ r ∧ ∀ a ∈ P, ∃ v ∈ V, ∀ l, |y a l - v l| ≤ ε

def ThetaAlgebraicityFromTorsion : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (hasGraphSizeBound ι)) (α D : ℕ),
    (∀ D', D ≤ D' → W L ^ D ≤ W L ^ D') ∧ (∀ L', W L ^ D ≤ W (L ++ L') ^ D ∧ W L' ^ D ≤ W (L ++ L') ^ D) ∧
    (∀ (κ : Type) (e : ι → κ), ∀ f ∈ W L ^ D, pull e f ∈ W (L.map (pull e)) ^ D) ∧
    (∀ φ, ∀ f ∈ W (φ :: L) ^ D, ∃ f' ∈ W (L.map (pull some)) ^ D, ∀ x, f x = f' fun o => o.elim (φ x) x) ∧
    (∀ G : MvPolynomial ι ℝ, G.totalDegree ≤ D → (fun x => MvPolynomial.eval x G) ∈ W L ^ D) ∧
    (∀ (v : ι → hasGraphSizeBound ι) (f : hasGraphSizeBound ι) x, coordWeight v f x = fderiv ℝ f x fun j => v j x) ∧
    (IsPfaffianChain α L → HasBoundedPartials α L ∧ (∀ α', α ≤ α' → IsPfaffianChain α' L) ∧ (∀ L', IsPfaffianChain α L' → IsPfaffianChain α (L ++ L')) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : ι → κ), IsPfaffianChain α (L.map (pull e))) ∧
    (HasBoundedPartials α L → (∀ f ∈ W L ^ D, Condition f ∧ ∀ j, partialDeriv j f ∈ W L ^ (D + α)) ∧
      ∀ (H : ι → hasGraphSizeBound ι) (a : ι), (∀ i, i ≠ a → H i ∈ W L ^ D) → ∃ v : ι → hasGraphSizeBound ι,
        (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → coordWeight v (H i) = 0) ∧
        ∀ f x, (weightedSimplex (Function.update H a f) x ↔ coordWeight v f x ≠ 0))) ∧
  (∀ (A B : Type) (P : Finset A) (Q : Finset B) (r : A → B → Prop), (∀ a ∈ P, ∃ b ∈ Q, r a b) → P.Nonempty →
    ∃ b ∈ Q, ∃ P', IsLargeSubset Q.card P P' ∧ ∀ a ∈ P', r a b) ∧
  ∀ a b x y : ℕ, slotDegree a (slotDegree b x) = slotDegree (a + b) x ∧ (a ≤ b → x ≤ y → slotDegree a x ≤ slotDegree b y) ∧ (16 ≤ x → x ^ 4 ≤ 2 ^ x)

def SegmentOutputBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → hasGraphSizeBound ι), (∀ j, Condition (v j)) →
    (∀ (s : hasGraphSizeBound ι) (γ γ' : ℝ → ι → ℝ) (a b : ℝ), Condition s → IsIntegralCurve v s γ a b → IsIntegralCurve v s γ' a b → γ b = γ' b → a ≤ b → γ a = γ' a) ∧
    ∀ (κ : Type) [Fintype κ] (h : κ → hasGraphSizeBound ι) (f : hasGraphSizeBound ι) (P : Finset (ι → ℝ)), (∀ k, Condition (h k)) → Condition f →
      Bornology.IsBounded {x | ∀ k, 0 < h k x} → (∀ x, (∀ k, 0 < h k x) → coordWeight v f x ≠ 0) → (∀ p ∈ P, ∀ k, 0 < h k p) →
      ∃ η, 0 < η ∧ ∀ p ∈ P, ∃ (γ : ℝ → ι → ℝ) (a b : ℝ), a < 0 ∧ 0 < b ∧ γ 0 = p ∧ IsIntegralCurve v (coordWeight v f) γ a b ∧
        (∀ t ∈ Ioo a b, ∀ k, η < h k (γ t)) ∧ ∀ t, t = a ∨ t = b → ∃ k, h k (γ t) = η ∧ coordWeight v (h k) (γ t) ≠ 0

def boundedAlgField (N q D B : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (hasGraphSizeBound ι)) (H : ι → hasGraphSizeBound ι) (P : Finset (ι → ℝ)),
    Fintype.card ι = N → L.length = q → IsPfaffianChain D L → (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ weightedSimplex H p) → P.card ≤ B
def FiniteDegreeClosureCardBound : Prop := ∀ N D : ℕ, boundedAlgField N 0 D ((2 * (N + 1) * (D + 1)) ^ ((N + 1) * N))
def ChainLengthReduction : Prop := ∀ N q D B : ℕ, boundedAlgField (N + 1) q (4 * (N + 2) * (D + 1)) B → boundedAlgField N (q + 1) D (6 * (N + 1) * B)

def InteriorTaylorBounds : Prop :=
  ∀ (κ : ℕ) (φ : ℕ → ℝ → ℝ) (lam : ℝ), 0 < lam → lam ≤ 1 → (∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t) →
    (∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) →
    ((∀ t ∈ Ioo (-lam) lam, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-lam) lam, φ (κ + 2) t ≤ 1) → ∀ t, |t| ≤ lam / 2 →
      (∀ i ≤ κ + 1, |φ i t| * lam ^ i ≤ 2 ^ ((κ + 5) ^ 2)) ∧
      |φ 0 0 - ∑ i ∈ Finset.range (κ + 1), φ i t * (-t) ^ i / i.factorial| ≤ 2 ^ ((κ + 5) ^ 2) * (|t| / lam) ^ (κ + 1)

def UniformApproximationBound2 : Prop :=
  ∀ (c : ℕ) (K : SchemeClass c) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (hasGraphSizeBound ι)) (H : ι → hasGraphSizeBound ι)
    (freeIndices : Finset ι) (F : μ → hasGraphSizeBound ι) (pt : A → ι → ℝ) (P : Finset A), Scheme2 K S L H freeIndices pt P → Control S L F pt P →
    freeIndices.Nonempty → κ < S → 0 < ρ → ρ ≤ 1 / 2 → P.Nonempty →
    ∃ (L' : List (hasGraphSizeBound (Option (ι ⊕ ι)))) (H' : Option (ι ⊕ ι) → hasGraphSizeBound (Option (ι ⊕ ι))) (activeIndices : Finset (Option (ι ⊕ ι)))
      (F' : Fin (κ + 1) × μ → hasGraphSizeBound (Option (ι ⊕ ι))) (hRangeIff2 : A → Option (ι ⊕ ι) → ℝ) (P' : Finset A),
      IsLargeSubset (slotDegree 2 S / ρ ^ 2) P P' ∧ Scheme2 K (2 ^ S) L' H' activeIndices hRangeIff2 P' ∧ Control (2 ^ S) L' F' hRangeIff2 P' ∧ activeIndices.card + 1 = freeIndices.card ∧
      ∀ a ∈ P', ∃ b : Fin (κ + 1) → ℝ, ∑ i, |b i| ≤ slotDegree 2 S ∧
        ∀ l, |F l (pt a) - ∑ i, b i * F' (i, l) (hRangeIff2 a)| ≤ slotDegree 2 S * ρ ^ (κ + 1)

def LocalIntegrality2 : Prop :=
  ∀ (c : ℕ) (K : SchemeClass c) (m : ℕ) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (hasGraphSizeBound ι)) (H : ι → hasGraphSizeBound ι)
    (freeIndices : Finset ι) (F : μ → hasGraphSizeBound ι) (pt : A → ι → ℝ) (P : Finset A), Scheme2 K S L H freeIndices pt P → Control S L F pt P →
    freeIndices.card = m → κ < S → 0 < ρ → ρ ≤ 1 / 2 → ∃ P', IsLargeSubset (slotDegree (m + c) S ^ (m + 1) / ρ ^ (2 * m)) P P' ∧
      NearLowDimensionalSubspace ((κ + 1) ^ m) ((2 * slotDegree (m + c) S) ^ m * ρ ^ (κ + 1)) (fun a l => F l (pt a)) P'

def DeterminantCriterion : Prop :=
  ∀ (A μ : Type) [Fintype μ] (r : ℕ) (ε U : ℝ) (y : A → μ → ℝ) (w : μ → ℝ) (P : Finset A), NearLowDimensionalSubspace r ε y P →
    2 * r ≤ Fintype.card μ → 0 < Fintype.card μ → (∀ l, 1 ≤ w l ∧ w l ≤ U) →
    (∀ a ∈ P, ∀ l, |y a l| ≤ 1 ∧ ∃ k : ℤ, y a l * w l = k) → ε * (4 * Fintype.card μ * U) ^ 2 < 1 →
      ∃ c : μ → ℝ, c ≠ 0 ∧ ∀ a ∈ P, ∑ l, c l * y a l = 0

def GramDeterminantAndGenerationBounds : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : hasGraphSizeBound ι) (freeIndices : Finset ι) (P : Finset (ι → ℝ)) (δ : ℝ), Condition g →
    (∀ x, 0 ≤ g x) → 0 < δ → (∀ p ∈ P, g p = 0 ∧ ∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ freeIndices, x i = p i) → x = p) →
      ∃ (c : ι → ℝ) (pt : (ι → ℝ) → ι → ℝ), ∀ p ∈ P, dist (pt p) p < δ ∧ (∀ i, i ∉ freeIndices → partialDeriv i g (pt p) = c i) ∧
        weightedSimplex (fun i x => if i ∈ freeIndices then x i else partialDeriv i g x - c i) (pt p)

def vanishingRelations {ι : Type} (D : ℕ) (J : Finset ι) (P : Finset (ι → ℝ)) : Prop :=
  ∃ G : MvPolynomial ι ℝ, G ≠ 0 ∧ G.totalDegree ≤ D ∧ (∀ i ∈ G.vars, i ∈ J) ∧ ∀ p ∈ P, MvPolynomial.eval p G = 0

def LargeSubsetVanishingRelations : Prop :=
  ∀ (c : ℕ) (K : SchemeClass c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (hasGraphSizeBound ι)) (g : hasGraphSizeBound ι) (freeIndices : Finset ι) (l : ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → (∀ x, 0 ≤ g x) → 1 ≤ T → l ∉ freeIndices → 1 ≤ e →
    (2 * e) ^ (freeIndices.card + 1) ^ 2 ≤ S →
    (∀ p ∈ P, g p = 0 ∧ (∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ freeIndices, x i = p i) → x = p) ∧
      ∀ i ∈ insert l freeIndices, |p i| ≤ T ∧ ∃ k : ℤ, p i = k) →
      ∃ P', IsLargeSubset (slotDegree (freeIndices.card + c + 3) S * T ^ (8 * (freeIndices.card + 1 : ℝ) ^ 2 / e)) P P' ∧
        vanishingRelations ((2 * e) ^ (freeIndices.card + 1)) (insert l freeIndices) P'

def IntegerCoordinateZeroCountBound : Prop :=
  ∀ (c : ℕ) (K : SchemeClass c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (hasGraphSizeBound ι)) (g : hasGraphSizeBound ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ EquivariantBasisChanges g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ slotDegree (Λ.card + c + 9) S * T ^ (1 / (S : ℝ))

structure PreliminaryHeightHypotheses : Prop where
  alg : ThetaAlgebraicityFromTorsion
  exit : SegmentOutputBound
  explicit_cardinality_bound_at_zero : ThetaAlgebraicityFromTorsion → FiniteDegreeClosureCardBound
  chain_length_step : ThetaAlgebraicityFromTorsion → SegmentOutputBound → ChainLengthReduction
  zero_bound3 : ThetaAlgebraicityFromTorsion → FiniteDegreeClosureCardBound → ChainLengthReduction → HasZeroCountBound
  lan : InteriorTaylorBounds
  step : ThetaAlgebraicityFromTorsion → SegmentOutputBound → InteriorTaylorBounds → UniformApproximationBound2
  auxiliary_bound_of_function_estimate : ThetaAlgebraicityFromTorsion → UniformApproximationBound2 → LocalIntegrality2
  det : DeterminantCriterion
  reg : GramDeterminantAndGenerationBounds
  hyp : ThetaAlgebraicityFromTorsion → LocalIntegrality2 → DeterminantCriterion → GramDeterminantAndGenerationBounds → LargeSubsetVanishingRelations
  theta_of_torsion : ThetaAlgebraicityFromTorsion → GramDeterminantAndGenerationBounds → LargeSubsetVanishingRelations → IntegerCoordinateZeroCountBound
  left_independent_input_proof : ThetaAlgebraicityFromTorsion → HasZeroCountBound → IntegerCoordinateZeroCountBound → SmallPointGapAndCounting

theorem cases_of_input_bound (l : PreliminaryHeightHypotheses) : HasZeroCountBound ∧ SmallPointGapAndCounting ∧ IntegerCoordinateZeroCountBound :=
  have k := l.zero_bound3 l.alg (l.explicit_cardinality_bound_at_zero l.alg) (l.chain_length_step l.alg l.exit)
  have c := l.theta_of_torsion l.alg l.reg (l.hyp l.alg (l.auxiliary_bound_of_function_estimate l.alg (l.step l.alg l.exit l.lan)) l.det l.reg)
  ⟨k, l.left_independent_input_proof l.alg k c, c⟩

end

end PfaffianCounting
