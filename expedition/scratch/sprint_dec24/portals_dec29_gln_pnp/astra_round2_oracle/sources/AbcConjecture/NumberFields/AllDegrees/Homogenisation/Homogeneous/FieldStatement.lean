import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.Defs

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree kap kH scH homogenisingTowerWeight tau' gam' pl' iQ)

def radius (F : Type) [Field F] [NumberField F] : ℝ := 2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDisc F)

def DivisionWithSmallRemainder : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ radius F * w (u : F)

def HomogenisedHypotheses : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
  (∀ l, 0 ≤ τ l) ∧ (∀ l, 0 ≤ homogenisedWeights (s := s) n k τ u l ∧ homogenisedWeights (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, g j ≤ kH k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ mulProdPlaceValues s z u M ∧ logNorm (z (u j)) ≤ scH k * J / 4 ∧
    0 ≤ gam' k γ j ∧ gam' k γ j + 1 / (kH k : ℝ) ≤ g j * (logNorm (z (u j)) / (scH k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  mulProdPlaceValues s z u M ≠ 0 ∧ logNorm (mulProdPlaceValues s z u M) ≤ kH k * (scH k * J)

def HomogenisedPointBounds : Prop := ThresholdLaws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (n s k : ℕ),
  Fintype.card ι ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F),
    threshold ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    q.Prime → (q : ℝ) ≤ 2 * (scH k * J) ^ 10 →
    (∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (iQ n k q J + expo q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ radius F * w (z (u j) : F)) →
  (∀ l : Tw' ι Unit s, homogenisedDenominatorExp n k q J τ z u l * Real.log q ≤ homogenisedWeights n k τ u l * (scH k * J) ∧
    Q' * (lh (homogenisedNumerators n k q J z u c l) - homogenisedDenominatorExp n k q J τ z u l * Real.log q) ≤ scH k * J) ∧
  (kH k : ℝ) * (Q' + 1) * Real.log q ≤ scH k * J

def HomogenisedRelationsVanish₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Qc Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
    (c : ℕ → 𝓞 F), 0 < J → Q' + 1 ≤ Qc → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ i, SlowOver k Qc J (ρ i) ∧ eval z (ρ i) = 0) → q.Prime →
  (∀ i : Rl' κ Unit s, SlowOver (kH k) Q' (scH k * J) (relH n k τ (relWeight n k τ ρ) ρ u i) ∧
    aeval (fun l => (homogenisedNumerators n k q J z u c l : F) / (q : F) ^ homogenisedDenominatorExp n k q J τ z u l) (relH n k τ (relWeight n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, homogenisedNumerators n k q J z u c (placeTower (ι := ι) s j) = z (u j)

def MapRel : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ i : Rl' κ Unit s, MvPolynomial.map σ (relH n k τ (relWeight n k τ ρ) ρ u i) =
      relH n k τ (relWeight n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u i) ∧
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (kap n k τ) a ≤ relWeight n k τ ρ i) ∧
    relWeight n k τ ρ i ≤ (n + 1) * k ^ 3

end AbcNumberFields.DegreeFree.Homog
