import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.FieldStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField
open AbcNumberFields.UniformInequality (lh)
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree homogenisationEta kap kH scH homogenisingTowerWeight tau' gam' pl' iQ)

def HouseLaws : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ logNorm x ∧ logNorm x ≤ lh x ∧ logNorm (x * y) ≤ logNorm x + logNorm y

def WeightLaws : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (homogenizationDegree n k : ℝ) * τ l ≤ kap n k τ l ∧ kap n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : Tw' ι Unit s, 0 ≤ homogenisedWeights (s := s) n k τ u l ∧ homogenisedWeights (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, homogenisedWeights (s := s) n k τ u (qT j () 1) = kap n k τ (u j) * homogenisingTowerWeight n k

def PrePlaces : Prop := HouseLaws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
  (∀ j < s, g j ≤ kH k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ mulProdPlaceValues s z u M ∧ logNorm (z (u j)) ≤ scH k * J / 4 ∧
    0 ≤ gam' k γ j ∧ gam' k γ j + 1 / (kH k : ℝ) ≤ g j * (logNorm (z (u j)) / (scH k * J)) ∧ γ j ≤ (k : ℝ) ^ 2 / 4) ∧
  mulProdPlaceValues s z u M ≠ 0 ∧ logNorm (mulProdPlaceValues s z u M) ≤ kH k * (scH k * J)

def ValNumbers : Prop := ThresholdLaws → ∀ (F : Type) [Field F] [NumberField F] (k Q' q : ℕ) (J : ℝ), 1 ≤ k →
  threshold ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2) F ≤ J → q.Prime → (q : ℝ) ≤ 2 * (scH k * J) ^ 10 →
  0 < J ∧ 0 < Real.log q ∧ (kH k : ℝ) * (Q' + 1) * Real.log q ≤ scH k * J ∧ Real.log q ≤ homogenisationEta k * J ∧
    Q' * Real.log q ≤ scH k * J ∧ Q' * Real.log (3 + radius F) ≤ scH k * J

def OriginalTowerValuesSmall : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ homogenisationEta k * J → (∀ l, lh (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, homogenisedDenominatorExp (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤ homogenisedWeights (s := s) n k τ u (Sum.inl l) * (scH k * J) ∧
    Q' * (lh (homogenisedNumerators (s := s) n k q J z u c (Sum.inl l)) - homogenisedDenominatorExp (s := s) n k q J τ z u (Sum.inl l) * Real.log q) ≤
      scH k * J) ∧
  homogenisedDenominatorExp (s := s) n k q J τ z u tT * Real.log q ≤ homogenisedWeights (s := s) n k τ u tT * (scH k * J) ∧
    Q' * (lh (homogenisedNumerators (s := s) n k q J z u c tT) - homogenisedDenominatorExp (s := s) n k q J τ z u tT * Real.log q) ≤ scH k * J

def QuotientTowerValuesSmall : Prop := HouseLaws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ homogenisationEta k * J → Q' * Real.log q ≤ scH k * J → (∀ l, lh (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    homogenisedDenominatorExp (s := s) n k q J τ z u (qT j () a) * Real.log q ≤ homogenisedWeights (s := s) n k τ u (qT j () a) * (scH k * J) ∧
    Q' * (lh (homogenisedNumerators (s := s) n k q J z u c (qT j () a)) - homogenisedDenominatorExp (s := s) n k q J τ z u (qT j () a) * Real.log q) ≤
      scH k * J

def RemainderTowerValuesSmall : Prop := HouseLaws → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ homogenisationEta k * J → Q' * Real.log q ≤ scH k * J → Q' * Real.log (3 + radius F) ≤ scH k * J →
    (∀ l, lh (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (iQ n k q J + expo q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ radius F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    homogenisedDenominatorExp (s := s) n k q J τ z u (qT j () a) * Real.log q ≤ homogenisedWeights (s := s) n k τ u (qT j () a) * (scH k * J) ∧
    Q' * (lh (homogenisedNumerators (s := s) n k q J z u c (qT j () a)) - homogenisedDenominatorExp (s := s) n k q J τ z u (qT j () a) * Real.log q) ≤
      scH k * J

def RelSlow : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Qc Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J → Q' + 1 ≤ Qc →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, SlowOver k Qc J (ρ i)) →
  ∀ i : Rl' κ Unit s, SlowOver (kH k) Q' (scH k * J) (relH n k τ (relWeight n k τ ρ) ρ u i)

def RelVanish : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : Rl' κ Unit s,
    aeval (fun l => (homogenisedNumerators n k q J z u c l : F) / (q : F) ^ homogenisedDenominatorExp n k q J τ z u l) (relH n k τ (relWeight n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, homogenisedNumerators n k q J z u c (placeTower (ι := ι) s j) = z (u j)

def MapHom : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R') (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (homR (s := s) w E U) = homR (s := s) w E (MvPolynomial.map σ U)

def MapWeight : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (kap n k τ) a ≤ relWeight n k τ ρ i) ∧
    relWeight n k τ ρ i ≤ (n + 1) * k ^ 3

end AbcNumberFields.DegreeFree.Homog
