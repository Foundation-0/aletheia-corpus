import AbcConjecture.NumberFields.Effective.Homogenization.StatementWeights

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
def weightLeSubmodule (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (O K (fun _ : Tw' ι φ s => n)) :=
  restrictSupport K {a | wtN p n k τ a ≤ N}
def wEq (n k : ℕ) (τ : ι → ℝ) (N : ℕ) : Submodule K (O K (fun _ : Tw' ι φ s => n)) :=
  restrictSupport K {a | wtN p n k τ a = N}
open Classical in
def dehom (n : ℕ) (hn : 0 < n) : O K (fun _ : Tw' ι φ s => n) →ₐ[K] O K (fun _ : Tw' ι φ s => n) :=
  aeval fun v => if v = t0 n hn then 1 else X v
def placeTowerIndicator : Tw' ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
def tFrobeniusPower (n : ℕ) (hn : 0 < n) : O K (fun _ : Tw' ι φ s => n) := X (t0 n hn) ^ p ^ (n - 1)
def ptNu (n : ℕ) : Pt p (Tw' ι φ s) (O K (fun _ : Tw' ι φ s => n))
  | Sum.inr (Sum.inl u) => 1 + nuH p K n
  | l => uni p (fun _ : Tw' ι φ s => n) K l
end

def LargeWeight (n k : ℕ) : ℕ := 3 * homogenizationDegree n k * k ^ 3

def HomLaws : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (N N' : ℕ) (F G : O K (fun _ : Tw' ι φ s => n)),
  (F ∈ weightLeSubmodule p K n k τ N → G ∈ weightLeSubmodule p K n k τ N' → WeightHomogenisation p K n k hn τ (N + N') (F * G) = WeightHomogenisation p K n k hn τ N F * WeightHomogenisation p K n k hn τ N' G) ∧
  WeightHomogenisation (ι := ι) (φ := φ) (s := s) p K n k hn τ N' 1 = X (t0 n hn) ^ N' ∧
  WeightHomogenisation p K n k hn τ N (F + G) = WeightHomogenisation p K n k hn τ N F + WeightHomogenisation p K n k hn τ N G ∧
  (∀ c : K, WeightHomogenisation p K n k hn τ N (c • F) = c • WeightHomogenisation p K n k hn τ N F) ∧
  (F ∈ weightLeSubmodule p K n k τ N → WeightHomogenisation p K n k hn τ N F ∈ wEq p K n k τ N) ∧
  (∀ d : ℝ, F ∈ weightedDegreeLE p _ K 1 d → WeightHomogenisation p K n k hn τ N F ∈ weightedDegreeLE p _ K 1 (d + N / (p : ℝ) ^ (n - 1))) ∧
  (∀ d : ℝ, F ∈ weightedDegreeLE p _ K (placeTowerIndicator (ι := ι) (φ := φ) (s := s)) d → WeightHomogenisation p K n k hn τ N F ∈ weightedDegreeLE p _ K placeTowerIndicator d) ∧
  (∀ E : ℕ, F ∈ weightedDegreeLE p _ K (omH n k τ) E ↔ F ∈ weightLeSubmodule p K n k τ (p ^ (n - 1) * E)) ∧
  (G ∈ wEq p K n k τ N → WeightHomogenisation p K n k hn τ N (dehom K n hn G) = G)

def PhiLaws : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (P : O K (fun _ : ι => n)),
  homogenisingSubst (s := s) (φ := φ) p K n k τ P ∈ restrictSupport K {a | a (t0 n hn) = 0} ∧
  homogenisingSubst (s := s) (φ := φ) p K n k τ P ∈ weightedDegreeLE p _ K placeTowerIndicator 0 ∧
  (∀ d e : ℝ, P ∈ weightedDegreeLE p _ K 1 d → P ∈ weightedDegreeLE p _ K (fun l => (kap n k τ l : ℝ)) e →
    homogenisingSubst (s := s) (φ := φ) p K n k τ P ∈ weightedDegreeLE p _ K (omH n k τ) (e + (n - 1) * d) ∧
    homogenisingSubst (s := s) (φ := φ) p K n k τ P ∈ weightedDegreeLE p _ K 1 (n * d)) ∧
  ∀ U : MvPolynomial ι ℤ, homogenisingSubst (s := s) (φ := φ) p K n k τ (bar p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
    bar p _ K (MvPolynomial.map (Int.castRingHom K) (rename (Sum.inl : ι → Tw' ι φ s) U))

def RelPhi : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (WittVector.map (homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ).toRingHom (wittRelations p n ρ i)).coeff j =
    (bK p (JetTheory.Kb p) n (MaxSupportWeight (kap n k τ) (ρ i)) *
      aeval (ptNu p (JetTheory.Kb p) n) (hom (s := s) (kap n k τ) (MaxSupportWeight (kap n k τ) (ρ i)) (ρ i))).coeff j ∧
  dehom (JetTheory.Kb p) n hn ((rNew (s := s) p n k τ ρ u (Sum.inl i)).coeff j) =
    (aeval (ptNu p (JetTheory.Kb p) n) (hom (s := s) (kap n k τ) (MaxSupportWeight (kap n k τ) (ρ i)) (ρ i))).coeff j

def RelHomog : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : κ), ∀ j < n,
  (rNew (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈ wEq p (JetTheory.Kb p) n k τ (MaxSupportWeight (kap n k τ) (ρ i) * p ^ j)

def RelTransfer : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ c ∈ null₀ p (JetTheory.Kb p) n k (wittRelations p n ρ), ∀ A ∈ weightedDegreeLE p _ (JetTheory.Kb p) 1 k,
    homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ (c * A) ∈ weightedDegreeLE p _ (JetTheory.Kb p) (omH n k τ) (LargeWeight n k) ∧
    HomogenizeAtWeight p (JetTheory.Kb p) n k hn τ (LargeWeight n k) (homogenisingSubst (s := s) p (JetTheory.Kb p) n k τ (c * A)) ∈
      null₀ p (JetTheory.Kb p) n (kH k) (rNew (s := s) p n k τ ρ u) * weightedDegreeLE p _ (JetTheory.Kb p) 1 (2 * (LargeWeight n k : ℝ))

def InverseSeriesLaws : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (K : Type) [Field K] (kk : ℕ), ∀ j < n,
  (bK (ι := ι) (φ := φ) (s := s) p K n kk).coeff j ∈ weightLeSubmodule p K n k τ ((n - 1) * p ^ j) ⊓
    restrictSupport K {a : Mon (fun _ : Tw' ι φ s => n) | ∀ v, a v ≠ 0 → v.1.1 = tT ∧ 0 < v.1.2}

def WittMulBihomogeneous : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : ℕ), ∀ a ∈ (WittVector.wittMul p j).support, ∀ b : Fin 2,
  (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0

def RelTransferOf : Prop := HomLaws → PhiLaws → InverseSeriesLaws → WittMulBihomogeneous → RelPhi → RelHomog → RelTransfer

def PlaceTransfer : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (p : ℕ) [Fact p.Prime],
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, ∀ f, (u j f).totalDegree ≤ k → g j f ≤ k → ∀ A ∈ weightedDegreeLE p _ (JetTheory.Kb p) 1 k,
    homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ (PlacePowers p n u g j f * A) ∈
      weightedDegreeLE p _ (JetTheory.Kb p) (omH n k τ) (LargeWeight n k) ∧
    HomogenizeAtWeight p (JetTheory.Kb p) n k hn τ (LargeWeight n k) (homogenisingSubst (s := s) p (JetTheory.Kb p) n k τ (PlacePowers p n u g j f * A)) ∈
      (Submodule.span _ {HomogenisedPlaces (s := s) p n g j f} ⊔ null₀ p (JetTheory.Kb p) n (kH k) (rNew (s := s) p n k τ ρ u)) *
        weightedDegreeLE p _ (JetTheory.Kb p) 1 (2 * (LargeWeight n k : ℝ))

def OneDecomp : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ)
  (a G : ℕ), ∃ α β γ : O (JetTheory.Kb p) (fun _ : Tw' ι φ s => n),
    α ∈ weightedDegreeLE p _ _ 1 (2 * (a + G)) ∧ β ∈ weightedDegreeLE p _ _ 1 (2 * (a + G)) ∧ γ ∈ weightedDegreeLE p _ _ 1 (2 * (a + G)) ∧
    1 = tFrobeniusPower p _ n hn ^ a * α + bar p _ _ (X (qT j f 0)) ^ G * β +
      ((rNew (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) * γ

def BarCoeff : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), 0 < n → 1 ≤ k →
  ∀ (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : Rl' κ φ s),
  ((rNew (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      bar p _ (JetTheory.Kb p) (MvPolynomial.map (Int.castRingHom _) (rho' n k τ ρ u i)) ∧
    ((rNew (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈ null₀ p (JetTheory.Kb p) n (kH k) (rNew (s := s) p n k τ ρ u)

def PlaceTransferOf : Prop := HomLaws → PhiLaws → BarCoeff → PlaceTransfer

def ClaimNum : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card φ ≤ k → 0 < n → n ≤ k →
  ∀ (Qc : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → BlockC.CalcHyp s k Qc J z ρ u g τ γ →
  (∀ l, 0 ≤ τ l ∧ (kap n k τ l : ℝ) ≤ homogenizationDegree n k * τ l + 1 ∧ kap n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (homogenizationDegree n k : ℝ) * γ i + n * k ≤ StageDegree n k γ i ∧
    n * k + StageDegree n k γ i ≤ LargeWeight n k ∧ homogenisingTowerWeight n k * StageDegree n k γ i ≤ gam' k γ i) ∧
  4 * LargeWeight n k + 2 * k ≤ kH k

def ClaimOf : Prop := HomLaws → PhiLaws → RelTransfer → PlaceTransfer → OneDecomp → BarCoeff → ClaimNum → HKc

end AbcNumberFields.E.Homog
