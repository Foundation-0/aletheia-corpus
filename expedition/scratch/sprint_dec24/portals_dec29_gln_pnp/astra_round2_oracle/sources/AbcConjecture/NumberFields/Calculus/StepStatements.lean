import AbcConjecture.NumberFields.Calculus.Templates
import AbcConjecture.NumberFields.Calculus.RelativeDimensionStatements
import AbcConjecture.NumberFields.Calculus.GridStatement
import AbcConjecture.NumberFields.Calculus.IndexLocalityStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def IndexFitsDatum (x : Idx ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eC k / k ≤ mainTowerWeight x l ∧ (mainTowerWeight x l : ℝ) ≤ τ l + eC k / k + 3 / szC k) ∧
  (∀ i : Fin s, γ i + 2 * eC k ≤ stageCutParameter x i)

open Classical in
def Gap (x : Idx ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, cutLetterExponent k s (i + 1) (stageCutParameter x i) + cC k s (i + 1) * eC k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * placeExponent k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * placeExponent k s (i + 1) (x.2.2.1 i f) ≤ cC k s (i + 1) * (k : ℝ) ^ 2 / 3)

def Fit (x : Idx ι φ s k) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) : Prop :=
  IndexFitsDatum x g τ γ ∧ Gap x (fun i f => lp (eval z (u i f)) / J)

def Cong (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def newS (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → O (JetTheory.Kb p) fun _ : ι => n) (j : ℕ) : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : ι => n) :=
  weightedDegreeLE p _ _ 1 k ⊓ weightedDegreeLE p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ null₀ p _ n k r ⊔ null p _ n k r τ γ U j) * weightedDegreeLE p _ _ 1 k
end

def CountExceedsError : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  rB k s s / szC k < (thC k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧ 0 < thC k s ∧ 2 ≤ thC k s * szC k ∧
  nuC k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → gB d n k s < szC k ∧
    (k + 1 : ℝ) * Real.log ((gB d n k s + 2) * (k + 1)) + 2 ≤ eC k / k * szC k ∧
    (k + 2) ^ (2 * k + 2) * ((gB d n k s + 2) ^ k + 8) ≤ szC k) ∧
  (4 * k ^ 2 + 2 * k + 1) * k ≤ szC k ∧
  (k : ℝ) * Real.log (szC k) + k * Real.log (k + 1) + 2 ≤ szC k / (12 * (k : ℝ) ^ 3)

def TemplatesWellFormed : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  k < szC k ∧ ∀ x : Idx ι φ s k, (indexedTemplate ι κ φ n s k x).IsWellFormedTemplate

def C8f : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (dpt : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ dpt j f ∧ dpt j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * dpt j f) →
    ∃ x : Idx ι φ s k, IndexFitsDatum x g τ γ ∧ Gap x (fun i f => dpt i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (szC k : ℝ) ≤ dpt i f)

def C8s : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → Slow k Q J F →
  lp (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def C8v : Prop := C8s → CountExceedsError → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι φ s k), (((Q + 1) * szC k : ℕ) : ℝ) ≤ J →
    CalcHyp s k ((Q + 1) * szC k) J z ρ u g τ γ → IndexFitsDatum x g τ γ →
    (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 1 / (szC k : ℝ) ≤ lp (eval z (u i f)) / J) →
    (indexedTemplate ι κ φ n s k x).Val Q J (yv (s := s) (k := k) n z ρ u)

def C8b : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * szC k : ℕ) : ℝ) ≤ J → CalcHyp s k ((Q + 1) * szC k) J z ρ u g τ γ →
    ∃ x : Idx ι φ s k, (indexedTemplate ι κ φ n s k x).Val Q J (yv (s := s) (k := k) n z ρ u) ∧ Fit x J z u g τ γ

def C9 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ),
    IndexFitsDatum x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    szC k < p → (szC k : ℝ) ≤ N → N ^ 3 ≤ p → Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (mC k s (i + 1) N) → O (JetTheory.Kb p) (fun _ : ι => n)),
      (∀ a, P a ∈ newS p n k (fun c => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c)) τ γ
          (fun j f => bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : O (JetTheory.Kb p) (templateDepth ι κ φ n s), R ∈ weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i)) (muC k s (i + 1) * N) →
        R ∈ weightedDegreeLE p _ _ 1 (nuC k s (i + 1) * N) →
        ∃ h : (∏ a, emb (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N,
          (⟨_, h⟩ : PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N) ∈ WordSpace₂ p (templateDepth ι κ φ n s) N y' (Kw κ n x i)

def RulesAtCongruentValuation : Prop := C1 → C1f → C2 → CountExceedsError → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : Idx ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ) (dp : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    szC k < p → (szC k : ℝ) ≤ N → N ^ 3 ≤ p → Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → Gap x dq →
    (indexedTemplate ι κ φ n s k x).RulesAt p N y' dp →
    ∀ i : Fin s, dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (Kw κ n x i) ≤ rB k s i / szC k

def LastStageVanishes : Prop := C1 → C1e → C1f → C2 → C9 → RulesAtCongruentValuation → CountExceedsError → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ) (dp : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    szC k < p → (szC k : ℝ) ≤ N → N ^ 3 ≤ p → Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → Gap x dq →
    (indexedTemplate ι κ φ n s k x).RulesAt p N y' dp →
    IndexFitsDatum x g τ γ → CalculusConclusionAtPrime n s k p z ρ u g τ γ

end AbcNumberFields.BlockC
