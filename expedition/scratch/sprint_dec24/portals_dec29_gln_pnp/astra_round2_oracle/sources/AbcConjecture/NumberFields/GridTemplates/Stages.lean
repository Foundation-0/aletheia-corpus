import AbcConjecture.NumberFields.GridTemplates.Templates
import AbcConjecture.NumberFields.Effective.Homogenization.StatementFractionCalculus

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)
open AbcNumberFields.E AbcNumberFields.E.Homog

variable [Size]

def C2 : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], Size.grid d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : O K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weightedDegreeLE p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Size.grid d n M) →
        Q ∈ indGt dep K (auxiliaryPoint p K fun l => eval ω (Ξ l)) (towerIndicator T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ indGt dep K (auxiliaryPoint p K fun l => eval z (Ξ l)) (towerIndicator T) θ'

def C9Y : Prop := C1f → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : Mon (fun _ : κ => n)) (A : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) (DA : ℝ),
      3 * thC k s * N < deg p 1 B → A ∈ weightedDegreeLE p _ _ 1 DA → k * deg p 1 B + DA < N →
      MemWordSpace p N y' (Gam κ n i ⊓ RelationTowerWord κ n) (emb (κ := κ) (φ := φ) (s := s) p n
        (ev (JetTheory.Kb p) (fun _ : κ => n) (fun c => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c))
          (monomial B 1)) * A)

def UniformizerPowMem : Prop := C1f → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * thC k s) * N < E → A ∈ weightedDegreeLE p _ _ 1 DA → k * (E : ℝ) + DA < N →
      MemWordSpace p N y' (Gam κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + thC k s)))
        (emb (κ := κ) (φ := φ) (s := s) p n (bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def TaylorExpansionAtCopy : Prop := C1f → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ),
    Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : O (JetTheory.Kb p) (fun _ : ι => n)) (A : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) (DC DA : ℝ),
      0 < (i : ℕ) → C ∈ weightedDegreeLE p _ _ 1 DC → A ∈ weightedDegreeLE p _ _ 1 DA → DC + DA < N →
      ∃ S : Finset (Mon (fun _ : ι => n)), (∀ J ∈ S, deg p 1 J ≤ 2 * thC k s * N ∧
          embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => n) (dlt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ weightedDegreeLE p _ _ 1 DC ∧
          ∀ i' : Fin s, i' < i → embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => n) (dlt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i')) (2 * thC k s * N)) ∧
        MemWordSpace p N y' (Gam κ n i) (emb (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, embedCopy (κ := κ) (φ := φ) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => n) (dlt (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)


section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def IndexFitsDatum (x : Idx ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eC k / k ≤ mainTowerWeight₂ x l ∧ (mainTowerWeight₂ x l : ℝ) ≤ τ l + eC k / k + 3 / Size.sz k) ∧
  (∀ i : Fin s, γ i + 2 * eC k ≤ stageExponent₂ x i)

open Classical in
def Gap (x : Idx ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, cutLetterExponent k s (i + 1) (stageExponent₂ x i) + cC k s (i + 1) * eC k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * placeExponent k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * placeExponent k s (i + 1) (x.2.2.1 i f) ≤ cC k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def GridTemplatesWellFormed : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → Large ι κ φ n s k →
  k < Size.sz k ∧ ∀ x : Idx ι φ s k, (gridTemplate ι κ φ n s k x).IsWellFormedTemplate

def C8f : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (dpt : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ dpt j f ∧ dpt j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * dpt j f) →
    ∃ x : Idx ι φ s k, IndexFitsDatum x g τ γ ∧ Gap x (fun i f => dpt i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (Size.sz k : ℝ) ≤ dpt i f)

def C9 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → Large ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ),
    IndexFitsDatum x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Size.sz k < p → (Size.sz k : ℝ) ≤ N → N ^ 3 ≤ p → Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (mC k s (i + 1) N) → O (JetTheory.Kb p) (fun _ : ι => n)),
      (∀ a, P a ∈ newS p n k (fun c => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c)) τ γ
          (fun j f => bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : O (JetTheory.Kb p) (templateDepth ι κ φ n s), R ∈ weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i)) (muC k s (i + 1) * N) →
        R ∈ weightedDegreeLE p _ _ 1 (nuC k s (i + 1) * N) →
        ∃ h : (∏ a, emb (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N,
          (⟨_, h⟩ : PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N) ∈ WordSpace₂ p (templateDepth ι κ φ n s) N y' (Kw κ n x i)

def GridRulesAtCongruentValuation : Prop := C1 → C1f → C2 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → Large ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : Idx ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ) (dp : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Size.sz k < p → (Size.sz k : ℝ) ≤ N → N ^ 3 ≤ p → Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → Gap x dq →
    (gridTemplate ι κ φ n s k x).RulesAt p N y' dp →
    ∀ i : Fin s, dr p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i) (Kw κ n x i) ≤ rB k s i / Size.sz k

def GridLastStageVanishes : Prop := C1 → C1e → C1f → C2 → C9 → GridRulesAtCongruentValuation → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → Large ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ) (dp : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    Size.sz k < p → (Size.sz k : ℝ) ≤ N → N ^ 3 ≤ p → Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → Gap x dq →
    (gridTemplate ι κ φ n s k x).RulesAt p N y' dp →
    IndexFitsDatum x g τ γ → CalculusConclusionAtPrime n s k p z ρ u g τ γ

def C9c : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    IndexFitsDatum x g τ γ → (Size.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → O (JetTheory.Kb p) (fun _ : ι => n)),
    (m : ℝ) ≤ cC k s (i + 1) * N → (∀ a, P a ∈ weightedDegreeLE p _ _ 1 k ⊓ weightedDegreeLE p _ _ τ (γ i)) →
    ∀ R : O (JetTheory.Kb p) (templateDepth ι κ φ n s), R ∈ weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i)) (muC k s (i + 1) * N) →
      (∏ a, emb (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weightedDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) (fun l => (omT κ x i l : ℝ)) (cutLetterExponent k s (i + 1) (stageExponent₂ x i) * N)

def GridStageProductMemOfParts : Prop := C1f → C9c → C9d → C9Y → UniformizerPowMem → TaylorExpansionAtCopy → C9

def TemplateWeightLeOne : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : Idx ι φ s k), 1 ≤ k →
  ∀ l, (gridTemplate ι κ φ n s k x).τ l ≤ 1

def FractionValuesAdmissibleOfFit : Prop := C8s → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → Large ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : Idx ι φ s k),
    (((Q + 1) * Size.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ lp (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Size.sz k : ℕ) : ℝ) * (lp (y l) - e l * Real.log q) ≤ J) →
    (∀ i, Slow k ((Q + 1) * Size.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → IndexFitsDatum x g τ γ →
    ValQ (gridTemplate ι κ φ n s k x) Q J q (fractionPointNumerators (s := s) (k := k) n y w ρ pl) (evQ (s := s) (k := k) n e pl)

end AbcNumberFields.BlockC.Gridded
