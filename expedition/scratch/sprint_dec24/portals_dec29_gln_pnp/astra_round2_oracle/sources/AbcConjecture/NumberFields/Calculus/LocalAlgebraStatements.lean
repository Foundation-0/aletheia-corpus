import AbcConjecture.NumberFields.Calculus.StepStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)

def MemWordSpace (y : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ) (w : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))))
    (Q : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N, (⟨Q, h⟩ : PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N) ∈ WordSpace₂ p _ N y w

variable (n) in
def embedCopyVar (i : Fin s) (v : Var (fun _ : ι => n)) : Var (templateDepth ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def embedCopy (i : Fin s) : O (JetTheory.Kb p) (fun _ : ι => n) →ₐ[JetTheory.Kb p] O (JetTheory.Kb p) (templateDepth ι κ φ n s) :=
  rename (embedCopyVar (κ := κ) (φ := φ) n i)
def templateUniversalPoint : Pt p (TemplateTower ι κ φ s) (O (JetTheory.Kb p) (templateDepth ι κ φ n s)) := uni p (templateDepth ι κ φ n s) (JetTheory.Kb p)
def dlt (i : Fin s) : Pt p ι (O (JetTheory.Kb p) (templateDepth ι κ φ n s)) :=
  fun l => templateUniversalPoint (κ := κ) (φ := φ) (n := n) p (.inl l) - templateUniversalPoint (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end

def C9c : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    IndexFitsDatum x g τ γ → (szC k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → O (JetTheory.Kb p) (fun _ : ι => n)),
    (m : ℝ) ≤ cC k s (i + 1) * N → (∀ a, P a ∈ weightedDegreeLE p _ _ 1 k ⊓ weightedDegreeLE p _ _ τ (γ i)) →
    ∀ R : O (JetTheory.Kb p) (templateDepth ι κ φ n s), R ∈ weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i)) (muC k s (i + 1) * N) →
      (∏ a, emb (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weightedDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) (fun l => (omT κ x i l : ℝ)) (cutLetterExponent k s (i + 1) (stageCutParameter x i) * N)

def C9Y : Prop := C1f → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    szC k < p → (szC k : ℝ) ≤ N → Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : Mon (fun _ : κ => n)) (A : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) (DA : ℝ),
      3 * thC k s * N < deg p 1 B → A ∈ weightedDegreeLE p _ _ 1 DA → k * deg p 1 B + DA < N →
      MemWordSpace p N y' (Gam κ n i ⊓ RelationTowerWord κ n) (emb (κ := κ) (φ := φ) (s := s) p n
        (ev (JetTheory.Kb p) (fun _ : κ => n) (fun c => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c))
          (monomial B 1)) * A)

def UniformizerPowMem : Prop := C1f → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    szC k < p → (szC k : ℝ) ≤ N → Cong p n y' (yv (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * thC k s) * N < E → A ∈ weightedDegreeLE p _ _ 1 DA → k * (E : ℝ) + DA < N →
      MemWordSpace p N y' (Gam κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + thC k s)))
        (emb (κ := κ) (φ := φ) (s := s) p n (bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def TaylorExpansionAtCopy : Prop := C1f → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ),
    szC k < p → (szC k : ℝ) ≤ N → Cong p n y' (yv (s := s) (k := k) n z ρ u) →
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

def C9d : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, emb (κ := κ) (φ := φ) (s := s) p n (bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      weightedDegreeLE p (templateDepth ι κ φ n s) (JetTheory.Kb p) 1 k) ∧
  ∀ B : Mon (fun _ : κ => n), emb (κ := κ) (φ := φ) (s := s) p n
      (ev (JetTheory.Kb p) (fun _ : κ => n) (fun c => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ c)) (monomial B 1)) ∈
    weightedDegreeLE p (templateDepth ι κ φ n s) (JetTheory.Kb p) 1 (k * deg p 1 B)

def StageProductMemOfParts : Prop := C1f → CountExceedsError → C9c → C9d → C9Y → UniformizerPowMem → TaylorExpansionAtCopy → C9

end AbcNumberFields.BlockC
