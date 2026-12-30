import AbcConjecture.NumberFields.Effective.Homogenization.StatementDatum
import AbcConjecture.NumberFields.Calculus.StepStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def omH (n k : ℕ) (τ : ι → ℝ) : Tw' ι φ s → ℝ
  | Sum.inl l => kap n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def t0 (n : ℕ) (hn : 0 < n) : Var (fun _ : Tw' ι φ s => n) := ⟨(tT, 0), hn⟩

def omN (n k : ℕ) (τ : ι → ℝ) : Tw' ι φ s → ℕ
  | Sum.inl l => kap n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def wtN (n k : ℕ) (τ : ι → ℝ) (a : Mon (fun _ : Tw' ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : Var (fun _ : Tw' ι φ s => n) => omN n k τ v.1.1 * p ^ v.1.2) a

def WeightHomogenisation (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : O K (fun _ : Tw' ι φ s => n)) : O K (fun _ : Tw' ι φ s => n) :=
  ∑ a ∈ F.support, monomial (a + Finsupp.single (t0 n hn) (N - wtN p n k τ a)) (F.coeff a)

def HomogenizeAtWeight (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (F : O K (fun _ : Tw' ι φ s => n)) : O K (fun _ : Tw' ι φ s => n) :=
  WeightHomogenisation p K n k hn τ (p ^ (n - 1) * E) F

def nuH (n : ℕ) : WittVector p (O K (fun _ : Tw' ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(tT, j), h.2⟩ else 0

def bK (n kk : ℕ) : WittVector p (O K (fun _ : Tw' ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((kk + i - 1).choose i : ℤ) : ℤ) : WittVector p _) * nuH (ι := ι) (φ := φ) (s := s) p K n ^ i

def homogenisingSubst (n k : ℕ) (τ : ι → ℝ) : O K (fun _ : ι => n) →ₐ[K] O K (fun _ : Tw' ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l => uni p (fun _ : Tw' ι φ s => n) K (Sum.inl l) * bK p K n (kap n k τ l))

def StageDegree (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(homogenizationDegree n k : ℝ) * γ j⌉₊ + n * k

def wittRelations (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n) :=
  fun i => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ i)
def PlacePowers (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) : ℕ → φ → O (JetTheory.Kb p) fun _ : ι => n :=
  fun j f => bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f
def rNew (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    Pt p (Rl' κ φ s) (O (JetTheory.Kb p) fun _ : Tw' ι φ s => n) :=
  fun i => aeval (uni p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p)) (rho' n k τ ρ u i)
def HomogenisedPlaces (n : ℕ) (g : ℕ → φ → ℕ) : ℕ → φ → O (JetTheory.Kb p) fun _ : Tw' ι φ s => n :=
  fun j f => bar p _ _ (MvPolynomial.map (Int.castRingHom _) (X (pl' s j f))) ^ g j f
end

def HKc : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (hn : 0 < n),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → n ≤ k → s ≤ k →
  ∀ (Qc : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), 0 < J → BlockC.CalcHyp s k Qc J z ρ u g τ γ →
  ∀ (p : ℕ) [Fact p.Prime], ∀ i < s,
  ∀ P ∈ BlockC.newS p n k (wittRelations p n ρ) τ γ (PlacePowers p n u g) i,
    homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ P ∈ weightedDegreeLE p _ (JetTheory.Kb p) (omH (s := s) n k τ) (StageDegree n k γ i) ∧
    HomogenizeAtWeight (s := s) p (JetTheory.Kb p) n k hn τ (StageDegree n k γ i) (homogenisingSubst (s := s) p (JetTheory.Kb p) n k τ P) ∈
      null p (JetTheory.Kb p) n (kH k) (rNew (s := s) p n k τ ρ u) (tau' (s := s) n k τ u) (gam' k γ) (HomogenisedPlaces (s := s) p n g) (i + 1)

def HKe : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (n s k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
  (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) (q p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
  ∀ (E : ℕ) (P : O (JetTheory.Kb p) (fun _ : ι => n)),
    homogenisingSubst (s := s) (φ := φ) p (JetTheory.Kb p) n k τ P ∈ weightedDegreeLE p _ (JetTheory.Kb p) (omH (s := s) n k τ) E →
  ∀ z' : Tw' ι φ s → ℤ, Reps q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
    ev (JetTheory.Kb p) _ (auxiliaryPoint p (JetTheory.Kb p) z') (HomogenizeAtWeight (s := s) p (JetTheory.Kb p) n k hn τ E (homogenisingSubst (s := s) p (JetTheory.Kb p) n k τ P)) = 0 →
    ev (JetTheory.Kb p) _ (auxiliaryPoint p (JetTheory.Kb p) z) P = 0

def HKs : Prop := HKc → HKe → HKill

end AbcNumberFields.E.Homog
