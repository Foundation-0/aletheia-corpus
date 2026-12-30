module
public import AbcConjecture.Foundations.WittJets.Definitions.RelativeDimension
public import AbcConjecture.Foundations.WittJets.LengthDimension.LatticeMaps
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

def lp (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

inductive Letter (ι V : Type)
  | t (z : V) (T : Finset ι) (θ : ℝ)
  | c (ω : ι → ℝ≥0) (γ : ℝ)
namespace Letter
variable {ι V : Type}
def IsBoundedAdmissibleLetter (k : ℕ) : Letter ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
def IsCutOrAtPointIn (A : Set V) : Letter ι V → Prop
  | .t z _ _ => z ∈ A
  | .c _ _ => True
end Letter

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def mir : Letter ι V → Submodule (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N)
  | .t z T θ => ann p dep _ N (indGt dep _ (auxiliaryPoint p _ (y z)) (towerIndicator T) (θ * N))
  | .c ω γ => ann p dep _ N (weightedDegreeLT p dep _ (fun l => (ω l : ℝ)) (γ * N))
def dr (x x' : LatticeWord (Letter ι V)) : ℝ :=
  relativeFinrank (x.eval (mir p dep N y)) (x'.eval (mir p dep N y)) / Module.finrank (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N)
end

structure RulePlace (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : LatticeWord (Letter ι V)
structure Rule (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pl : List (RulePlace ι V)
def Rule.S {ι V : Type} (r : Rule ι V) : LatticeWord (Letter ι V) := .atom (.t r.z r.T r.θ)
def Rule.K {ι V : Type} (o : V) (r : Rule ι V) : LatticeWord (Letter ι V) :=
  .sups (.atom (.c r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.t o {f.ϖ} (f.g + r.θ)))

structure Template : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (Rule ι V)
attribute [instance] Template.fin Template.dec
namespace Template
variable (T : Template)
structure IsWellFormedTemplate : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => WittJets.AutomorphicFormDictionary.wordSize₂ (r.K T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules, r.S.All (Letter.IsBoundedAdmissibleLetter T.k) ∧ (r.K T.o).All (fun a => a.IsBoundedAdmissibleLetter T.k ∧ a.IsCutOrAtPointIn T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
def RulesAt (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * dr p T.dep N y r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (dr p T.dep N y r.S f.P + dr p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, lp (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * lp (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  placeConditions : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ lp (y r.z f.ϖ) ∧
                  2 * lp (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def Holds (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → lp M ≤ T.k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.RulesAt p N y fun v l => lp (y v l) / J
end Template
def Machine : Prop := ∀ T : Template, T.IsWellFormedTemplate → ∃ J₀ Q : ℕ, T.Holds J₀ Q
def MachineEff : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ T : Template, T.IsWellFormedTemplate → T.Holds (F T.k) (F T.k)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def null₀ (r : Pt p κ (O K fun _ : ι => n)) : Submodule K (O K fun _ : ι => n) :=
  (weightedDegreeGE p (fun _ : κ => n) K 1 1 ⊓ weightedDegreeLE p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : Pt p κ (O K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → O K fun _ : ι => n) :
    ℕ → Submodule K (O K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ weightedDegreeLE p _ K 1 k ⊓ weightedDegreeLE p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ null₀ p K n k r ⊔ null r τ γ U j) * weightedDegreeLE p _ K 1 k
end
def Slow {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧ ∀ a, Q * lp (F.coeff a) ≤ J

def Calc (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, lp (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, Slow k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, Slow k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        lp (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (lp (eval z (u j f)) / J)) →
    M ≠ 0 → lp M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (JetTheory.Kb p) n k (fun i => aeval (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ i)) τ γ
        (fun j f => bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (JetTheory.Kb p) (fun _ : ι => n) (auxiliaryPoint p (JetTheory.Kb p) z) F = 0

open NumberField in
def NumberFieldCalculus (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ lp (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (lp (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → lp M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (JetTheory.Kb p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (JetTheory.Kb p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (JetTheory.Kb p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, bar p _ _ (X (u j, i))) ^ g j) s,
        ev (JetTheory.Kb p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end AbcNumberFields
