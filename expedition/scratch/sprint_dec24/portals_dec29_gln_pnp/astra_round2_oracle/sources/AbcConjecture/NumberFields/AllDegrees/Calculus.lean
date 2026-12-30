import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.AllDegrees.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField UniformInequality
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

abbrev Witt (p : ℕ) [Fact p.Prime] : Type := WittVector p (JetTheory.Kb p)

def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := lp (Algebra.norm ℤ x) / Module.finrank ℚ F

def SlowOver {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ) (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * lh (ρ.coeff a) ≤ J

def nullOver (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (Witt p)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : ι => n) :=
  null (φ := Unit) p (JetTheory.Kb p) n k
    (fun i => eval₂ (WittVector.map C) (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ i)) τ γ
    fun j _ => bar p _ _ (X (u j)) ^ g j

def KillsAt (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ nullOver p n k ρ u g τ γ s, ev (JetTheory.Kb p) (fun _ : ι => n) z G = 0

section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ)

def CalcFor (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
    (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, SlowOver k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* Witt p), IsUnit (σ M) ∧ k < p ∧
      KillsAt p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ

def CalcOne : Prop := CalcFor F ι κ n s k Q J fun u => u ≠ 0

def CalcBalanced : Prop := CalcFor F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖

def CalcAdic : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (w j) / J)) →
    M ≠ 0 → logNorm M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (lh (y l) - e l * Real.log q) ≤ J) →
      (∀ i, SlowOver k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* Witt p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → Witt p, (∀ l, (q : Witt p) ^ e l * z l = σ (y l)) →
          KillsAt p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus

def HoldsWith (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (J : ℝ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k → threshold (B k) F ≤ J → P F ι κ n s k (B k) J

def CalcOneWith (B : ℕ → ℕ) : Prop := HoldsWith (fun F _ _ ι κ _ _ => CalcOne F ι κ) B
def CalcBalancedWith (B : ℕ → ℕ) : Prop := HoldsWith (fun F _ _ ι κ _ _ => CalcBalanced F ι κ) B
def CalcAdicWith (B : ℕ → ℕ) : Prop := HoldsWith (fun F _ _ ι κ _ _ => CalcAdic F ι κ) B

section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → Witt p)
def mirror : Letter ι V → Submodule (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N)
  | .t z T θ => ann p dep _ N (indGt dep _ (y z) (towerIndicator T) (θ * N))
  | .c ω γ => ann p dep _ N (weightedDegreeLT p dep _ (fun l => (ω l : ℝ)) (γ * N))
def relDim (x x' : LatticeWord (Letter ι V)) : ℝ :=
  relativeFinrank (x.eval (mirror p dep N y)) (x'.eval (mirror p dep N y)) /
    Module.finrank (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N)
end Mirror

section Machine
variable {F : Type} [Field F] [NumberField F] (T : Template)

structure ValuesAdic (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (lh (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  placeDvdAndLogNormLe : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * logNorm (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J

variable (F) in
def HoldsAdic (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → logNorm M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, ValuesAdic T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* Witt p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y' : T.V → T.ι → Witt p,
        (∀ v l, (q : Witt p) ^ e v l * y' v l = (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.RulesFor T (relDim p T.dep N y') (fun v l => logNorm (y v l) / J) (1 / T.k)
end Machine

def OnePlace (T : Template) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1

def MachineWith (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Template) (J : ℝ), T.IsWellFormedTemplate → OnePlace T → (∀ l, T.τ l ≤ 1) →
    threshold (B T.k) F ≤ J → HoldsAdic F T (B T.k) J

def CalcAdicOf : Prop := ∀ B : ℕ → ℕ, MachineWith B → CalcAdicWith (E.cqF B)
def CalcBalancedOf : Prop := ∀ B : ℕ → ℕ, CalcAdicWith B → CalcBalancedWith (E.hgF B)
end AbcNumberFields.DegreeFree

namespace AbcNumberFields.DegreeFree
def balanceBound (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)
def CalcOneOf : Prop := ∀ B : ℕ → ℕ, CalcBalancedWith B → CalcOneWith (balanceBound B)

theorem calcOneWith_of {B : ℕ → ℕ} (hM : MachineWith B) (h₁ : CalcAdicOf) (h₂ : CalcBalancedOf) (h₃ : CalcOneOf) :
    CalcOneWith (balanceBound (E.hgF (E.cqF B))) := h₃ _ (h₂ _ (h₁ _ hM))
end AbcNumberFields.DegreeFree
