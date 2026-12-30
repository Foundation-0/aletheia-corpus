import AbcConjecture.NumberFields.Plan.Part01

namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

def RuleWordBounds : Prop := ∀ (T : AbcNumberFields.Template), T.IsWellFormedTemplate → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.All (AbcNumberFields.Letter.IsBoundedAdmissibleLetter k') ∧ (r.K T.o).All (AbcNumberFields.Letter.IsBoundedAdmissibleLetter k') ∧ wordSize₂ (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.All (AbcNumberFields.Letter.IsBoundedAdmissibleLetter k') ∧ wordSize₂ f.P ≤ T.k ∧
    (LatticeWord.atom (AbcNumberFields.Letter.t r.z {f.ϖ} r.θ) : LatticeWord (AbcNumberFields.Letter T.ι T.V)).All (AbcNumberFields.Letter.IsBoundedAdmissibleLetter k')

def DepthBound : Prop := ∀ (T : AbcNumberFields.Template) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.IsWellFormedTemplate → 1 ≤ Q → 0 < J → AbcNumberFields.E.ValQ T Q J q y e → ∀ v l, 0 ≤ AbcNumberFields.lp (y v l) / J ∧ AbcNumberFields.lp (y v l) / J ≤ 3

def ValuesToleranceAntitone : Prop := ∀ (T : AbcNumberFields.Template) (Q Q' : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  Q ≤ Q' → 0 ≤ J → AbcNumberFields.E.ValQ T Q' J q y e → AbcNumberFields.E.ValQ T Q J q y e

def LengthToDimensionTransfer : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)

def PlaceSumBound : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b

def RuleErrorBound : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)

def SizesBeforePrime : Prop := ∀ (k F m : ℕ) (A sN : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → sN ≤ 1 → 1 ≤ F * sN →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * sN

def SizesAtPrime : Prop := ∀ (k F m p : ℕ) (sN σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * sN → sN ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ sN * σ ∧ (sN * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ

def BoundComputable₂ : Prop := ∀ FD FP : ℕ → ℕ, Computable FD → Computable FP → Monotone FD → Monotone FP →
  Computable (fun k => FP (2 * k * FD (20 * k ^ 4)) + 1) ∧ Monotone (fun k => FP (2 * k * FD (20 * k ^ 4)) + 1)

end AbcNumberFields.E.MachineQ
