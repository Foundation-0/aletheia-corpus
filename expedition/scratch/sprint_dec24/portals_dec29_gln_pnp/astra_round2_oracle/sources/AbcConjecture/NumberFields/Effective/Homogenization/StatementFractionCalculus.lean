import AbcConjecture.NumberFields.Plan.Part01
import AbcConjecture.NumberFields.Calculus.StepStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial BlockC

section vals
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}
open Classical in
def fractionPointNumerators (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ) (pl : ℕ → φ → ι) :
    TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => yv (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def evQ (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end vals

def TemplateWeightLeOne : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : Idx ι φ s k), 1 ≤ k →
  ∀ l, (indexedTemplate ι κ φ n s k x).τ l ≤ 1

def FractionValuesAdmissibleOfFit : Prop := C8s → CountExceedsError → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : Idx ι φ s k),
    (((Q + 1) * szC k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ lp (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * szC k : ℕ) : ℝ) * (lp (y l) - e l * Real.log q) ≤ J) →
    (∀ i, Slow k ((Q + 1) * szC k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → IndexFitsDatum x g τ γ →
    ValQ (indexedTemplate ι κ φ n s k x) Q J q (fractionPointNumerators (s := s) (k := k) n y w ρ pl) (evQ (s := s) (k := k) n e pl)

def RepsOfCongr : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
  (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (q p : ℕ) (z : ι → ℤ), p.Prime → ¬ (p : ℤ) ∣ q →
  (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
  Reps q ((p : ℤ) ^ n) y e z →
  (∀ v, Reps q ((p : ℤ) ^ n) (fractionPointNumerators (s := s) (k := k) n y w ρ pl v) (evQ (s := s) (k := k) n e pl v)
      (yv (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
    ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)

end AbcNumberFields.E.Homog
