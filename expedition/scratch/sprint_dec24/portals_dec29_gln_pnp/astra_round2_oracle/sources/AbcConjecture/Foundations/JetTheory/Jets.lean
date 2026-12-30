module

public import AbcConjecture.Foundations.JetTheory.Bands
public import AbcConjecture.Foundations.Places
public import AbcConjecture.Foundations.JetTheory.Digits

@[expose] public section

open Filter Topology MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

section Jets
variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResData p)
def FixX {Γ : Type} (Z : NameSampleSpace → Γ) (y : W.M.F) : Prop := HasWordLimitSteps W y ∧ Fix Z y
structure Jets (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → NameSampleSpace → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) → W.M.F
  comb_add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a b,
    Unif (fun ω α => E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  comb_smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (t : ℝ≥0) a,
    Unif (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a b, Unif (fun ω α => E α ω) →
    ip (comb E a) (comb E b) = ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * wd η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (i : τ ↪ σ) a,
    Unif (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  equi : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (g : Ren),
    Unif (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  modp : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → NameSampleSpace → ZMod (p ^ n)) a,
    Unif (fun ω α => E α ω) → Unif (fun ω α => E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  shear : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (α γ : σ) (β : (ZMod (p ^ n))ˣ)
    (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → Unif (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = comb E a
  shift_invariant : ∀ {Δ : Type} (E : NameSampleSpace → ZMod (p ^ n)) (Z : NameSampleSpace → Δ) (κ : Δ → ZMod (p ^ n)) a (ϱ : ℝ≥0),
    Unif E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a ⊞₂ ϱ • FZ W Z = comb (fun _ : Unit => E) a ⊞₂ ϱ • FZ W Z
  mass : ∀ (E : NameSampleSpace → ZMod (p ^ n)) a, Unif E →
    ip (comb (fun _ : Unit => E) a) (FZ W E) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * wd η
  mass' : ∀ {Δ : Type} (E : NameSampleSpace → ZMod (p ^ n)) (Z : NameSampleSpace → Δ) a, Unif E → Indep E Z →
    ip (comb (fun _ : Unit => E) a) (FZ W fun ω => (E ω, Z ω)) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * wd η
  inX : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a,
    Unif (fun ω α => E α ω) → HasWordLimitSteps W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (Z : NameSampleSpace → Δ) a b
    (y y' : W.M.F), Unif (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → FixX W Z y → FixX W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : NameSampleSpace → ZMod (p ^ n)) (Z : NameSampleSpace → Δ) a (y : W.M.F), Unif E → Loc Z → FixX W Z y →
    0 ≤ ip (comb (fun _ : Unit => E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (k : ℕ),
    Unif (fun ω α => E α ω) → Integrable (fun t : ℝ => t ^ (2 * k)) (comb E a).law ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).law ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * nrm (comb E a) ^ (2 * k)
  modulusOfContinuity : ∀ (E E' : NameSampleSpace → ZMod (p ^ n)) a (ϱ : ℝ≥0), Unif E → Unif E' → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤ 4 * ϱ * √(H fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a,
    Unif (fun ω α => E α ω) → (comb E a).mean = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (β : σ → (ZMod (p ^ n))ˣ),
    Unif (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a

variable {W}
open Classical in
def Jets.Phi {n η Λ} (𝒥 : Jets W n η Λ) (l : Λ) (j : Fin n) (E₁ E₂ : NameSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) :
    W.M.F :=
  𝒥.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s : ZMod p) => ![fun ω => E₁ ω + s.val * E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0
open Classical in
def Jets.CurveNorms {n η Λ} (𝒥 : Jets W n η Λ) : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : NameSampleSpace → ZMod (p ^ n)) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)),
    Unif (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := hInf p (N.map (rat p))
      (fun v => (lo η l).toNNReal • 𝒥.Phi l j E₁ E₂ (Function.invFun (rat p) v)) (rat p s)
    nrm h ^ 2 = N.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * wd η - 2 * N.card * lo η l * (hi η l - lo η l) +
      (hi η l ^ 2 - lo η l ^ 2) ∧
    dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.Phi l j E₁ E₂ s) ^ 2 = hi η l ^ 2 - lo η l ^ 2
end Jets

end AbcFoundations.JetTheory
