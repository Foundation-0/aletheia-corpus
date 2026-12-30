import Mathlib
import ZilberPink.Modular.Tower.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.B

open scoped NNReal ENNReal Topology
open Filter

noncomputable section

def monoidMonomial {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (α : σ →₀ ℕ) : A :=
  ∏ i, x i ^ α i

def wt {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : ℝ≥0∞ :=
  ∏ i, (ρ i : ℝ≥0∞) ^ α i

def wnorm {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : ℝ≥0∞ :=
  ∑' α : σ →₀ ℕ, (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α

def Bρ {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : Set (MvPowerSeries σ ℂ) :=
  {f | wnorm ρ f < ⊤}

def PositiveRadii {σ : Type} (ρ : σ → ℝ≥0) : Prop := ∀ i, 0 < ρ i

def ConvergentSeries (σ : Type) [Fintype σ] : Set (MvPowerSeries σ ℂ) :=
  {f | ∃ ρ : σ → ℝ≥0, PositiveRadii ρ ∧ wnorm ρ f < ⊤}

def evA {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] (y : σ → A)
    (f : MvPowerSeries σ ℂ) : A :=
  ∑' α : σ →₀ ℕ, MvPowerSeries.coeff α f • monoidMonomial y α

def ev {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) (x : σ → ℂ) : ℂ := evA x f

def sumExp {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : Λ ⊕ X →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, β)

def slice {Λ X : Type} (f : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) : MvPowerSeries Λ ℂ :=
  fun γ => MvPowerSeries.coeff (sumExp γ β) f

open Classical in
def includeLeftSeries {Λ X : Type} (a : MvPowerSeries Λ ℂ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  fun γ => if (Finsupp.sumFinsuppEquivProdFinsupp γ).2 = 0 then
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp γ).1 a else 0

def rightMonomial {Λ X : Type} (β : X →₀ ℕ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  MvPowerSeries.monomial (sumExp 0 β) 1

open Classical in
def lowPart {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  fun α => if (∑ i ∈ S, α i) < n ∧ ∀ i, i ∉ S → α i = 0 then MvPowerSeries.coeff α f else 0

def optPt {Y : Type} (s : ℂ) (y : Y → ℂ) : Option Y → ℂ := fun o => Option.elim o s y

def nuPart {Y R Nu : Type} (γ : Y ⊕ (R ⊕ Nu) →₀ ℕ) : Nu →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp γ).2).2

def InIdeal {σ : Type} [Fintype σ] {J : Type} [Fintype J] (a : J → MvPowerSeries σ ℂ)
    (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ h : J → MvPowerSeries σ ℂ, (∀ j, h j ∈ ConvergentSeries σ) ∧ f = ∑ j, h j * a j

def jac {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ))
    (x : D → ℂ) : Matrix R D ℂ :=
  LinearMap.toMatrix' ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))

def commonPrimes {V : Type} (J0 : Finset V) (G : V → MvPolynomial V ℂ) :
    Set (Ideal (MvPolynomial V ℂ)) :=
  {𝔭 | 𝔭.IsPrime ∧ (∀ j, j ∉ J0 → G j ∈ 𝔭) ∧
    ∀ f ∈ MvPolynomial.supported ℂ (J0 : Set V), f ∈ 𝔭 → f = 0}

def B1a : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) (c : ℂ),
    wnorm ρ (f + g) ≤ wnorm ρ f + wnorm ρ g ∧
      wnorm ρ (c • f) = (‖c‖₊ : ℝ≥0∞) * wnorm ρ f ∧ wnorm ρ 1 = 1

def B1b : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ),
    wnorm ρ (f * g) ≤ wnorm ρ f * wnorm ρ g

def B1c : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ ρ' : σ → ℝ≥0), (∀ i, ρ i ≤ ρ' i) →
    ∀ f : MvPowerSeries σ ℂ, wnorm ρ f ≤ wnorm ρ' f

def B1d : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0), PositiveRadii ρ → ∀ F : ℕ → MvPowerSeries σ ℂ,
    ∑' k, wnorm ρ (F k) < ⊤ → ∃ f : MvPowerSeries σ ℂ,
      (∀ α, HasSum (fun k => MvPowerSeries.coeff α (F k)) (MvPowerSeries.coeff α f)) ∧
        wnorm ρ f ≤ ∑' k, wnorm ρ (F k)

def B2a : Prop :=
  ∀ (σ : Type) [Fintype σ] (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ‖(1 : A)‖ ≤ 1 → ∀ (ρ : σ → ℝ≥0) (y : σ → A), (∀ i, ‖y i‖ ≤ (ρ i : ℝ)) →
      ∀ f ∈ Bρ ρ, ∀ g ∈ Bρ ρ,
        HasSum (fun α => MvPowerSeries.coeff α f • monoidMonomial y α) (evA y f) ∧
          ‖evA y f‖ ≤ (wnorm ρ f).toReal ∧ evA y (f + g) = evA y f + evA y g ∧
          evA y (f * g) = evA y f * evA y g ∧ evA y (1 : MvPowerSeries σ ℂ) = 1 ∧
          ∀ c : ℂ, evA y (c • f) = c • evA y f

def B2' : Prop :=
  ∀ (σ : Type) [Fintype σ] (Φ : (σ → ℂ) → ℂ),
    AnalyticAt ℂ Φ 0 ↔ ∃ f ∈ ConvergentSeries σ, Φ =ᶠ[𝓝 0] ev f

def ConvergentSeriesIdentity : Prop :=
  ∀ f ∈ ConvergentSeries Unit, ∀ g ∈ ConvergentSeries Unit, ev f =ᶠ[𝓝 0] ev g → f = g

def B3a : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Finset σ) (ρ r₁ r₂ : ℝ≥0) (n : ℕ) (f : MvPowerSeries σ ℂ)
    (x : σ → ℂ), 0 < ρ → r₁ ≤ ρ → r₂ ≤ ρ → wnorm (fun _ => ρ) f < ⊤ →
    (∀ i ∈ S, ‖x i‖ ≤ (r₁ : ℝ)) → (∀ i, i ∉ S → ‖x i‖ ≤ (r₂ : ℝ)) →
    ‖ev (f - lowPart S n f) x‖ ≤
      (wnorm (fun _ => ρ) f).toReal * (((r₁ : ℝ) / ρ) ^ n + (r₂ : ℝ) / ρ)

def B3b : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (ρΛ : Λ → ℝ≥0) (ρX : X → ℝ≥0)
    (f : MvPowerSeries (Λ ⊕ X) ℂ),
    wnorm (Sum.elim ρΛ ρX) f = ∑' β : X →₀ ℕ, wnorm ρΛ (slice f β) * wt ρX β

def B3c : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (ρ : σ → ℝ≥0) (ρ' : τ → ℝ≥0)
    (e : (σ →₀ ℕ) → (τ →₀ ℕ)), Function.Injective e → (∀ α, wt ρ' (e α) ≤ wt ρ α) →
    ∀ (f : MvPowerSeries σ ℂ) (g : MvPowerSeries τ ℂ),
      (∀ α, MvPowerSeries.coeff (e α) g = MvPowerSeries.coeff α f) →
      (∀ β, β ∉ Set.range e → MvPowerSeries.coeff β g = 0) → wnorm ρ' g ≤ wnorm ρ f

def renameSeriesEquiv {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  fun β => MvPowerSeries.coeff (Finsupp.equivMapDomain e.symm β) f

def B3d : Prop :=
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (ρΛ : Λ → ℝ≥0) (ρX : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), wnorm (Sum.elim ρΛ ρX) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (ρΛ i : ℝ)) → (∀ i, ‖x i‖ ≤ (ρX i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * monoidMonomial x β) (ev f (Sum.elim lam x))) ∧
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ) (lam : Λ → ℂ) (x : X → ℂ),
      ev (includeLeftSeries (X := X) a) (Sum.elim lam x) = ev a lam) ∧
  (∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (renameSeriesEquiv e f) y = ev f (fun i => y (e i)))

def B4 : Prop :=
  ∀ (σ J : Type) [Fintype σ] [Fintype J] (ρ : σ → ℝ≥0), PositiveRadii ρ →
    ∀ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ), (∀ j, wnorm ρ (u j) ≤ wt ρ (α j) / 2) →
    ∀ f ∈ Bρ ρ, ∃ (h : J → MvPowerSeries σ ℂ) (r : MvPowerSeries σ ℂ),
      f = ∑ j, h j * (MvPowerSeries.monomial (α j) 1 + u j) + r ∧
        ∑ j, wnorm ρ (h j) * wt ρ (α j) ≤ 2 * wnorm ρ f ∧
        ∀ β, MvPowerSeries.coeff β r ≠ 0 → ∀ j, ¬ α j ≤ β

def B5a : Prop :=
  ∀ (σ : Type) [Fintype σ] (ω : σ → ℕ), (∀ i, 0 < ω i) →
    ∀ (g : MvPowerSeries σ ℂ) (α₀ : σ →₀ ℕ), g ∈ ConvergentSeries σ → MvPowerSeries.coeff α₀ g = 1 →
    (∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 → ∑ i, ω i * α₀ i < ∑ i, ω i * α i) →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0),
      wnorm (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1) ≤ wt (fun i => θ ^ ω i) α₀ / 2

def B5b : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (μ : ℕ), P ∈ ConvergentSeries (Option Y) →
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) P = 0) →
    MvPowerSeries.coeff (Finsupp.single none μ) P ≠ 0 →
    ∀ f ∈ ConvergentSeries (Option Y), ∃ h ∈ ConvergentSeries (Option Y),
      ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α (f - h * P) = 0

def B5c : Prop :=
  ∀ (Y : Type) [Fintype Y] (f : (Option Y → ℂ) → ℂ), AnalyticAt ℂ f 0 → ¬ (f =ᶠ[𝓝 0] 0) →
    ∃ c : Y → ℤ, ¬ ((fun s : ℂ => f (optPt s (fun i => s * (c i : ℂ)))) =ᶠ[𝓝 0] 0)

def B6a : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (a : ∀ k, J k → MvPowerSeries σ ℂ), (∀ k j, a k j ∈ ConvergentSeries σ) →
    ∀ ε : ℝ≥0, 0 < ε → ∃ ρ : σ → ℝ≥0, PositiveRadii ρ ∧ (∀ i, ρ i < ε) ∧ ∃ C : ℝ≥0,
      ∀ k, ∀ f ∈ Bρ ρ, InIdeal (a k) f →
        ∃ h : J k → MvPowerSeries σ ℂ, f = ∑ j, h j * a k j ∧
          ∀ j, wnorm ρ (h j) ≤ (C : ℝ≥0∞) * wnorm ρ f

def B6b : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Set (MvPowerSeries σ ℂ)), S ⊆ ConvergentSeries σ →
    ∃ F : Finset (MvPowerSeries σ ℂ), (↑F : Set (MvPowerSeries σ ℂ)) ⊆ S ∧
      ∀ f ∈ S, InIdeal (fun x : F => (x : MvPowerSeries σ ℂ)) f

def B7 : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (Φ : MvPowerSeries (Λ ⊕ X) ℂ), Φ ∈ ConvergentSeries (Λ ⊕ X) →
    ∃ (A : Finset (X →₀ ℕ)) (U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ),
      (∀ β ∈ A, slice Φ β ≠ 0) ∧ (∀ β ∈ A, U β ∈ ConvergentSeries (Λ ⊕ X) ∧ slice (U β) 0 = 1) ∧
        Φ = ∑ β ∈ A, includeLeftSeries (slice Φ β) * rightMonomial β * U β

def B8 : Prop :=
  ∀ (Y Nu : Type) [Fintype Y] [Fintype Nu] (ℓ : ℕ)
    (lt : (Nu →₀ ℕ) → (Nu →₀ ℕ) → Prop), IsStrictTotalOrder (Nu →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : Nu → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → Nu →₀ ℕ),
      (∀ i, lt (β' i) (β i) ∧ ZilberPinkModular.F.kap κ (β i) = ZilberPinkModular.F.kap κ (β' i)) ∧
      ∀ Φ ∈ ConvergentSeries (Y ⊕ Nu), ∃ Φo ∈ ConvergentSeries (Y ⊕ (Fin r ⊕ Nu)),
        (∀ γ γ' : Y ⊕ (Fin r ⊕ Nu) →₀ ℕ, MvPowerSeries.coeff γ Φo ≠ 0 →
          MvPowerSeries.coeff γ' Φo ≠ 0 → ZilberPinkModular.F.kap κ (nuPart γ) = ZilberPinkModular.F.kap κ (nuPart γ') →
          nuPart γ = nuPart γ') ∧
        ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ C : ℕ, ∀ (y : Y → ℂ) (lam : Fin r → ℂ) (ν : Nu → ℂ),
          (∀ i, ‖y i‖ < (ρ : ℝ)) → (∀ j, ‖ν j‖ < (ρ : ℝ)) → (∀ i, ‖lam i‖ ≤ (ρ : ℝ) ^ C) →
          (∀ i, monoidMonomial ν (β i) = lam i * monoidMonomial ν (β' i)) →
          ev Φo (Sum.elim y (Sum.elim lam ν)) = ev Φ (Sum.elim y ν)

def CRc : Prop :=
  ∀ (D R : Type) [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ)),
    ContDiffAt ℂ 1 h 0 →
    (∀ (k : ℕ) (e₁ : Fin k → R) (e₂ : Fin k → D), ((jac h 0).submatrix e₁ e₂).det = 0 →
      ∀ᶠ x in 𝓝 0, ((jac h x).submatrix e₁ e₂).det = 0) →
    (jac h 0).rank < Fintype.card D →
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0

def CommonPrimesBound : Prop :=
  ∀ (V : Type) [Fintype V] (J0 : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ),
    (∀ j, j ∉ J0 → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑J0 : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ) →
    (commonPrimes J0 G).Finite ∧ (commonPrimes J0 G).ncard ≤ δ ^ (Fintype.card V - J0.card)

def ConvergentSeriesImplications : Prop :=
  B1a → B1b → B1c → B1d → B2a → B2' → ConvergentSeriesIdentity → B3a → B3b → B3c → B3d → B4 → B5a → B5b → B6a → B6b →
    B7 → B8 → CRc → CommonPrimesBound →
      ZilberPinkModular.F.WeierstrassDivision ∧ ZilberPinkModular.F.MonomialPreparation ∧ ZilberPinkModular.F.TaylorExpansionUniform ∧ ZilberPinkModular.F.CRf ∧ CommonPrimesBound

theorem wnorm_zero {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : wnorm ρ 0 = 0 := by
  simp [wnorm]

theorem common_hypothesis_satisfiable_univ (V : Type) [Fintype V] (δ : ℕ) (G : V → MvPolynomial V ℂ) :
    ∀ j, j ∉ (Finset.univ : Finset V) → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑(Finset.univ : Finset V) : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ :=
  fun j hj => absurd (Finset.mem_univ j) hj

theorem order_hypotheses_satisfiable_empty :
    IsStrictTotalOrder (Empty →₀ ℕ) (fun _ _ => False) ∧
      (∀ a b c : Empty →₀ ℕ, False → (fun _ _ => False) (a + c) (b + c)) ∧
      ∀ b : Empty →₀ ℕ, b ≠ 0 → False :=
  ⟨{ trichotomous := fun a b _ _ => Subsingleton.elim a b,
     irrefl := fun _ h => h, trans := fun _ _ _ h _ => h },
   fun _ _ _ h => h, fun _ hb => hb (Subsingleton.elim _ _)⟩

end

end ZilberPinkModular.B
