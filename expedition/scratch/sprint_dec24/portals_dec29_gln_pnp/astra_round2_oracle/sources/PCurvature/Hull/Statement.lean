import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Order.Filter.Ultrafilter.Basic

noncomputable section
namespace PCurvatureTheory.Hull
open Filter Topology NumberField Module Real NNReal
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {m σ κ Λ : Type}

abbrev Jet (m σ : Type) (W : ℕ) (R : Type) := m × (σ → Fin W) → R

structure Box (m σ : Type) where
  (I J : Type)
  [fintypeI : Fintype I]
  [fintypeJ : Fintype J]
  out : m → J
  degree : J → σ → ℝ≥0
  size : ℝ≥0
  centre : I → σ → ℂ
  radius : I → σ → ℝ
  radius_pos (i s) : 0 < radius i s
  bound : I → ℝ≥0

attribute [instance] Box.fintypeI Box.fintypeJ

def Box.body [Fintype σ] (B : Box m σ) (A : B.I → B.J → ℂ) (W N : ℕ) : Set (Jet m σ W ℂ) :=
  {x | ∃ f : B.J → MvPolynomial σ ℂ, (∀ j s, (f j).degreeOf s ≤ (B.degree j s : ℝ) * N) ∧ (∀ j k, ‖(f j).coeff k‖ ≤ (B.size : ℝ) ^ N) ∧
    (∀ i z, (∀ s, dist (z s) (B.centre i s) ≤ B.radius i s) → ‖∑ j, A i j * (f j).eval z‖ ≤ (B.bound i : ℝ) ^ N) ∧
    ∀ μ k, x (μ, k) = (f (B.out μ)).coeff (Finsupp.equivFunOnFinite.symm fun s => k s)}

def Low (r : ℝ) (v : κ → F) : Prop := ∀ k, IsIntegral ℤ (v k) ∧ house (v k) ≤ r

def hull [Fintype κ] (ι : F →+* ℂ) (B : Set (κ → ℂ)) (L a : ℝ) (N : ℕ) : Submodule F (κ → F) :=
  .span F {v | Low (exp (a * N)) v ∧ ∃ b ∈ B, ‖ι ∘ v - exp (a * N) • b‖ ≤ exp ((a - L) * N)}

def Box.hull [Fintype m] [Fintype σ] [DecidableEq σ] (B : Box m σ) (ι : F →+* ℂ) (A : B.I → B.J → F) (w : ℕ) (L a : ℝ) (N : ℕ) :
    Submodule F (Jet m σ (w * N) F) := Hull.hull ι (B.body (fun i j => ι (A i j)) (w * N) N) L a N

def Small (𝒰 : Filter ℕ) (a : ℕ → F) : Prop := Tendsto (fun N : ℕ => Height.logHeight₁ (a N) / N) 𝒰 (𝓝 0)

structure Orthogonal [Fintype Λ] (𝒰 : Filter ℕ) (ι : F →+* ℂ) (c : Λ → ℕ → ℂ) : Prop where
  moderate : ∃ C : ℝ, ∀ᶠ N : ℕ in 𝒰, ∀ l, exp (-C * N) ≤ ‖c l N‖ ∧ ‖c l N‖ ≤ exp (C * N)
  le_sum (a : Λ → ℕ → F) : (∀ l, Small 𝒰 (a l)) →
    ∀ ε > 0, ∀ᶠ N : ℕ in 𝒰, ∀ l, ‖ι (a l N) * c l N‖ ≤ exp (ε * N) * ‖∑ k, ι (a k N) * c k N‖

def Near [Fintype κ] (ι : F →+* ℂ) (S : Set (κ → ℂ)) (Z : Submodule F (κ → F)) (r d : ℝ) : Prop :=
  ∃ E : Submodule ℂ (κ → ℂ), finrank ℂ E ≤ d ∧ ∀ x ∈ S, ∃ z ∈ Submodule.span ℂ ((ι ∘ ·) '' (Z : Set (κ → F))) ⊔ E, ‖x - z‖ ≤ r

def lattice (Z : Submodule F (κ → F)) : Set (κ → 𝓞 F) := {v | (fun k => (v k : F)) ∈ Z}

def length [Fintype κ] (𝔞 : Ideal (𝓞 F)) (f : Matrix Λ κ (𝓞 F)) (Z : Submodule F (κ → F)) : ℝ :=
  log ((fun v => Ideal.Quotient.mk 𝔞 ∘ f.mulVec v) '' lattice Z).ncard

def onJets [Fintype σ] {R : Type} [Zero R] (f : Matrix Λ m R) (W : ℕ) : Matrix (Λ × (σ → Fin W)) (m × (σ → Fin W)) R :=
  .blockDiagonal fun _ => f

def Congruent (𝔞 : Ideal (𝓞 F)) (d : ℝ) (Z Z' : Submodule F (κ → F)) : Prop :=
  ∃ Y ≤ Z, finrank F Z ≤ finrank F Y + d ∧ ∀ v ∈ lattice Y, ∃ v' ∈ lattice Z', ∀ k, v k - v' k ∈ 𝔞

def lucas [Fintype σ] [DecidableEq σ] {W : ℕ} (p : ℕ) (φ : F ≃ₐ[ℚ] F) (Z : Submodule F (Jet m σ W F)) (W' : ℕ) : Submodule F (Jet m σ W' F) :=
  .span F {v | ∃ i : σ → Fin p, ∃ z ∈ Z, ∀ μ k, v (μ, k) = ∑ l with ∀ s, (k s : ℕ) = i s + p * l s, φ (z (μ, l))}

variable (ι : F →+* ℂ) (m σ) [Fintype m] [Fintype σ] [DecidableEq σ]

def PartOne : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → ∀ (Λ : Type) [Fintype Λ] (c : Λ → ℕ → ℂ), Orthogonal 𝒰 ι c → ∀ ε > 0, ∃ δ > 0,
  ∀ (B : Box m σ) (A : ℕ → B.I → B.J → F), (∀ i j, Small 𝒰 (A · i j)) →
  ∀ (B' : Box (Λ × m) σ) (A' : ℕ → B'.I → B'.J → F), (∀ i j, Small 𝒰 (A' · i j)) →
  ∀ (w : ℕ) (L a a' R R' : ℝ), a < a' → R' < R →
    let body N := B'.body (fun i j => ι (A' N i j)) (w * N) N
    let term N (b : Jet (Λ × m) σ (w * N) ℂ) l : Jet m σ (w * N) ℂ := fun k => c l N * b ((l, k.1), k.2)
    (∀ᶠ N : ℕ in 𝒰, Near ι {∑ l, term N b l | b ∈ body N} (B.hull ι (A N) w L a N) (exp (-R * N)) (δ * N ^ card σ)) →
    ∀ᶠ N : ℕ in 𝒰, Near ι {term N b l | (b ∈ body N) (l)} (B.hull ι (A N) w L a' N) (exp (-R' * N)) (ε * N ^ card σ)

def PartTwo : Prop :=
  ∀ (B : Box m σ) (A : B.I → B.J → F) (w : ℕ) (L a a' : ℝ), a < a' → ∀ (τ : F ≃ₐ[ℚ] F) (Λ : Type) [Fintype Λ] (f : Matrix Λ m (𝓞 F)), ∀ ε > 0,
    let Z := B.hull ι A w L a
    let Z' := B.hull ι (fun i j => τ (A i j)) w L a'
    let f' := f.map (τ • ·)
    (∀ᶠ N : ℕ in atTop, finrank F ((Z N).map (onJets (f.map ((↑) : _ → F)) _).mulVecLin) ≤
      finrank F ((Z' N).map (onJets (f'.map ((↑) : _ → F)) _).mulVecLin) + ε * (N : ℝ) ^ card σ) ∧
    ∀ 𝔞 ≠ (⊥ : Ideal (𝓞 F)), ∀ h : ℝ, ∀ᶠ N : ℕ in atTop,
      length (𝔞 ^ ⌊h * N⌋₊) (onJets f _) (Z N) ≤ length (𝔞 ^ ⌊h * N⌋₊) (onJets f' _) (Z' N) + ε * N ^ (card σ + 1)

def PartThree : Prop :=
  ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → ∀ (B : Box m σ) (A : B.I → B.J → F) (w : ℕ) (L a a' : ℝ), a < a' → ∀ ε > 0, ∃ h > (0 : ℝ),
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsPrime → ↑p ∈ 𝔭 → ∀ φ : F ≃ₐ[ℚ] F, (∀ x : 𝓞 F, φ • x - x ^ p ∈ 𝔭) →
  ∀ t > (0 : ℝ), ∀ᶠ N : ℕ in 𝒰,
    let n := ⌊t * N⌋₊
    let lower a := lucas p φ (B.hull ι A w L a n) (w * (p * n))
    let upper a := B.hull ι (fun i j => φ (A i j)) w L a (p * n)
    Congruent (𝔭 ^ ⌊h * n⌋₊) (ε * (p * n) ^ card σ) (lower a) (upper a') ∧ Congruent (𝔭 ^ ⌊h * n⌋₊) (ε * (p * n) ^ card σ) (upper a) (lower a')

def TheoremK : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (ι : F →+* ℂ), ¬ComplexEmbedding.IsReal ι →
  ∀ (m σ : Type) [Fintype m] [Fintype σ] [DecidableEq σ] [Nonempty σ], PartOne m σ ι ∧ PartTwo m σ ι ∧ PartThree m σ ι

end PCurvatureTheory.Hull
