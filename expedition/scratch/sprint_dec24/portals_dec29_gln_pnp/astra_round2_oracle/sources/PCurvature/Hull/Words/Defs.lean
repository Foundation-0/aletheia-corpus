import PCurvature.Hull.Statement
import Mathlib.RingTheory.FreeRing
import Mathlib.RingTheory.Binomial

noncomputable section
namespace PCurvatureTheory.Hull
open Filter Topology NumberField Module Real Polynomial
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {m σ κ κ' γ α : Type} [Fintype σ] [DecidableEq σ]

def rem (M : ℕ) (b : F) (n : ℕ) : Matrix (Fin M) (Fin M) F := .of fun q p => (X ^ p.1 %ₘ (X - C b) ^ n).coeff q

def band (M k k' : ℕ) : Matrix (Fin M) (Fin M) ℤ :=
  .of fun q p => (X ^ k * ∑ e ∈ .range (min k' M - k), C (Ring.choose (p.1 - k : ℤ) e) * (X - 1) ^ e : ℤ[X]).coeff q

def onLeg {M : ℕ} (s : σ) (a : Matrix (Fin M) (Fin M) F) : Matrix (σ → Fin M) (σ → Fin M) F :=
  .of fun q p => ∏ l, (if l = s then a else 1) (q l) (p l)

inductive Letter (F σ γ α : Type)
  | rem (s : σ) (b : F) (n : γ)
  | band (s : σ) (k k' : γ)
  | const (a : α)

abbrev Word (F σ γ α : Type) := FreeRing (Letter F σ γ α)

structure Env (F γ α : Type) [Field F] [NumberField F] where
  conj : F ≃ₐ[ℚ] F
  cut : γ → ℕ
  const : α → 𝓞 F

def Letter.eval (e : Env F γ α) (M : ℕ) : Letter F σ γ α → Matrix (σ → Fin M) (σ → Fin M) F
  | rem s b n => onLeg s (Hull.rem M (e.conj b) (e.cut n))
  | band s k k' => onLeg s ((Hull.band M (e.cut k) (e.cut k')).map (↑))
  | const a => (e.const a : F) • 1

def Word.eval (e : Env F γ α) (M : ℕ) : Word F σ γ α →+* Matrix (σ → Fin M) (σ → Fin M) F := FreeRing.lift (Letter.eval e M)

def Env.mat (e : Env F γ α) (M : ℕ) (W : Matrix κ' κ (Word F σ γ α)) : Matrix (κ' × (σ → Fin M)) (κ × (σ → Fin M)) F :=
  .of fun q p => Word.eval e M (W q.1 p.1) q.2 p.2

def step [Fintype κ] (T : Matrix κ' κ F) (r : ℝ) : Submodule F (κ → F) := .span F {x | Low r x ∧ Low r (T.mulVec x)}

structure Recipe (F m σ γ α : Type) where
  (I J : Type)
  [fintypeI : Fintype I]
  [fintypeJ : Fintype J]
  test : Matrix I J (Word F σ γ α)
  out : Matrix m J (Word F σ γ α)

attribute [instance] Recipe.fintypeI Recipe.fintypeJ

def Recipe.hull (R : Recipe F m σ γ α) (e : Env F γ α) (M : ℕ) (a : ℝ) : Submodule F (Jet m σ M F) :=
  (step (e.mat M R.test) (exp (a * M))).map (e.mat M R.out).mulVecLin

def Recipe.body (R : Recipe F m σ γ α) (ι : F →+* ℂ) (e : Env F γ α) (M : ℕ) : Set (Jet m σ M ℂ) :=
  ((e.mat M R.out).map ι).mulVec '' {x | ‖x‖ ≤ 1 ∧ ‖((e.mat M R.test).map ι).mulVec x‖ ≤ 1}

structure Fits (𝒰 : Filter ℕ) (share : γ → ℝ) (M : ℕ → ℕ) (cut : ℕ → γ → ℕ) : Prop where
  scale : ∃ t > (0 : ℝ), Tendsto (fun N : ℕ => (M N / N : ℝ)) 𝒰 (𝓝 t)
  share (c) : Tendsto (fun N => (cut N c / M N : ℝ)) 𝒰 (𝓝 (share c))

def Slight (𝒰 : Filter ℕ) (k : ℕ → α → 𝓞 F) : Prop := ∀ a, ∀ ε > 0, ∀ᶠ N : ℕ in 𝒰, house (k N a : F) ≤ exp (ε * N)

variable (F m σ) (𝒰 : Ultrafilter ℕ) [Fintype m]

def WordsOne (ι : F →+* ℂ) : Prop :=
  ∀ (Λ : Type) [Fintype Λ] (c : Λ → ℕ → ℂ), Orthogonal 𝒰 ι c → ∀ ε > 0, ∃ δ > 0,
  ∀ (γ α : Type) (share : γ → ℝ) (k : ℕ → α → 𝓞 F), Slight 𝒰 k → ∀ M cut, Fits 𝒰 share M cut →
  ∀ (B : Recipe F m σ γ α) (B' : Recipe F (Λ × m) σ γ α) (a a' R R' : ℝ), a < a' → R' < R →
    let e N : Env F γ α := ⟨1, cut N, k N⟩
    let term N (b : Jet (Λ × m) σ (M N) ℂ) l : Jet m σ (M N) ℂ := fun k => c l N * b ((l, k.1), k.2)
    (∀ᶠ N : ℕ in 𝒰, Near ι {∑ l, term N b l | b ∈ B'.body ι (e N) (M N)} (B.hull (e N) (M N) a) (exp (-R * N)) (δ * N ^ card σ)) →
    ∀ᶠ N : ℕ in 𝒰, Near ι {term N b l | (b ∈ B'.body ι (e N) (M N)) (l)} (B.hull (e N) (M N) a') (exp (-R' * N)) (ε * N ^ card σ)

def WordsTwo : Prop :=
  ∀ (γ α : Type) (share : γ → ℝ) (k : ℕ → α → 𝓞 F), Slight 𝒰 k → ∀ M cut, Fits 𝒰 share M cut →
  ∀ (B : Recipe F m σ γ α) (a a' : ℝ), a < a' → ∀ τ : F ≃ₐ[ℚ] F, ∀ ε > 0,
    let Z N := B.hull ⟨1, cut N, k N⟩ (M N) a
    let Z' N := B.hull ⟨τ, cut N, k N⟩ (M N) a'
    (∀ᶠ N : ℕ in 𝒰, finrank F (Z N) ≤ finrank F (Z' N) + ε * (N : ℝ) ^ card σ) ∧
    ∀ (Λ : Type) [Fintype Λ] (f : Matrix Λ m (𝓞 F)), ∀ β ≠ (0 : 𝓞 F), ∀ h > (0 : ℝ), ∀ᶠ N : ℕ in 𝒰,
      length (.span {β ^ ⌊h * N⌋₊}) (onJets f _) (Z N) ≤ length (.span {(τ • β) ^ ⌊h * N⌋₊}) (onJets f _) (Z' N) + ε * N ^ (card σ + 1)

def WordsThree : Prop :=
  ∀ (γ α : Type) (share : γ → ℝ) (k : α → 𝓞 F) (B : Recipe F m σ γ α) (a a' : ℝ), a < a' → ∀ ε > 0, ∃ h > (0 : ℝ),
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsPrime → ↑p ∈ 𝔭 → ∀ φ : F ≃ₐ[ℚ] F, (∀ x : 𝓞 F, φ • x - x ^ p ∈ 𝔭) →
  ∀ M cut cut', Fits 𝒰 share M cut → Fits 𝒰 share (p * M ·) cut' → ∀ᶠ N : ℕ in 𝒰,
    let lower a := lucas p 1 (B.hull ⟨φ, cut N, k⟩ (M N) a) (p * M N)
    let upper a := B.hull ⟨1, cut' N, k⟩ (p * M N) a
    Congruent (𝔭 ^ ⌊h * M N⌋₊) (ε * (p * M N) ^ card σ) (lower a) (upper a') ∧ Congruent (𝔭 ^ ⌊h * M N⌋₊) (ε * (p * M N) ^ card σ) (upper a) (lower a')

end PCurvatureTheory.Hull
