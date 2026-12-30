import PCurvature.Hull.Use.Small
import Mathlib.Algebra.MvPolynomial.Equiv

noncomputable section
namespace PCurvatureTheory.Hull
open Filter NumberField Module Real NNReal Polynomial
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {T J m σ κ V : Type} [AddCommGroup V] [Module ℂ V]

inductive Combo (S : Set V) : ℝ → V → Prop
  | zero : Combo S 0 0
  | mem {x} : x ∈ S → Combo S 1 x
  | add {r s x y} : Combo S r x → Combo S s y → Combo S (r + s) (x + y)
  | smul {r x} (c : ℂ) : Combo S r x → Combo S (‖c‖ * r) (c • x)
  | mono {r s x} : Combo S r x → r ≤ s → Combo S s x

def conv (S : Set V) : Set V := {x | Combo S 1 x}

structure Scale (T : Type) where
  filter : Filter T
  N : T → ℕ
  tendsto : Tendsto N filter atTop
  coeffs : Subring (T → ℂ)
  slow : ∀ a ∈ coeffs, ∀ ε > 0, ∀ᶠ t in filter, ‖a t‖ ≤ exp (ε * N t)

abbrev Scale.small (ι : F →+* ℂ) {𝒰 : Filter ℕ} (top : 𝒰 ≤ atTop) : Scale ℕ where
  filter := 𝒰
  N N := N
  tendsto := top
  coeffs := (smallRing F top).map (ι.compLeft ℕ)
  slow := by rintro _ ⟨a, ha, rfl⟩ ε hε; exact Small.norm_le top ha ι hε

abbrev Scale.conj (ι : F →+* ℂ) : Scale ((F ≃ₐ[ℚ] F) × ℕ) where
  filter := atTop.comap Prod.snd
  N t := t.2
  tendsto := tendsto_comap
  coeffs := (RingHom.pi fun t : (F ≃ₐ[ℚ] F) × ℕ => ι.comp (t.1 : F →+* F)).range
  slow := by
    rintro _ ⟨a, rfl⟩ ε hε
    exact ((eventually_all.2 fun τ : F ≃ₐ[ℚ] F => (Small.const le_rfl (τ a)).norm_le le_rfl ι hε).comap Prod.snd).mono fun t h => h t.1

theorem Scale.mem_small (ι : F →+* ℂ) {𝒰 : Filter ℕ} (top : 𝒰 ≤ atTop) {a : ℕ → F} (h : Small 𝒰 a) : (fun N => ι (a N)) ∈ (small ι top).coeffs :=
  ⟨a, h, rfl⟩

theorem Scale.mem_conj (ι : F →+* ℂ) (a : F) : (fun t : (F ≃ₐ[ℚ] F) × ℕ => ι (t.1 a)) ∈ (conj ι).coeffs := ⟨a, rfl⟩

variable (𝓢 : Scale T)

def Within (S S' : T → Set V) : Prop := ∀ ε > 0, ∀ᶠ t in 𝓢.filter, ∀ x ∈ S t, Combo (S' t) (exp (ε * 𝓢.N t)) x

def Cut [Fintype J] (K : T → Set (J → MvPolynomial σ ℂ)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : I → J → 𝓢.coeffs) (c : I → σ → ℂ) (r : I → σ → ℝ) (b : I → ℝ≥0), (∀ i s, 0 < r i s) ∧
    ∀ᶠ t in 𝓢.filter, ∀ f, f ∈ K t ↔ ∀ i z, (∀ s, dist (z s) (c i s) ≤ r i s) → ‖∑ j, (A i j).1 t * (f j).eval z‖ ≤ (b i : ℝ) ^ 𝓢.N t

def degs (d : J → σ → ℝ≥0) (N : ℕ) : Set (J → MvPolynomial σ ℂ) := {f | ∀ j s, (f j).degreeOf s ≤ (d j s : ℝ) * N}

def Modest (S : T → Set (J → MvPolynomial σ ℂ)) : Prop := ∃ C, ∀ᶠ t in 𝓢.filter, ∀ f ∈ S t, ∀ j k, ‖(f j).coeff k‖ ≤ exp (C * 𝓢.N t)

def IsBox (S : T → Set (m → MvPolynomial σ ℂ)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (out : m → J) (d : J → σ → ℝ≥0) (K : T → Set _), Cut 𝓢 K ∧ Modest 𝓢 (fun t => degs d (𝓢.N t) ∩ K t) ∧
    ∀ᶠ t in 𝓢.filter, S t = (· ∘ out) '' (degs d (𝓢.N t) ∩ K t)

def Boxed (S : T → Set (m → MvPolynomial σ ℂ)) : Prop := ∃ B, IsBox 𝓢 B ∧ Within 𝓢 S B ∧ Within 𝓢 B S

def jet [Fintype σ] (W : ℕ) : (m → MvPolynomial σ ℂ) →ₗ[ℂ] Jet m σ W ℂ where
  toFun f k := (f k.1).coeff (Finsupp.equivFunOnFinite.symm fun s => k.2 s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hullOf [Fintype m] [Fintype σ] [DecidableEq σ] (ι : F →+* ℂ) (S : Set (m → MvPolynomial σ ℂ)) (w : ℕ) (L a : ℝ) (N : ℕ) :
    Submodule F (Jet m σ (w * N) F) := hull ι (conv (jet (w * N) '' S)) L a N

def Almost (d : ℝ) (Z Z' : Submodule F (κ → F)) : Prop := finrank F Z ≤ finrank F ↥(Z ⊓ Z') + d

def Geometric [Fintype m] [Fintype σ] [DecidableEq σ] (ι : F →+* ℂ) (𝓕 : Filter ℕ) (w : ℕ)
    (Z : (F ≃ₐ[ℚ] F) → ∀ N, Submodule F (Jet m σ (w * N) F)) : Prop :=
  ∀ ε > 0, ∃ S, Boxed (.conj ι) S ∧ ∃ L a a', a < a' ∧ ∀ τ, ∀ᶠ N : ℕ in 𝓕,
    Almost (ε * N ^ card σ) (Z τ N) (hullOf ι (S (τ, N)) w L a N) ∧ Almost (ε * N ^ card σ) (hullOf ι (S (τ, N)) w L a' N) (Z τ N)

def Boxed₁ (S : T → Set (m → ℂ[X])) : Prop := Boxed 𝓢 fun t => (fun f μ => toMvPolynomial () (f μ)) '' S t

def jet₁ (W : ℕ) : (m → ℂ[X]) →ₗ[ℂ] m × Fin W → ℂ where
  toFun f k := (f k.1).coeff k.2
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def hullOf₁ [Fintype m] (ι : F →+* ℂ) (S : Set (m → ℂ[X])) (w : ℕ) (L a : ℝ) (N : ℕ) : Submodule F (m × Fin (w * N) → F) :=
  hull ι (conv (jet₁ (w * N) '' S)) L a N

def Geometric₁ [Fintype m] (ι : F →+* ℂ) (w : ℕ) (Z : (F ≃ₐ[ℚ] F) → ∀ N, Submodule F (m × Fin (w * N) → F)) : Prop :=
  ∀ ε > 0, ∃ S, Boxed₁ (.conj ι) S ∧ ∃ L a a', a < a' ∧ ∀ τ, ∀ᶠ N : ℕ in atTop,
    Almost (ε * N) (Z τ N) (hullOf₁ ι (S (τ, N)) w L a N) ∧ Almost (ε * N) (hullOf₁ ι (S (τ, N)) w L a' N) (Z τ N)

def onJets₁ {Λ R : Type} [Zero R] (f : Matrix Λ m R) (W : ℕ) : Matrix (Λ × Fin W) (m × Fin W) R := .blockDiagonal fun _ => f

def lucas₁ {W : ℕ} (p : ℕ) (φ : F ≃ₐ[ℚ] F) (Z : Submodule F (m × Fin W → F)) (W' : ℕ) : Submodule F (m × Fin W' → F) :=
  .span F {v | ∃ i : Fin p, ∃ z ∈ Z, ∀ μ k, v (μ, k) = ∑ l ∈ Finset.univ.filter fun l : Fin W => (k : ℕ) = i + p * l, φ (z (μ, l))}

end PCurvatureTheory.Hull
