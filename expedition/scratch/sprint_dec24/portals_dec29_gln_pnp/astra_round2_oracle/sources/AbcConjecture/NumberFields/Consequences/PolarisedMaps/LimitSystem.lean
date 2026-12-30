module
public import AbcConjecture.NumberFields.Consequences.PolarisedMaps.Statement
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.Defs
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.ProductFormulas

@[expose] public section

noncomputable section
namespace AbcNumberFields.Polarised
open Module MvPolynomial Filter Height Real
open AbcNumberFields.V (Point)
open AbcNumberFields.V.Sharp (Ambient absAt AmbientExists)

abbrev Place : Type := Option Nat.Primes

def Tame (y : Place → ℝ) (C : ℝ) : Prop := (Function.support y).Finite ∧ ∑ᶠ w, |y w| ≤ C ∧
  ∑ᶠ (q : Nat.Primes) (_ : y (some q) ≠ 0), log (q : ℕ) ≤ C
def spanHeight {r t : ℕ} (y : Fin t → Place → ℝ) (B : Fin r → Fin t → ℚ) : ℝ := ∑ᶠ w, log (⨆ s : Fin r ↪ Fin t,
  absAt w (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y (s e) w))
def polyNorm {t : ℕ} (y : Fin t → Place → ℝ) (w : Place) (Λ : MvPolynomial (Fin t) ℚ) : ℝ :=
  ⨆ m : Λ.support, absAt w (Λ.coeff m) * exp (∑ b, m.1 b * y b w)
def Positive {t : ℕ} (y : Fin t → Place → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (T : ℕ) (H e : ℝ) : Prop :=
  ∀ T' ≤ T, ∀ Λ : Finset (Fin t) → MvPolynomial (Fin t) ℚ,
    (∀ s, (Λ s).IsHomogeneous T' ∧ (∀ m, logHeight₁ ((Λ s).coeff m) ≤ H) ∧ ∀ u ∈ Ω, eval u (Λ s) = eval u (Λ ∅)) →
    (∃ u ∈ E, eval u (Λ ∅) ≠ 0) → ∀ σ : Place → Finset (Fin t), -(T' * e) ≤ ∑ᶠ w, log (polyNorm y w (Λ (σ w)))
def HasHull {t : ℕ} (y : Fin t → Place → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (e : ℝ) : Prop :=
  ∃ (r : ℕ) (B : Fin r → Fin t → ℚ), LinearIndependent ℚ B ∧ E ≤ Submodule.span ℚ (Set.range B) ∧
    (∀ a, B a ∈ Ω) ∧ spanHeight y B ≤ e
def Hull : Prop := ∀ (t : ℕ) (C : ℝ), ∀ δ > (0 : ℝ), ∃ (T : ℕ) (H J₀ : ℝ), ∀ J ≥ J₀, ∀ ε ≥ (0 : ℝ),
  ∀ (y : Fin t → Place → ℝ) (E : Submodule ℚ (Fin t → ℚ)) (G : Set (Fin t → ℚ)),
    (∀ b, Tame (y b) (C * J) ∧ ∑ᶠ w, y b w ≤ ε * J) → (∀ u ∈ G, ∀ b, logHeight₁ (u b) ≤ C * J) →
    E ≤ Submodule.span ℚ G → Positive y E (Submodule.span ℚ G) T (H * J) (ε * J) →
      HasHull y E (Submodule.span ℚ G) ((δ + 3 * t ^ 2 * ε) * J)

structure Scale : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : Ambient U J fun _ => ℚ

def Scale.Mem (𝒮 : Scale) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ)) (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def Scale.support (𝒮 : Scale) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ) (w : Place) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (absAt w (𝒮.𝔸.val i (g a)))

def FrobeniusFormula : Prop := ∀ (𝒮 : Scale) (γ φ : Type) [Fintype γ] [Fintype φ] (g : γ → 𝒮.𝔸.L)
  (V : φ → Finset (γ → ℚ)) (C : ℕ), (∀ a, g a ≠ 0) →
  (∀ p : ℕ, p.Prime → C < p → ∃ (m : ℕ) (A : Fin m → MvPolynomial γ ℤ) (R : Fin m → φ → MvPolynomial γ ℤ),
    (∀ j, (A j).totalDegree ≤ C * p) ∧
    (∀ j c, ∀ ν ∈ (R j c).support, ∃ η ∈ convexHull ℚ (V c : Set (γ → ℚ)), ∀ a, |(ν a : ℚ) - p * η a| ≤ C) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [CharP S p] (z : Point 𝒮.𝔸.L S), (∀ a, g a ∈ z.A ∧ (g a)⁻¹ ∈ z.A) →
      ∀ c, (∀ j c', aeval (fun a => z.val (g a)) (R j c - R j c') = 0) ∧
        aeval (fun a => z.val (g a)) (∑ j, A j * R j c) = 1) →
  ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ σ : Place → φ,
    -(ε * 𝒮.J i) ≤ ∑ᶠ w, 𝒮.support g (V (σ w)) i w

structure System extends Scale where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  stable : ∀ j x, toScale.Mem (P (j + 1)) x → toScale.Mem (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toScale.Mem (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  spans : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  generates : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
abbrev Vec : Type := Fin (𝒯.M + 1) → 𝒯.𝔸.L
abbrev Poly : Type := MvPolynomial (Fin (𝒯.M + 1)) 𝒯.𝔸.L
def Generic (S : Set 𝒯.𝔸.L) (x : 𝒯.Vec) : Prop := (∀ j, 𝒯.toScale.Mem (𝒯.P j) x) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in 𝒯.U, ∑ᶠ q : Nat.Primes, |log (⨆ a, absAt (some q) (𝒯.𝔸.val i (x a)))| ≤ ε * 𝒯.J i) ∧
  ∀ g : 𝒯.Poly, (∀ m, g.coeff m ∈ Subfield.closure S) → eval x g = 0 → g ∈ 𝒯.I
def IsPool (S : Set 𝒯.𝔸.L) (x : ℕ → 𝒯.Vec) : Prop := ∀ b, 𝒯.Generic (S ∪ {y | ∃ b' < b, ∃ a, y = x b' a}) (x b)
def bracket (x : ℕ → 𝒯.Vec) (s : Fin (𝒯.M + 1) → ℕ) : 𝒯.𝔸.L := (Matrix.of fun a e => x (s a) e).det
def values (i : ℕ) (Δ : 𝒯.Poly) (k : ℕ) (x : ℕ → 𝒯.Vec) (t : ℕ) : Submodule ℚ (Fin t → ℚ) := Submodule.span ℚ
  {u | ∃ m : Fin (𝒯.M + 1) →₀ ℕ, m.degree = k ∧ u = fun b : Fin t => 𝒯.𝔸.val i (eval (x b) (Δ * monomial m 1))}
def Weighted (Q : ∀ t : ℕ, (ℕ → Fin t → Place → ℝ) → (ℕ → Submodule ℚ (Fin t → ℚ)) →
    (ℕ → Submodule ℚ (Fin t → ℚ)) → ℝ → Prop) : Prop :=
  ∃ (Δ : 𝒯.Poly) (c : ℕ) (S : Set 𝒯.𝔸.L), Δ.IsHomogeneous c ∧ Δ ∉ 𝒯.I ∧ S.Countable ∧ ∀ x, 𝒯.IsPool S x →
    ∃ C : ℕ → ℝ, ∀ ε > (0 : ℝ), ∃ v g : ℕ → ℕ → Place → ℝ,
      (∀ b, ∀ᶠ i in 𝒯.U, Tame (v i b) (C b * 𝒯.J i) ∧ Tame (g i b) (C b * 𝒯.J i) ∧
        ∑ᶠ w, v i b w ≤ ε * 𝒯.J i ∧ ∑ᶠ w, g i b w ≤ ε * 𝒯.J i) ∧
      ∀ t k : ℕ, Q t (fun i b w => v i b w + k * g i b w) (fun i => 𝒯.values i Δ k x t)
        (fun i => 𝒯.values i 1 (k + c) x t) ((k + 1) * ε)
end System

def Saturation : Prop := ∀ (𝒯 : System) (S : Set 𝒯.𝔸.L), S.Countable →
  (∀ P' : ℕ → Set (Fin (𝒯.M + 1) → ℚ), (∀ i, ∀ y ∈ P' i, ∀ c : ℚ, c ≠ 0 → c • y ∈ P' i) →
    (∀ j g, (∀ x, 𝒯.toScale.Mem (fun i => 𝒯.P j i ∩ P' i) x → eval x g = 0) → g ∈ 𝒯.I) →
      ∃ x, 𝒯.Generic S x ∧ 𝒯.toScale.Mem P' x) ∧
  ∀ x, 𝒯.Generic (S ∪ {y | ∃ l m, y = (𝒯.f l).coeff m}) x → ∃ c : 𝒯.𝔸.L, 𝒯.Generic S (c • lift 𝒯.f x)
def Weights : Prop := ∀ 𝒯 : System, 𝒯.Weighted fun _ y E Ω e => ∀ (T : ℕ) (H : ℝ), ∀ᶠ i in 𝒯.U,
  Positive (y i) (E i) (Ω i) T (H * 𝒯.J i) (e * 𝒯.J i)
def Tight : Prop := ∀ 𝒯 : System, 𝒯.Weighted fun t y E Ω e => ∀ᶠ i in 𝒯.U,
  HasHull (y i) (E i) (Ω i) ((1 + 3 * t ^ 2) * e * 𝒯.J i)
def Rigid : Prop := ∀ 𝒯 : System, ∃ S : Set 𝒯.𝔸.L, S.Countable ∧ ∀ x, 𝒯.IsPool S x →
  ∀ s₁ s₂ s₃ s₄ : Fin (𝒯.M + 1) → ℕ,
    Finset.univ.val.map s₁ + Finset.univ.val.map s₂ = Finset.univ.val.map s₃ + Finset.univ.val.map s₄ →
      𝒯.𝔸.Slow (𝒯.bracket x s₁ * 𝒯.bracket x s₂ / (𝒯.bracket x s₃ * 𝒯.bracket x s₄))

def FrobeniusFormulaOf : Prop := (AbcNumberFields.V.ProductFormula fun _ => True) → FrobeniusFormula
def TightOf : Prop := Hull → Weights → Tight
def RigidOf : Prop := Tight → Rigid
def ReductionOf : Prop := AmbientExists → Saturation → Rigid → StableBound 1

end AbcNumberFields.Polarised
