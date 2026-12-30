import Mathlib

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination

def WeightLe {σ R : Type} [CommSemiring R] (w : σ → ℕ) (Q : MvPolynomial σ R) (y : ℕ) : Prop :=
  ∀ a ∈ Q.support, weight w a ≤ y

def TotalWeightLe {σ φ K : Type} [Field K] (w : σ → ℕ) (u : φ → ℕ)
    (G : MvPolynomial φ (Polynomial (MvPolynomial σ K))) (y : ℕ) : Prop :=
  ∀ β i, ∀ a ∈ ((G.coeff β).coeff i).support, weight w a + weight u β ≤ y

def Dependent (L A : Type) [Field L] [CommRing A] [Algebra L A] (t : ℕ) : Prop :=
  ∀ v : Fin (t + 1) → A, ¬ AlgebraicIndependent L v

def PolynomialDependent : Prop :=
  ∀ (L σ : Type) [Field L] [Fintype σ], Dependent L (Polynomial (MvPolynomial σ L)) (Fintype.card σ + 1)

def Normalisation : Prop :=
  ∀ (K L A Y : Type) [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A] [Algebra L A]
    [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y] (t : ℕ) (V : Submodule K A) (π : A →ₗ[K] Y),
    Dependent L A t → V.FG → Module.finrank K (V.map π) ≤ t →
    ∃ (V' : Submodule K A) (s : ℕ), V' ≤ V ∧ Module.finrank K V' ≤ t ∧ V'.map π = V.map π ∧
      Submodule.span L (V : Set A) ^ (s + 1) ≤
        Submodule.span L (V' : Set A) * Submodule.span L (V : Set A) ^ s ⊔ ⨆ j ≤ s, Submodule.span L (V : Set A) ^ j

def MonicSystem {φ B : Type} [CommRing B] (u a : φ → ℕ) (g : ℕ) (G : φ → MvPolynomial φ B) : Prop :=
  0 < g ∧ ∀ v, a v * u v = g ∧ ∀ β ∈ (G v - X v ^ a v).support, weight u β < g

def UniqueRemainder : Prop :=
  ∀ (φ B : Type) [Fintype φ] [CommRing B] (u a : φ → ℕ) (g : ℕ) (G : φ → MvPolynomial φ B), MonicSystem u a g G →
    ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
      (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

def RemainderWeight : Prop :=
  ∀ (σ φ K : Type) [Fintype φ] [Field K] (w : σ → ℕ) (u a : φ → ℕ) (g y : ℕ)
    (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))),
    MonicSystem u a g G → (∀ v, TotalWeightLe w u (G v) g) → TotalWeightLe w u F y →
    ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ TotalWeightLe w u R y

structure IsShift {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) : Prop where
  base : ∀ v ∉ Set.range f, τ (X v) = C (X v)
  lead : ∀ v, ∀ β ∈ (τ (X (f v)) - X v).support, weight (w ∘ f) β < w (f v)
  total : ∀ Q y, WeightLe w Q y → ∀ β, ∀ a ∈ ((τ Q).coeff β).support, weight w a + weight (w ∘ f) β ≤ y

def shifted {σ φ K : Type} [Field K] (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : MvPolynomial φ (Polynomial (MvPolynomial σ K)) :=
  C Polynomial.X * MvPolynomial.map Polynomial.C (τ Q)

structure FibreData {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ) : Prop where
  shift : IsShift w f τ
  fg : U.FG
  weightLe : ∀ Q ∈ U, WeightLe w Q γ
  lt : γ < g
  box : ∀ v, a v * w (f v) = g
  meets : ∃ R ∈ Ideal.span (U : Set (MvPolynomial σ K)), R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ

def MonicRelation : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ), FibreData w f τ U a γ g →
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial σ K) (M : Polynomial (MvPolynomial σ K)),
      (∀ v, h v ∈ U) ∧ M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      C M ∈ Ideal.span (insert (shifted τ f₀) (Set.range fun v => X v ^ a v + shifted τ (h v)))

def Determinant : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g δ : ℕ) (J : Ideal (MvPolynomial σ K)), FibreData w f τ U a γ g → δ < g →
    (∀ Q ∈ U, ∀ β, weight (w ∘ f) β ≤ δ → (τ Q).coeff β ∈ J) →
    ∃ R, R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ ∧ R ∈ J ^ {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard ∧
      WeightLe w R (γ * ∏ v, a v)

def Reduction : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Field K] [Infinite K] (J : Ideal (MvPolynomial σ K)),
    ∃ (g : Fin (Fintype.card σ + 1) → MvPolynomial σ K) (s : ℕ), (∀ i, g i ∈ J) ∧
      ∀ j, J ^ (s + j) ≤ Ideal.span (Set.range g) ^ j

def FrobeniusDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ K : Type) [Fintype σ] [Field K] [IsAlgClosed K] [CharP K p] (w : σ → ℕ) (S : Set σ)
    (J : Ideal (MvPolynomial σ K)) (R : MvPolynomial σ K) (ρ c : ℕ), 0 < ρ → R ≠ 0 → R ∈ supported K S →
    R ∈ J ^ ρ → WeightLe w R (c * ρ) →
    ∃ G, G ≠ 0 ∧ G ∈ supported K S ∧ G ∈ J ∧ WeightLe w G ((Fintype.card σ + 2) * c)

def DivisorSupported : Prop :=
  ∀ (σ K : Type) [Field K] (S : Set σ) (F R : MvPolynomial σ K), R ≠ 0 → R ∈ supported K S → F ∣ R → F ∈ supported K S

def TwoPolynomials : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Field K] (S : Set σ) (y : σ) (F G : MvPolynomial σ K), Irreducible F →
    F ∈ supported K S → G ∈ supported K S → ¬ F ∣ G →
    ∃ H ∈ Ideal.span {F, G}, H ≠ 0 ∧ H ∈ supported K (S \ {y})

def MonicRelationOf : Prop := PolynomialDependent → Normalisation → MonicRelation
def DeterminantOf : Prop := UniqueRemainder → RemainderWeight → DivisorSupported → MonicRelation → Determinant
def ReductionOf : Prop := PolynomialDependent → Normalisation → Reduction
def FrobeniusDescentOf : Prop := Reduction → FrobeniusDescent

end AbcNumberFields.Elimination
