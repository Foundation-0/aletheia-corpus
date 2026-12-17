/- Reading edition
Embeds points of a Siegel–torus product as mixed period matrices, states a classification
of special subsets, and formulates real-coordinate transformation laws characterizing
Jacobi forms.
-/

import P.MixedShimura.M.MixedActionStructuralFacts

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n : ℕ}

def firstColumnMatrix {R ι : Type} [Zero R] (n : ℕ) (v : ι → R) : Matrix ι (Fin (n + 1)) R := Matrix.of fun i => Fin.cons (v i) 0
def size2 (y : Fin n → ℂ) : CoordinateFamily (n + 1) := diagonal (Fin.cons 0 fun j => log (y j) / (Real.pi * I))
def signMatrix (p : SiegelFiberTorusPoint g n) : CoordinateFamily (g + (n + 1)) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1 (firstColumnMatrix n p.2.1) (firstColumnMatrix n p.2.1)ᵀ (size2 p.2.2))
def hENondegenerate2 (n : ℕ) : Sub (n + 1) := Submodule.span ℚ {single 0 0 1}
def chartData2 (𝔥 : Lie g) (B : Submodule ℚ (SymplecticIndex g → ℚ)) (v₀ : SymplecticIndex g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (SiegelFiberTorusPoint g n) := {p | p.1 ∈ domain2 𝔥 ∧
      (∃ v ∈ spanOver2 ℝ (B : Set (SymplecticIndex g → ℚ)), p.2.1 = remaining_condition p.1 fun i => (v₀ i : ℝ) + v i) ∧
      ∃ w ∈ spanOver2 ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => hIdem4 ((w₀ j : ℂ) + w j)}
def SpecialSetClassification : Prop := ∀ g n M c 𝒯, Good g M c 𝒯 → ∀ D : AsympMonotone g (n + 1) M (hENondegenerate2 n),
  (∀ S', (S' ⊆ up (siegelBlockMatrices g (n + 1)) D.θ signMatrix (univ2 g n) ∧ D.SpecialSet2 S') ↔ ∃ 𝔥 B v₀ L w₀, (domain2 𝔥).Nonempty ∧
    (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧ S' = up (siegelBlockMatrices g (n + 1)) D.θ signMatrix (chartData2 𝔥 B v₀ L w₀)) ∧
  ∃ 𝔥 T, IsAdmissibleExtension 𝔥 T ∧ modular_uniform_below_budget g (hENondegenerate2 n) ≤ 𝔥 ∧ up (siegelBlockMatrices g (n + 1)) D.θ signMatrix (univ2 g n) = orbitSet (degree_closure_realization g (n + 1) M) (lieLocus 𝔥 T) ∧
    hFinMod 𝔥 T = g * (g + 1) / 2 + g + n + 1
def jacobiPhase (τ : CoordinateFamily g) (v : SymplecticIndex g → ℝ) : ℂ := (fun j => (v (.inr j) : ℂ)) ⬝ᵥ remaining_condition τ v
def twistedJacobiFunction (m : ℕ) (f : CoordinateFamily g → (Fin g → ℂ) → ℂ) (τ : CoordinateFamily g) (v : SymplecticIndex g → ℝ) : ℂ := f τ (remaining_condition τ v) * hIdem4 (-(m * jacobiPhase τ v))
def IsRealJacobiLaw (Γ : Subgroup (SubFamily g)) (k m : ℕ) (u : CoordinateFamily g → (SymplecticIndex g → ℝ) → ℂ) : Prop :=
  (∀ γ ∈ Γ, ∀ τ ∈ siegelProof g, ∀ v, u (act2 γ.1 τ) (toR (intToRat γ.1) *ᵥ v) = (den γ.1 τ).det ^ k * u τ v) ∧
  (∀ τ ∈ siegelProof g, ∀ v, ∀ l : SymplecticIndex g → ℤ, u τ (v + fun i => (l i : ℝ)) =
    hIdem4 (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ)) * u τ v) ∧
  ∀ (γ : SubFamily g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ siegelProof g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ v, ‖u (act2 γ.1 τ) v‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k
def JacobiRealModelStatement : Prop := ∀ g, (∀ τ ∈ siegelProof g, Function.Surjective (remaining_condition τ) ∧ ∀ (γ : SubFamily g) v,
    fiberAction γ.1 τ (remaining_condition τ v) = remaining_condition (act2 γ.1 τ) (toR (intToRat γ.1) *ᵥ v)) ∧
  ∀ (Γ : Subgroup (SubFamily g)) k m f, IsJacobiForm Γ k m f ↔
    DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ siegelProof g} ∧ IsRealJacobiLaw Γ k m (twistedJacobiFunction m f)

theorem colEmbed_transpose_mul {R ι : Type} [CommRing R] [Fintype ι] (p q : ι → R) :
    (firstColumnMatrix n q)ᵀ * firstColumnMatrix n p = (q ⬝ᵥ p) • single 0 0 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [firstColumnMatrix, Matrix.mul_apply, dotProduct, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem mul_colEmbed {R ι κ : Type} [CommRing R] [Fintype ι] (A : Matrix κ ι R) (p : ι → R) : A * firstColumnMatrix n p = firstColumnMatrix n (A *ᵥ p) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [firstColumnMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]
theorem colEmbed_add {R ι : Type} [AddZeroClass R] (p q : ι → R) : firstColumnMatrix n (p + q) = firstColumnMatrix n p + firstColumnMatrix n q := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [firstColumnMatrix]
theorem colEmbed_map {R S ι : Type} [Zero R] [Zero S] (f : R → S) (h : f 0 = 0) (p : ι → R) :
    (firstColumnMatrix n p).map f = firstColumnMatrix n fun i => f (p i) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [firstColumnMatrix, h]
theorem embedPoint_eq_pointToModel (τ : CoordinateFamily g) (v : SymplecticIndex g → ℝ) (y : Fin n → ℂ) :
    signMatrix (τ, remaining_condition τ v, y) = point2 τ (firstColumnMatrix n v) (size2 y + jacobiPhase τ v • single 0 0 1) := by
  have a : periodGraphQuotient τ * local_rules (firstColumnMatrix n v) = firstColumnMatrix n (remaining_condition τ v) := by rw [local_rules, colEmbed_map _ ofReal_zero, mul_colEmbed]; rfl
  have b : local_rules (firstColumnMatrix n v).toRows₂ = firstColumnMatrix n fun j => (v (.inr j) : ℂ) := colEmbed_map _ ofReal_zero fun j => v (.inr j)
  rw [point2, a, b, colEmbed_transpose_mul, colEmbed_transpose_mul, dotProduct_comm (remaining_condition τ v), signMatrix, jacobiPhase]
  congr 2
  module

end MixedShimura2.ProjectiveTransfer
