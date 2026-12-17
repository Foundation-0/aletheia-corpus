/- Reading edition
Sets up period domain data from an integral Lie lattice and base point, defining Hodge
strata, congruence subgroups, automorphic forms, cusp charts and Galois-equivariant
canonical models.
-/

import P.PureShimura.L.LieDomainZilberPinkFormulation
import P.Siegel.A.AbstractAtypicalIntersectionFramework

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix Complex MvPolynomial
open Siegel2 (NonzeroScalarProportional EventuallyOnPositiveMultiples HasTranscendenceDegreeAtMost partitionEntropy ex)

abbrev Vec2 (n : ℕ) (R : Type) := Fin n → R
abbrev SquareMatrix (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev RationalSubspace (n : ℕ) := Submodule ℚ (Vec2 n ℚ)
abbrev IntGL (n : ℕ) := GL (Fin n) ℤ
structure Datum2 where
  n : ℕ
  L : LieLattice2 n
  y₀ : Vec2 n ℝ
  mem : y₀ ∈ periodPoints2 L
section
variable {n n' : ℕ}
def countable_algebraicClosure_rat (x : Vec2 n ℚ) : Vec2 n ℝ := fun i => x i
def matrixCentralizer (x : Vec2 n ℤ) : Vec2 n ℚ := fun i => x i
def permutationTags (y : Vec2 n ℝ) : Vec2 n ℂ := fun i => y i
def project2 (U : RationalSubspace n) : Submodule ℝ (Vec2 n ℝ) := Submodule.span ℝ (countable_algebraicClosure_rat '' (U : Set (Vec2 n ℚ)))
def sameValueAt (N : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def orbitSet (Γ : Subgroup (IntGL n)) (S : Set (Vec2 n ℝ)) : Set (Vec2 n ℝ) := {y | ∃ γ ∈ Γ, ∃ y' ∈ S, y = act2 γ y'}
def IsRationallyIntertwined (u₁ : ℕ → SquareMatrix n ℤ) (secondSeq : ℕ → SquareMatrix n' ℤ) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N, 0 < N → sameValueAt N (secondSeq N * A) (B * u₁ N)
def IsModularlyIntertwined (u : ℕ → SquareMatrix n ℤ) (U U' : RationalSubspace n) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a, matrixCentralizer a ∈ U → ∃ b, matrixCentralizer b ∈ U' ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i
end

namespace Datum2
variable (D : Datum2)
abbrev X : Set (Vec2 D.n ℝ) := hermitianDomain2 D.L D.y₀
def Sub (U : RationalSubspace D.n) : Prop := ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ U
def TorsionMatrixCompatibility (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x ∈ project2 U
def IsAdmissibleExtension (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ y ∈ project2 U
def subspaceSlice (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) : Set (Vec2 D.n ℝ) := {y' ∈ D.X | y' - y ∈ project2 U}
def pp (y : Vec2 D.n ℝ) : Submodule ℝ (Vec2 D.n ℝ) := LinearMap.range (ad D.L ℝ y).mulVecLin
def hFinMod (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) : ℕ := Module.finrank ℝ ↥(project2 U ⊓ D.pp y) / 2
def IsMinimalLie (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) : Prop := D.TorsionMatrixCompatibility U y ∧ ∀ U', D.Sub U' → project2 U ⊓ D.pp y ≤ project2 U' → U ≤ U'
def partner (y : Vec2 D.n ℝ) : RationalSubspace D.n := sInf {U | D.Sub U ∧ y ∈ project2 U}
def sd (y : Vec2 D.n ℝ) : ℕ := D.hFinMod (D.partner y) y
def PrimePowerOrbitLocalSpec (U : RationalSubspace D.n) (N : ℕ) : Prop := 0 < N ∧ ∀ a, ∃ b, matrixCentralizer b ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • matrixCentralizer a - matrixCentralizer b) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0
def level2 (M : ℕ) : Subgroup (IntGL D.n) := Subgroup.closure {γ | IsAut2 D.L D.y₀ γ ∧ sameValueAt M γ.1 1}
def twistedKillingForm (y : Vec2 D.n ℝ) : SquareMatrix D.n ℝ := -(killingMatrix2 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))
def complexAdjoint (y : Vec2 D.n ℝ) : SquareMatrix D.n ℂ := ad D.L ℂ (permutationTags y)
def pm (y : Vec2 D.n ℝ) : SquareMatrix D.n ℂ := (2 : ℂ)⁻¹ • (I • D.complexAdjoint y - D.complexAdjoint y ^ 2)
def bracket2 (y : Vec2 D.n ℝ) : SquareMatrix D.n ℂ := -((2 : ℂ)⁻¹ • (I • D.complexAdjoint y + D.complexAdjoint y ^ 2))
def co (y₁ y : Vec2 D.n ℝ) : Vec2 D.n ℂ :=
  I • ((D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁))⁻¹ *ᵥ (D.pm y *ᵥ permutationTags y₁))
def e2 (Z : Vec2 D.n ℂ) : SquareMatrix D.n ℂ := 1 + ad D.L ℂ Z + (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2
def IsAdjointDomainShift (Z : Vec2 D.n ℂ) (x y : Vec2 D.n ℝ) : Prop :=
  y ∈ D.X ∧ D.bracket2 y *ᵥ (permutationTags y - D.e2 Z *ᵥ permutationTags x) = permutationTags y - D.e2 Z *ᵥ permutationTags x
def IsHolomorphicAtIdentity (f : Vec2 D.n ℝ → ℂ) : Prop :=
  ∃ φ : Vec2 D.n ℂ → ℂ, DifferentiableOn ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)
def LocalModelGrowth (y : ℂ → Vec2 D.n ℝ) : Prop := Siegel2.IsHolomorphicAtIdentity (fun t => D.co D.y₀ (y t)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.X) ∧
  ∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0
def PreservesPeriodFlag (v : SquareMatrix D.n ℂ) (y : Vec2 D.n ℝ) : Prop := D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.bracket2 y) * v * D.bracket2 y = 0
def polynomialGrowthFunctions : Set (Vec2 D.n ℝ → ℂ) := {f | D.IsHolomorphicAtIdentity f ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
def idx5 (g : SquareMatrix D.n ℂ) (y : Vec2 D.n ℝ) : ℂ := (D.bracket2 D.y₀ * g * D.e2 (D.co D.y₀ y) * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀)).det
def IsAutomorphicForm (M k : ℕ) (f : Vec2 D.n ℝ → ℂ) : Prop := f ∈ D.polynomialGrowthFunctions ∧
  ∀ γ ∈ D.level2 M, ∀ y ∈ D.X, f (act2 γ y) = D.idx5 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def Hom (D' : Datum2) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ ∀ y ∈ D.X, α.map (Rat.cast : ℚ → ℝ) *ᵥ y ∈ D'.X
def EquivariantBasisChanges (D' : Datum2) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := α.rank = D.n ∧ D.n = D'.n ∧ D.Hom D' α

structure NilpotentConeData where
  m : ℕ
  N : Fin m → Vec2 D.n ℤ
  K : Set (Vec2 D.n ℝ)
  hCompact2 : IsCompact K ∧ K ⊆ D.X
  ind : LinearIndependent ℤ N
  stabilizer_proj_eq_of_cond_indep : ∀ i j k, ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0
  pos : ∀ z : Fin m → ℂ, (∀ j, 0 ≤ (z j).im) → ∀ x ∈ D.X, ∃ y, D.IsAdjointDomainShift (∑ j, z j • fun i => (N j i : ℂ)) x y
  rowSchedule : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ K, ∀ y,
    D.IsAdjointDomainShift (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B
variable {D}
def NilpotentConeData.coordVal (c : D.NilpotentConeData) (z : Fin c.m → ℂ) : Vec2 D.n ℂ := ∑ j, z j • fun i => (c.N j i : ℂ)
def NilpotentConeData.set (c : D.NilpotentConeData) : Set (Vec2 D.n ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ c.K, D.IsAdjointDomainShift (c.coordVal fun j => I * t j) x y}
def NilpotentConeData.Ext (c : D.NilpotentConeData) (M : ℕ) {κ : Type} [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (Θ : (Fin c.m → ℂ) × Vec2 D.n ℂ → κ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Θ (Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K)) ∧
    (∀ p ∈ Metric.closedBall (0 : Fin c.m → ℂ) 1 ×ˢ (D.co D.y₀ '' c.K), ∀ T ∈ 𝒯, (∃ j, p.1 j = 0) → ∏ i ∈ T, Θ p i = 0) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x₀ ∈ c.K, ∀ᶠ x in nhdsWithin x₀ D.X, ∀ z y, (∀ j, -η < (z j).im) → D.IsAdjointDomainShift (c.coordVal z) x y →
      NonzeroScalarProportional (Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
variable (D)
structure Base (M : ℕ) {κ : Type} [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) : Prop where
  holomorphic : ∀ i, (fun y => θ y i) ∈ D.polynomialGrowthFunctions
  full : ∃ k, 0 < k ∧ ∀ j f, D.IsAutomorphicForm M (k * j) f ↔
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
  model : Siegel2.F.ImportedModel D.X θ 𝒯
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, NonzeroScalarProportional (θ y) (θ y') ↔ ∃ γ ∈ D.level2 M, y' = act2 γ y
  theta_tangent_eq_zero_of_proportional : ∀ y, D.LocalModelGrowth y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  ext : ∀ c : D.NilpotentConeData, ∃ Θ, c.Ext M θ 𝒯 Θ
  low : ∃ 𝒞 : Set D.NilpotentConeData, 𝒞.Finite ∧ (∀ y ∈ D.X, ∃ γ ∈ D.level2 M, ∃ c ∈ 𝒞, act2 γ y ∈ c.set) ∧
    ∀ c ∈ 𝒞, ∃ Θ, c.Ext M θ 𝒯 Θ ∧ ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0
abbrev CombinedMaskIndex := (ℂ ≃+* ℂ) → Vec2 D.n ℝ → Vec2 D.n ℝ → (ℕ → SquareMatrix D.n ℤ) → Prop
structure ThetaFamilyData where
  r : ℕ → ℕ
  θ : ∀ M, Vec2 D.n ℝ → Fin (r M) → ℂ
  𝒯 : ∀ M, Finset (Finset (Fin (r M)))
  ζ : ℕ → ℂ
  GaloisCompatibleData : D.CombinedMaskIndex
  base : ∀ M, 0 < M → 3 ∣ M → D.Base M (θ M) (𝒯 M) ∧ IsAlgebraic ℚ (ζ M)
  wf : ∀ σ y y' u, GaloisCompatibleData σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ sameValueAt 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      sameValueAt N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  ex : ∀ M σ, 0 < M → 3 ∣ M → σ (ζ M) = ζ M → (∀ y ∈ D.X, ∃ y' u, GaloisCompatibleData σ y y' u ∧ sameValueAt M (u M) 1) ∧
    ∀ y y' u, GaloisCompatibleData σ y y' u → sameValueAt M (u M) 1 → Siegel2.F.GaloisRelated D.X (θ M) σ y y'
  one : ∀ y ∈ D.X, ∀ y' u, GaloisCompatibleData (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.level2 3, y' = act2 γ y ∧ ∀ N, 0 < N → sameValueAt N (u N) γ.1
  inv : ∀ σ y y' u, GaloisCompatibleData σ y y' u → ∃ u', GaloisCompatibleData σ.symm y' y u' ∧ ∀ N, 0 < N → sameValueAt N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', GaloisCompatibleData σ y y' u → GaloisCompatibleData σ' y' y'' u' → GaloisCompatibleData (σ.trans σ') y y'' fun N => u' N * u N
  lin : ∀ M σ y y' u, 0 < M → 3 ∣ M → GaloisCompatibleData σ y y' u → ∃ A : Matrix (Fin (r M)) (Fin (r M)) ℂ, A.det ≠ 0 ∧
    ∀ x ∈ D.X, (∃ x' v, GaloisCompatibleData σ x x' v ∧ sameValueAt M (v M) (u M)) ∧
      ∀ x' v, GaloisCompatibleData σ x x' v → sameValueAt M (v M) (u M) → NonzeroScalarProportional (fun i => σ (θ M x i)) (A *ᵥ θ M x')
end Datum2

structure Scheme2 where
  C : ∀ D : Datum2, D.ThetaFamilyData

end PureShimura2
