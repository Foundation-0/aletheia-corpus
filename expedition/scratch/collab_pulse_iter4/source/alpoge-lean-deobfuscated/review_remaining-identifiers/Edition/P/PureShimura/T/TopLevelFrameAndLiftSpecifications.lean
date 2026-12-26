/- Reading edition
Introduces weight frames over number fields, rational subspaces with spanning commutants,
compatible Galois lifts, and the propositional inputs whose combination is meant to yield
the main kernel bound.
-/

import P.PureShimura.L.LieDomainGeometryAndGaloisHypotheses
import P.PureShimura.L.LieLatticeHodgeSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Top
open Matrix Complex MvPolynomial

abbrev TriBits := IntermediateField ℚ ℂ
structure FrameReduction (D : Datum2) (E : TriBits) where
  m : ℕ
  r : Fin m → ℕ
  A : ∀ j, Matrix (Fin (r j)) (Fin (r j)) ℤ
  U : Fin m → RationalSubspace D.n
  P : ∀ j, Lie.RationalSlTwoFrame D.L D.y₀ E (A j) (U j)
  cm : Lie.IsSpecialPoint E
  sum : ⨆ j, U j = ⊤ ∧ ∀ i j, i ≠ j → U i ≤ D.lieCenter (U j)
  bounded_equiv_of_indep_specialization : ∀ j, (P j).IsGaloisCompatible2 ∧ (A j)ᵀ = A j ∧ 2 ≤ r j ∧ ∃ σ, (P j).μ σ ≠ 0
def FrameReduction.everyAtom {D : Datum2} {E : TriBits} (p : FrameReduction D E) : Prop :=
  ∀ j σ μ, Lie.wronskianDet2 (p.A j) ((p.P j).μ σ) μ → ∃ σ', (p.P j).μ σ' = μ
def IsVariableOrZero (D : Datum2) : Prop := ∃ E, ∃ p : FrameReduction D E, p.everyAtom
def IteratedContraction (r n : ℕ) (E : TriBits) : Prop := ∀ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν → ν r < 1 → ∀ f : Polynomial ℤ, f.Monic →
  f.natDegree ≤ n → ∀ a : ℂ, Polynomial.aeval a f = 0 → ∀ ε : ℝ, 0 < ε → ∃ b ∈ E, star b = b ∧ ν (a - b) < ε
def CoordDual (D : Datum2) (U₀ : RationalSubspace D.n) : Prop := D.Sub U₀ ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ ω : SquareMatrix D.n ℚ, (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ ∃ x ∈ U₀, v = ω *ᵥ x}
def boundedSubspaceWithPrime (D : Datum2) (U₀ : RationalSubspace D.n) : Prop := CoordDual D U₀ ∧ ∃ E, ∃ p : FrameReduction D E, p.everyAtom ∧
  ∃ r : ℕ, r.Prime ∧ 3 < r ∧ IteratedContraction r (Module.finrank ℚ U₀) E
structure HasCompatibleGaloisLift (D D' : Datum2) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : Vec2 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  lieCenter : ad D'.L ℝ z * realMatrix α = 0 ∧ D'.shiftDerivation (D'.partner z) = ⊥
  mem : ∀ y ∈ D.X, realMatrix α *ᵥ y + z ∈ D'.X
  ker : ∀ x, α *ᵥ x = 0 → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0
def hasPolynomialKernelBound (S : Scheme2) (D : Datum2) (O : Set (Vec2 D.n ℝ)) : Prop := ∃ c : ℕ, ∀ y ∈ O, ∀ k η, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
  ∃ N, D.KernelTestBounds y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def DomainConstantBound (S : Scheme2) : Prop := ∀ D U₀, boundedSubspaceWithPrime D U₀ → hasPolynomialKernelBound S D (project2 U₀)

def FrobHodgeFrameDivisibility : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] [FiniteDimensional ℚ 𝔤], ∃ (n : ℕ) (L : LieLattice2 n)
  (e : 𝔤 ≃ₗ[ℚ] Vec2 n ℚ), ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y
def boundedQuotientFamily : Prop := ∀ D : Datum2, ∃ (m : ℕ) (F : Fin m → Datum2) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ),
  (∀ j, Lie.IsIrreducibleRational (F j).L ∧ (F j).y₀ ≠ 0 ∧ D.Hom (F j) (π j) ∧ (π j).rank = (F j).n) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0
def boundedAbelianFrameLift : Prop := ∀ (D : Datum2) E r A (P : Lie.RationalSlTwoFrame D.L D.y₀ E (r := r) A ⊤), Lie.IsSpecialPoint E → P.IsGaloisCompatible2 → D.y₀ ≠ 0 →
  Lie.Ab A (Set.range P.μ) → ∃ D' α z, HasCompatibleGaloisLift D D' α z ∧ Nonempty (FrameReduction D' E)
def boundedCommonFieldExtension : Prop := ∀ (s : Finset TriBits) (n : ℕ), (∀ E ∈ s, Lie.IsSpecialPoint E) → ∃ (r : ℕ) (E : TriBits), r.Prime ∧ 3 < r ∧ Lie.IsSpecialPoint E ∧ IteratedContraction r n E ∧
  ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def BlockDiagonalFactorization : Prop := ∀ (m : ℕ) (F : Fin m → Datum2), ∃ (D : Datum2) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ),
  (∀ j x, ι j * ad (F j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, Vec2 (F j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, Vec2 (F j).n ℝ, ∑ j, realMatrix (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (F j).X) ∧
  ∀ E, Lie.IsSpecialPoint E → (∀ j, ∃ p : FrameReduction (F j) E, p.everyAtom) → ∃ p : FrameReduction D E, p.everyAtom
def DimensionUltraproduct : Prop := ∀ (D : Datum2) E', Nonempty (FrameReduction D E') → ∃ n : ℕ, ∀ E, Lie.IsSpecialPoint E → E' ≤ E →
  n * Module.finrank ℚ E' ≤ Module.finrank ℚ E → ∃ D' α, HasCompatibleGaloisLift D D' α 0 ∧ CoordDual D' (LinearMap.range α.mulVecLin) ∧
    ∃ p : FrameReduction D' E, p.everyAtom
def boundedAffineSubspaceLift : Prop := ∀ D : Datum2, ∃ D' α z U₀, HasCompatibleGaloisLift D D' α z ∧ boundedSubspaceWithPrime D' U₀ ∧ ∀ y ∈ D.X, realMatrix α *ᵥ y + z ∈ project2 U₀
def affineSubspaceLiftFromInputs : Prop := Lie.Comparison2 → Lie.PeriodDomainCompatibility → Lie.boundedFullFrameExists → Lie.ResiduePowerLifting → Lie.MinusculeAbelianDichotomy → boundedQuotientFamily → boundedAbelianFrameLift → boundedCommonFieldExtension → BlockDiagonalFactorization → DimensionUltraproduct → boundedAffineSubspaceLift

def RelativeScaledBasisBound : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ)),
  (∀ f ∈ 𝓡, ∀ μ, IsAlgebraic ℚ (f.coeff μ)) → (∀ p, {q | ∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0}.Countable) →
  ∃ c : ℕ, ∀ p q (k : TriBits) (s : ℂ) (η : ℝ), (∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0) → FiniteDimensional ℚ k → s ≠ 0 → 0 ≤ η →
    (∀ i : Option κ, s * i.elim 1 p ∈ k ∧ IsIntegral ℤ (s * i.elim 1 p) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * i.elim 1 p)‖ ≤ Real.exp η) →
    ∃ (k' : TriBits) (s' : ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ s' ≠ 0 ∧
      ∀ i : Option κ', s' * i.elim 1 q ∈ k' ∧ IsIntegral ℤ (s' * i.elim 1 q) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (s' * i.elim 1 q)‖ ≤ Real.exp (c * (η + 1))
def HeightTransfer4 : Prop := ∀ (D D' : Datum2) (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData) α z, HasCompatibleGaloisLift D D' α z → ∃ c : ℕ, ∀ y k η, C.Support2 k y → C.HasIntegralHeightBound k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ C'.Support2 k' (realMatrix α *ᵥ y + z) ∧
    C'.HasIntegralHeightBound k' (realMatrix α *ᵥ y + z) (c * (η + 1))
def kernelBoundTransfer : Prop := ∀ (D D' : Datum2) α z, HasCompatibleGaloisLift D D' α z → ∃ c : ℕ, ∀ y ∈ D.X, ∀ N', D'.KernelTestBounds (realMatrix α *ᵥ y + z) N' →
  ∃ N, D.KernelTestBounds y N ∧ N ≤ (N' + 2) ^ c
def reductionImpliesMain : Prop := boundedAffineSubspaceLift → HeightTransfer4 → kernelBoundTransfer → ∀ S, DomainConstantBound S → uniformKernelLevelBound S

end PureShimura2.Top
