import ZilberPink.Shimura.SpecialSubdomains.Statements
import ZilberPink.Shimura.LieTheory.Statements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.Top
open Matrix Complex MvPolynomial

abbrev ComplexSubfield₂ := IntermediateField ℚ ℂ
structure Pre (D : LieLatticeDatum) (E : ComplexSubfield₂) where
  m : ℕ
  r : Fin m → ℕ
  A : ∀ j, Matrix (Fin (r j)) (Fin (r j)) ℤ
  U : Fin m → RationalSubspace₃ D.n
  P : ∀ j, Lie.Pin D.L D.y₀ E (A j) (U j)
  cm : Lie.IsGaloisComplexMultiplicationField E
  sum : ⨆ j, U j = ⊤ ∧ ∀ i j, i ≠ j → U i ≤ D.cen (U j)
  typ : ∀ j, (P j).Full ∧ (A j)ᵀ = A j ∧ 2 ≤ r j ∧ ∃ σ, (P j).μ σ ≠ 0
def Pre.All {D : LieLatticeDatum} {E : ComplexSubfield₂} (p : Pre D E) : Prop :=
  ∀ j σ μ, Lie.IsWeylOrbitTranslate (p.A j) ((p.P j).μ σ) μ → ∃ σ', (p.P j).μ σ' = μ
def IsSelectedDatum₂ (D : LieLatticeDatum) : Prop := ∃ E, ∃ p : Pre D E, p.All
def Spl (r n : ℕ) (E : ComplexSubfield₂) : Prop := ∀ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν → ν r < 1 → ∀ f : Polynomial ℤ, f.Monic →
  f.natDegree ≤ n → ∀ a : ℂ, Polynomial.aeval a f = 0 → ∀ ε : ℝ, 0 < ε → ∃ b ∈ E, star b = b ∧ ν (a - b) < ε
def Form (D : LieLatticeDatum) (U₀ : RationalSubspace₃ D.n) : Prop := D.Sub U₀ ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ ω : SquareMatrix₁₁ D.n ℚ, (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ ∃ x ∈ U₀, v = ω *ᵥ x}
def IsSelectedDatum (D : LieLatticeDatum) (U₀ : RationalSubspace₃ D.n) : Prop := Form D U₀ ∧ ∃ E, ∃ p : Pre D E, p.All ∧
  ∃ r : ℕ, r.Prime ∧ 3 < r ∧ Spl r (Module.finrank ℚ U₀) E
structure MapsOntoSpecialLeaf (D D' : LieLatticeDatum) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : CoordVector D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  cen : ad D'.L ℝ z * qr α = 0 ∧ D'.der (D'.mt z) = ⊥
  mem : ∀ y ∈ D.X, qr α *ᵥ y + z ∈ D'.X
  ker : ∀ x, α *ᵥ x = 0 → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cq x = 0
def ComplexityBoundOnSet (S : Sys) (D : LieLatticeDatum) (O : Set (CoordVector D.n ℝ)) : Prop := ∃ c : ℕ, ∀ y ∈ O, ∀ k η, (S.C D).IsPointDefinedOver k y → (S.C D).House k y η →
  ∃ N, D.HasPointComplexity y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def ComplexityBoundSelected (S : Sys) : Prop := ∀ D U₀, IsSelectedDatum D U₀ → ComplexityBoundOnSet S D (rs U₀)

def IntegralStructureConstantsBasisLattice : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] [FiniteDimensional ℚ 𝔤], ∃ (n : ℕ) (L : LieLat n)
  (e : 𝔤 ≃ₗ[ℚ] CoordVector n ℚ), ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y
def SimpleIdealDecomposition : Prop := ∀ D : LieLatticeDatum, ∃ (m : ℕ) (F : Fin m → LieLatticeDatum) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ),
  (∀ j, Lie.Simple (F j).L ∧ (F j).y₀ ≠ 0 ∧ D.Hom (F j) (π j) ∧ (π j).rank = (F j).n) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cq x = 0
def SU : Prop := ∀ (D : LieLatticeDatum) E r A (P : Lie.Pin D.L D.y₀ E (r := r) A ⊤), Lie.IsGaloisComplexMultiplicationField E → P.Full → D.y₀ ≠ 0 →
  Lie.IsAbelianType A (Set.range P.μ) → ∃ D' α z, MapsOntoSpecialLeaf D D' α z ∧ Nonempty (Pre D' E)
def LargeCMExtensionExists : Prop := ∀ (s : Finset ComplexSubfield₂) (n : ℕ), (∀ E ∈ s, Lie.IsGaloisComplexMultiplicationField E) → ∃ (r : ℕ) (E : ComplexSubfield₂), r.Prime ∧ 3 < r ∧ Lie.IsGaloisComplexMultiplicationField E ∧ Spl r n E ∧
  ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def FiniteProductOfData : Prop := ∀ (m : ℕ) (F : Fin m → LieLatticeDatum), ∃ (D : LieLatticeDatum) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ),
  (∀ j x, ι j * ad (F j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, CoordVector (F j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, CoordVector (F j).n ℝ, ∑ j, qr (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (F j).X) ∧
  ∀ E, Lie.IsGaloisComplexMultiplicationField E → (∀ j, ∃ p : Pre (F j) E, p.All) → ∃ p : Pre D E, p.All
def AscentToCMExtension : Prop := ∀ (D : LieLatticeDatum) E', Nonempty (Pre D E') → ∃ n : ℕ, ∀ E, Lie.IsGaloisComplexMultiplicationField E → E' ≤ E →
  n * Module.finrank ℚ E' ≤ Module.finrank ℚ E → ∃ D' α, MapsOntoSpecialLeaf D D' α 0 ∧ Form D' (LinearMap.range α.mulVecLin) ∧
    ∃ p : Pre D' E, p.All
def EnlargementToSelected : Prop := ∀ D : LieLatticeDatum, ∃ D' α z U₀, MapsOntoSpecialLeaf D D' α z ∧ IsSelectedDatum D' U₀ ∧ ∀ y ∈ D.X, qr α *ᵥ y + z ∈ rs U₀
def EnlargementImplication : Prop := Lie.HarishChandraEmbedding → Lie.DomainChartAgreement → Lie.PinningExists → Lie.CMFieldExtension → Lie.MinusculeCoweightTable → SimpleIdealDecomposition → SU → LargeCMExtensionExists → FiniteProductOfData → AscentToCMExtension → EnlargementToSelected

def CountableFibresFinitePrimes : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ)),
  (∀ f ∈ 𝓡, ∀ μ, IsAlgebraic ℚ (f.coeff μ)) → (∀ p, {q | ∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0}.Countable) →
  ∃ c : ℕ, ∀ p q (k : ComplexSubfield₂) (s : ℂ) (η : ℝ), (∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0) → FiniteDimensional ℚ k → s ≠ 0 → 0 ≤ η →
    (∀ i : Option κ, s * i.elim 1 p ∈ k ∧ IsIntegral ℤ (s * i.elim 1 p) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * i.elim 1 p)‖ ≤ Real.exp η) →
    ∃ (k' : ComplexSubfield₂) (s' : ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ s' ≠ 0 ∧
      ∀ i : Option κ', s' * i.elim 1 q ∈ k' ∧ IsIntegral ℤ (s' * i.elim 1 q) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (s' * i.elim 1 q)‖ ≤ Real.exp (c * (η + 1))
def DegreeComparisonUnderLeafMap : Prop := ∀ (D D' : LieLatticeDatum) (C : D.Canon) (C' : D'.Canon) α z, MapsOntoSpecialLeaf D D' α z → ∃ c : ℕ, ∀ y k η, C.IsPointDefinedOver k y → C.House k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ C'.IsPointDefinedOver k' (qr α *ᵥ y + z) ∧
    C'.House k' (qr α *ᵥ y + z) (c * (η + 1))
def ComplexityDescentUnderLeafMap : Prop := ∀ (D D' : LieLatticeDatum) α z, MapsOntoSpecialLeaf D D' α z → ∃ c : ℕ, ∀ y ∈ D.X, ∀ N', D'.HasPointComplexity (qr α *ᵥ y + z) N' →
  ∃ N, D.HasPointComplexity y N ∧ N ≤ (N' + 2) ^ c
def DescentImplication : Prop := EnlargementToSelected → DegreeComparisonUnderLeafMap → ComplexityDescentUnderLeafMap → ∀ S, ComplexityBoundSelected S → EST S

end ShimuraZilberPink.Top
