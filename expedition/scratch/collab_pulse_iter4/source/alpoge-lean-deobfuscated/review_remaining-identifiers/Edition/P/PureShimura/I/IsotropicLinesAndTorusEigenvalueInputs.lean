/- Reading edition
States isotropic line counts for small nondegenerate quadratic spaces mod p, orthogonality
of isotropic rank-one integral matrices mod p², torus eigenvalue data at fixed points, and
assembles these inputs into the main implication.
-/

import P.PureShimura.M.ModPFrobeniusLiftReductionSteps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
open normProduct (IsBoundedIsogeny Eqv DiagonalTorsion isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt)

def levelPowerOperator {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (p : ℕ) : Prop := (∀ β ∈ 𝓗, β⁻¹ ∈ 𝓗 ∧ (∀ γ ∈ Γ, γ * β ∈ 𝓗) ∧
  ∃ γ ∈ Γ, β⁻¹ * γ * β ∉ Γ) ∧ ∃ S : Finset G, S.card ≤ p + 1 ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def ProjectedTransportBound : Prop := ForAllLevelData fun T m _ V p _ _ _ _ r _ => T.IsCanonicalAction → m.MonomialRadical V → ∀ 𝓗, levelPowerOperator m.Γ 𝓗 p → ∀ δ ∈ 𝓗, ∀ (s : ℂˣ) x, s.1 ∈ AlgNumbers →
  V.valuation (s.1 * p ^ T.k) = 1 → BoxRow m m V s δ x → (∃ Φ φ, CongruenceData p s δ Φ r r φ) ∧ ∀ N ≤ m.Γ, (N.subgroupOf m.Γ).Normal →
    ¬ p ∣ N.relIndex m.Γ → ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ N, β⁻¹ * γ * β' ∈ m.Γ
def isotropic_rank_one_pair_orthogonal_mod_sq : Prop := ∀ (n p : ℕ) (κ B B' : SquareMatrix n ℤ) (x : Vec2 n (ZMod p)), p.Prime → p ≠ 2 → κᵀ = κ →
  (∀ A ∈ ({B, B'} : Set (SquareMatrix n ℤ)), sameValueAt (p ^ 2) (Aᵀ * κ * A) 0 ∧ ∃ u, u ≠ 0 ∧ A.map Int.cast = vecMulVec x u) → sameValueAt (p ^ 2) (Bᵀ * κ * B') 0
def isotropic_lines_card_le_succ : Prop := ∀ (n p : ℕ) [Fact p.Prime] (κ : SquareMatrix n (ZMod p)) (W : Submodule (ZMod p) (Vec2 n (ZMod p))), p ≠ 2 → κᵀ = κ →
  Module.finrank (ZMod p) W ≤ 3 → (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ κ *ᵥ y = 0) → x = 0) → (∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → x ⬝ᵥ κ *ᵥ x = 0 →
    x ⬝ᵥ κ *ᵥ y = 0 → y ⬝ᵥ κ *ᵥ y = 0 → ∃ c : ZMod p, y = c • x) ∧ ∃ S : Finset (Vec2 n (ZMod p)), S.card ≤ p + 1 ∧
      ∀ y ∈ W, y ⬝ᵥ κ *ᵥ y = 0 → y ≠ 0 → ∃ x ∈ S, ∃ c : ZMod p, y = c • x
structure firstRadius (D : Datum2) (𝔱 : RationalSubspace D.n) where
  r : ℕ
  e : Module.Basis (Fin r × Fin 3) ℂ (Vec2 D.n ℂ)
  alg : ∀ i j, IsAlgebraic ℚ (e i j)
  tor : ∀ σ, e (σ, 1) ∈ degreeBlock 𝔱
  wt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i
  ω : SquareMatrix D.n ℤ
  a : Fin r → ℂ
  lieCenter : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ e i = a i.1 • e i
  J : Fin (complexDimension2 D.L D.y₀) ↪ Fin r
  reduction_main2 : Complex.I • permutationTags D.y₀ = ∑ j, e (J j, 1)
def One (D : Datum2) (𝔱 : RationalSubspace D.n) : Prop := IsAdaptedSelfCentralizingSubspace D D.y₀ 𝔱 ∧ isAdaptedTripleBlock D.y₀ 𝔱 ⊤
def ExistsBoundedBaseRep : Prop := ∀ D 𝔱, One D 𝔱 → Nonempty (firstRadius D 𝔱)
def AdjointBasisCongruenceSpan : Prop := ∀ (D : Datum2) M, 0 < M → 3 ∣ M → D.IsMinimalLie ⊤ D.y₀ → ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (castMap2 '' (D.level2 M : Set (IntGL D.n)))
def firstRadius.H {D : Datum2} {𝔱 : RationalSubspace D.n} (ρ : firstRadius D 𝔱) (V : ValuationSubring ℂ) (p M : ℕ) (σ : Fin ρ.r) : Set (SquareMatrix D.n ℚ) :=
  {β | IsBoundedIsogeny D D p β ∧ Eqv p M β 1 ∧ Commute β (queryKey ρ.ω) ∧ (∀ i j, ((ρ.ω.map Int.cast - ρ.a σ • 1) * ratMatrixToComplex β : SquareMatrix D.n ℂ) i j ∈ V) ∧ ∃ i j, ratMatrixToComplex β i j ∉ V}
def RepSubgroupConjAndIndex : Prop := ∀ D 𝔱 (ρ : firstRadius D 𝔱) M, 0 < M → 3 ∣ M → D.IsMinimalLie ⊤ D.y₀ → ForAlmostAllPrimes fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* SquareMatrix D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.level2 M, μ g = queryKey γ.1) → (∀ γ ∈ D.level2 M, queryKey γ.1 ∈ Set.range μ) →
      levelPowerOperator Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → IsBoundedIsogeny D D d η → η * η' = 1 → Commute η (queryKey ρ.ω) →
    DiagonalTorsion ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def forAllPeriodPoints (P : ∀ (D : Datum2) (𝔱 : RationalSubspace D.n) (_ : firstRadius D 𝔱) (_ : ℕ) (T : AuxiliaryBounds), TorsionExponents T D → T.termModel → Prop) : Prop :=
  ∀ D 𝔱 ρ (C : D.ThetaFamilyData) M T o m, One D 𝔱 → 0 < M → 3 ∣ M → Is o 1 C M m → P D 𝔱 ρ M T o m
def LimitStructureStatement : Prop := forAllPeriodPoints fun _ _ _ _ _ _ m => ForAlmostAllPrimes fun _ V => m.MonomialRadical V
def CentralizerOrbitVanishing : Prop := forAllPeriodPoints fun D _ ρ _ T o m => ∃ x, o.pr x = D.y₀ ∧ m.CoordinatesIn AlgNumbers x ∧ ∀ d f, T.extendedDegree d f →
  (∀ g, Commute (o.mat g) (queryKey ρ.ω) → T.ev (g • x) f = 0) → f = 0
def torus_fixed_point_tangent_eigenvalues : Prop := forAllPeriodPoints fun D 𝔱 ρ _ T o m => ∀ x, o.pr x = D.y₀ → ∃ v, IsTangentDerivationFamily m x v ∧ ∀ δ, (∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) →
  ∃ (s : ℂˣ) (l : Fin ρ.r → ℂ), (∀ σ, ratMatrixToComplex (o.mat δ) *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0)) ∧ s.1 * (∏ j, l (ρ.J j)) ^ T.k = 1 ∧
    s • δ • x = x ∧ (∀ Φ, encodedChartWitness s δ Φ → ∀ i f, v i (Φ f) = l (ρ.J (i.cast o.can.2)) * v i f) ∧
      ∀ δ', (∀ a ∈ 𝔱, o.mat δ' *ᵥ a = a) → Commute δ δ'
def DiagonalAbsoluteValueEstimates : Prop := forAllPeriodPoints fun D 𝔱 ρ M T o m => ∃ (K : IntermediateField ℚ ℂ) (d : ℕ) (x : T.X), FiniteDimensional ℚ K ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ m.CoordinatesIn K x ∧ ForAlmostAllPrimes fun p V => TaggedIndex m V p ∧ m.MonomialRadical V ∧ m.CoordinateFamily V x ∧ (∀ σ, levelPowerOperator m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    ((∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1) → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), LevelFunction r →
      (∀ j, DiagonalTorsion ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, StructuralData p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (intCastMatrixHom m V j) / r (intCastMatrixHom m V l)) = (r (intCastMatrixHom m V j) / r (intCastMatrixHom m V l)) ^ p)
def reduction13 : Prop := ReductionDenominatorBound → totalVGram → exists_uniform_integral_denominator → VanishingSetReductionBound → RetractionForLocalCharts → ProjectedTransportBound → RepSubgroupConjAndIndex → LimitStructureStatement → CentralizerOrbitVanishing → torus_fixed_point_tangent_eigenvalues → DiagonalAbsoluteValueEstimates

end PureShimura2.ModPFrobenius
