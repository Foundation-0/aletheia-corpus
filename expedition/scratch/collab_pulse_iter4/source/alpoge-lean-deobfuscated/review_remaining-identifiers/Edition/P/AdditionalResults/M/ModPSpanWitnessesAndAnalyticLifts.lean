/- Reading edition
States Cartier operator compatibility with products, existence of mod p span witnesses,
and derivation lifts through reductions, then assembles these inputs into the final
uniform and quantitative conclusions.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.M.ModPReductionHypothesisStatements

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)
section cmFieldPropertiesProof
variable {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] (p : ℕ) (y : κ → R) (C : R →+ R) (Θ F : Submodule Ω R)
def CartierImageCondition : Prop := ∀ h ∈ F, ∃ g ∈ Θ, ∀ c : Ω, C (c • g) = C (c • ∏ i, y i ^ (p - 1)) * h
def IsRightInvertible : Prop := (∀ g ∈ Θ, C g ∈ F) ∧ CartierImageCondition p y C Θ F
def endoRange {L S : Type} [Field L] [Field S] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end cmFieldPropertiesProof
def ForAllPrimeFrameData (P : ∀ (_ : ℕ) (k Ω R τ κ : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ],
    (τ → Ω) → (κ → R) → (τ ⊕ κ → Derivation k R R) → (R →+ R) → Prop) : Prop :=
  ∀ (p : ℕ) (k Ω R τ κ : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ]
    [DecidableEq κ] [CharP k p] [PerfectField k] t y D₀ D C, p.Prime → Frame2 (k := k) t D₀ → Frame2 (Sum.elim (algebraMap Ω R ∘ t) y) D →
    IsCartierOperator2 p (Sum.elim (algebraMap Ω R ∘ t) y) C → P p k Ω R τ κ t y D C
def PrimeReductionKey : Prop := ForAllPrimeFrameData fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N a m l j J d, UniformBoundCertificate Ω y (D <| .inr ·) x θ e N → a = Fintype.card κ + 2 → m = e * a + 1 →
  p = m * j + 1 → J + e * l = e * a * j + 1 → N ≤ J → 0 < J → l ≤ a * j → (∀ I : Option κ → Fin M, wronskian9 (D <| .inr ·) (x ∘ I) ≠ 0 → ∃ l', m * l + l' < p ∧ ∃ d' ∈ toFamily2 Ω x ^ l',
    ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (m * l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ I) P) →
  CartierImageCondition p y C (SubFamily Ω (D <| .inr ·) x θ a 1 ^ J * span Ω {θ ^ (m * l) * d}) (SubFamily Ω (D <| .inr ·) x θ a 1)
def integralFunctionsAlgebraic : Prop := ForAllPrimeFrameData fun p _ Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ (E V : Submodule Ω R) K ρ J, V.FG → Module.finrank Ω V < ρ → ρ ≤ J → E ≤ V → ImportedChain (D <| .inl ·) V K ρ →
  (∀ i ≤ ρ, ∀ g ∈ V ^ (J - i) * K i, C g ∈ V) → CartierImageCondition p y C (E ^ J * K 0) E → ∃ (F : ℕ → Submodule Ω R) (n : ℕ → ℕ), F 0 = E ∧ ∀ a, n a ≤ ρ ∧ E ≤ F a ∧ F a ≤ V ∧
    IsRightInvertible p y C (F a ^ (J - n a) * K (n a)) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def CartierProductCompatibility : Prop := ForAllPrimeFrameData fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ F : Submodule Ω R, (∀ g ∈ Θ, C g ∈ F) → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', IsCartierOperator2 p (Z t y ι) C' → (∀ g ∈ ∏ i, Θ.map (ι i).toLinearMap, C' g ∈ ∏ i, F.map (ι i).toLinearMap) ∧
    ∀ G : Submodule k L, CartierImageCondition p y C Θ F → span Ω G = ∏ i, Θ.map (ι i).toLinearMap → span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = ∏ i, F.map (ι i).toLinearMap
def ForAllFiniteSubmodules (P : ∀ (_ : ValuationFamily Qbar) (L σ : Type) [Field L] [Algebra Qbar L] [boundedStrip Qbar L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → ℕ → Submodule Qbar L → Submodule Qbar L → Prop) : Prop :=
  ∀ W, IntegralChangeOfBasis W → ∀ (L σ : Type) [Field L] [Algebra Qbar L] [boundedStrip Qbar L] [Fintype σ] [DecidableEq σ] z s r G H, 0 < s → G.FG → H.FG → P W L σ z s r G H
def ExistsGrowthSubmodule : Prop := ForAllFiniteSubmodules fun W L _ _ _ _ _ _ z s r G H => ∀ D, TranscendenceBasisWithDualDerivations (k := Qbar) z D → ∃ M : Submodule Qbar L, M.FG ∧ DerivationHeights.ModPReduction.Good W z s G {r} (fun _ => H) M ∧
  (∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] [boundedStrip Qbar Ω] [Algebra Ω L] [IsScalarTower Qbar Ω L] (U : Submodule Ω L), U.FG → DerivationHeights.ModPReduction.Good W z s G {r} (fun _ => H) U → (M : Set L) ⊆ U) ∧
  ∀ O, IsDiscreteValuationRingOver Qbar O → ∀ a, ∀ β ≠ (0 : L), (∃ γ < O.valuation β ^ s, ∀ g ∈ G, HasLogJacobianValuationBound D O (s * a) g γ) ∨ ((∀ g ∈ G, HasLogJacobianValuationBound D O (s * a) g (O.valuation β ^ s)) ∧
    ∀ η ∈ H, HasLogJacobianValuationBound D O (r * a + 1) η (O.valuation β ^ r)) → ∀ g ∈ M, HasLogJacobianValuationBound D O (a + 1) g (O.valuation β)
def ModPReductionGrowth : Prop := ForAllFiniteSubmodules fun W L _ _ _ _ _ _ u s r G H => ∀ (S : Type) [Field S] [Algebra Qbar S] [boundedStrip Qbar S] (O : ValuationSubring L) i (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule Qbar L),
  IsValuationAdaptedBasis Qbar O u i → IsValuationUniformizer O (u i) → Function.Surjective φ → IsLocalHom φ → (∀ c : Qbar, ∃ h, φ ⟨algebraMap Qbar L c, h⟩ = algebraMap Qbar S c) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) →
  M.FG → (∀ g ∈ G, g ∈ O) → (∀ g ∈ H ⊔ M, u i * g ∈ O) → DerivationHeights.ModPReduction.Good W u s G {r} (fun _ => H) M →
    DerivationHeights.ModPReduction.Good W w s (span Qbar (endoRange φ G)) {r} (fun _ => span Qbar (endoRange φ ((u i * ·) '' H))) (endoRange φ ((u i * ·) '' M))
def UltralimitVanishing : Prop := ∀ W : ValuationFamily Qbar, IntegralChangeOfBasis W → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ primesAtTop → ∀ (n : ℕ → ℕ) (T : ℕ → (Σ a, Fin (n a)) → Qbar),
  (∀ a, ∀ᶠ p in U, maxValuation2 (W Qbar p) (fun i => T p ⟨a, i⟩) = 1) → ∃ T' : (Σ a, Fin (n a)) → Qbar, (∀ a, ∃ i, T' ⟨a, i⟩ ≠ 0) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] [boundedStrip Qbar Ω] (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ), P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (W Ω p).valuation (P.eval (algebraMap _ Ω ∘ T p)) < 1) → P.eval (algebraMap _ Ω ∘ T') = 0
def ModPSpanWitness : Prop := ForAllTranscendenceBases Qbar fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W : ValuationFamily Qbar, IntegralChangeOfBasis W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ adjoin Ω {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'} = ⊤ ∧ (∀ g ∈ V, TaggedIndex D m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], ForAllIndependentEmbeddings Qbar Ω R I fun L _ _ _ _ ι => ∃ M : Submodule Qbar L, M.FG ∧
    (∀ g ∈ M, Good Qbar t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in primesAtTop, p % m = 1 → ∀ [Corresponds (W Ω p) (W L p)] (T : Submodule (upperThreshold (W Ω p)) (upperThreshold (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = residueImage2 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ residueImage2 (W L p) '' M}
def ModPSpanAssembly : Prop := DualDerivationsAndJacobianChange → localJacobianBoundProperties → BoundedSeminormKernelGenerators → GenericCompositumExists → GeneralTypeHasCertificate → CertificateBoundsSubFamily → SubFamilyProductsHaveGrowth → TaggedSpanBound → DimensionGrowthBound → HomogeneousCompletionOfMinor → PrimeReductionKey → integralFunctionsAlgebraic → CartierProductCompatibility → ExistsGrowthSubmodule → ModPSpanWitness
def TorsionWitnessAssembly : Prop := DualDerivationsAndJacobianChange → localJacobianBoundProperties → GenericCompositumExists → UltralimitVanishing → ModPSpanWitness → ExistsGrowthProductSection
def WitnessGivesCriterion : Prop := GenericCompositumExists → ModPSpanWitness → ExistsGrowthSections Qbar
def ReductionDerivationLift : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra Qbar Ω] [Algebra Ω L] [Algebra Qbar L] [IsScalarTower Qbar Ω L] [Algebra Qbar S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S) (y' : κ → S) D Δ, FinitelyGeneratedExtension Qbar L →
  IsTranscendenceBasis Qbar t → IsValuationAdaptedBasis Qbar O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : Qbar, ∃ h, φ ⟨algebraMap Qbar L c, h⟩ = algebraMap Qbar S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
  TranscendenceBasisWithDualDerivations (k := Ω) y D → TranscendenceBasisWithDualDerivations (k := adjoin Qbar (range s)) y' Δ → ∀ M (x : Fin M → L) (x' : Fin M → S) (ρ : S) a w c,
    (∀ h ∈ toFamily2 Qbar x' ^ (c + Fintype.card κ + 1), ρ * h ∈ endoRange φ {g | TaggedIndex D w (fun O => ht x O ^ a) g}) →
    ∀ h ∈ HasUniformBound Qbar (Δ ·) x' * toFamily2 Qbar x' ^ c, ρ * h ∈ endoRange φ {g | TaggedIndex D (w + 1) (fun O => ht x O ^ a) g}
def MainImplicationChain : Prop := DualDerivationsAndJacobianChange → adaptedBasisProperties → DerivationIntegralityExtends → localJacobianBoundProperties → BoundedSeminormKernelGenerators → JacobianOrPowerRatioBasis → ExistsGrowthSubmodule → ModPReductionGrowth → ReductionDerivationLift
def AnalyticLiftAssembly : Prop := DualDerivationsAndJacobianChange → adaptedBasisProperties → localJacobianBoundProperties → uniformGeneralTypeBound → boundedCommonFieldExtension → valuationBoundedSubspaceEstimate → GeneralTypeHasCertificate → TaggedSpanBound → ReductionDerivationLift → FieldExtensionTransfer

theorem main_results_and_quantitative (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) (shiftDerivation : DerivationIntegralityExtends) (hLocalJacobian : localJacobianBoundProperties) (rel : BoundedSeminormKernelGenerators) (level2 : uniformGeneralTypeBound) (hundred_le_lam : boundedCommonFieldExtension) (sub : GeneralTypeStableUnderBaseChange) (generalType_criterion_of_inputs : GeneralTypeOfHeightBounds) (general_type_pure_transcendental_descent : generalTypePureTranscendentalDescent) (bound_of_inverse_algebraicity : valuationBoundedSubspaceEstimate) (hBaseChange : BaseChangeProperties2) (pow : GenericCompositumExists)
    (cmp : GeneralTypeTower → HolomorphicCoordinateHeightComparison) (is_galois_of_algebraic_alg_closed : HolomorphicCoordinateHeightComparison → GeneralTypeDescends → GeneralTypeSubfieldsBoundedByDescent) (model : GeneralTypeHasCertificate) (cert : CertificateBoundsSubFamily) (down : GeneralTypeDescentReduction2) (init : SubFamilyProductsHaveGrowth) (fin : TaggedSpanBound) (translate_zero_set_propagation2 : DimensionGrowthBound) (multiplierStatement_holds : HomogeneousCompletionOfMinor) (log : JacobianOrPowerRatioBasis) (general_type_from_cartier_bounds : QBarCriterionTransfers)
    (main_of_components7 : GeneralTypeTransitivityFromCriterion) (add : GeneralTypeTowerAssembly) (rankEmbeddings_of_tensorPow : ProductEmbeddingStructure) (aut : EventuallyAlgebraicOverImage) (en : LieEnvelopeDimensionCondition) (hEntry13 : MainReductionChain) (map_aeval_of_commutes2 : SpecialFiberAssembly) (key : PrimeReductionKey) (fix : integralFunctionsAlgebraic) (cartier_span_product_statement : CartierProductCompatibility) (lim : ExistsGrowthSubmodule) (res : ModPReductionGrowth) (componentBoundsAssembly_holds : UltralimitVanishing)
    (of_mem_span : ModPSpanAssembly) (commutator3 : TorsionWitnessAssembly) (wp : WitnessGivesCriterion) (step : MainImplicationChain) (lift : AnalyticLiftAssembly) : MainResults3 ∧ (GeneralTypeWithPointsAlgebraic → (HighFiberPowerGeneralType → GeneralTypeWithPointsAlgebraic → ChartFieldsNoGeneralTypeSubfields) → (FieldExtensionTransfer → GeneralTypeSpreadsOut) → UniformityAssembly → BoundedIrreducibleDecomposition2 → PeriodRepresentationOfChartBounds → QbarPointCountOfUniformCover → DiscriminantHeightAssembly →
      GT.HyperellipticGeneralTypeCriterion → Quantitative2) := by
  have hDown := down model cert hDualDerivations hundred_le_lam generalType_criterion_of_inputs general_type_pure_transcendental_descent
  have s := of_mem_span hDualDerivations hLocalJacobian rel pow model cert init fin translate_zero_set_propagation2 multiplierStatement_holds key fix cartier_span_product_statement lim
  have a := add hDualDerivations sub hDown (general_type_from_cartier_bounds (wp pow s)) main_of_components7
  have g := is_galois_of_algebraic_alg_closed (cmp a) hDown
  have f := hEntry13 hDualDerivations sub hDown hBaseChange pow (cmp a) g (en hDualDerivations hLocalJacobian rel pow generalType_criterion_of_inputs general_type_pure_transcendental_descent rankEmbeddings_of_tensorPow aut (commutator3 hDualDerivations hLocalJacobian pow componentBoundsAssembly_holds s))
  have l := lift hDualDerivations hAdaptedBasisProps hLocalJacobian level2 hundred_le_lam bound_of_inverse_algebraicity model fin (step hDualDerivations hAdaptedBasisProps shiftDerivation hLocalJacobian rel log lim res)
  refine ⟨⟨f, a, map_aeval_of_commutes2 hAdaptedBasisProps sub hDown l⟩, fun shiftedVertexProd companion_and_general_type_eq_bot hWeightedColumns hFiniteSubcover comp hCastValDvd hLeftIndependent hyp layerGateVars => ?_⟩
  have u := hFiniteSubcover sub g (companion_and_general_type_eq_bot f shiftedVertexProd) (hWeightedColumns l)
  exact ⟨⟨f, a, map_aeval_of_commutes2 hAdaptedBasisProps sub hDown l⟩, u, hCastValDvd comp u, hLeftIndependent (hCastValDvd comp u), hyp layerGateVars sub (hLeftIndependent (hCastValDvd comp u))⟩
end UniformBounds2
