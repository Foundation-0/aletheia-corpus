/- Reading edition
Defines local monomial charts, frame covers and multiplicative weight-height filtrations
on derivation spaces, then states membership, growth and degree-bound lemmas that combine
into a uniform exponent statement for general-type fields.
-/

import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders

set_option autoImplicit false
noncomputable section
namespace UniformBounds2
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set Filter Module
open Fintype (card)
open Coordinates4 (Qbar)
section cmFieldPropertiesProof
variable {F K S β σ κ ι : Type} [Field F] [Field K] [Field S] [Algebra F K] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
structure MonomialCertificate (x : ι → K) (a X : K) {l : ℕ} (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ) : Prop where
  ne : X ≠ 0 ∧ ∀ j, e j ≠ 0
  mem : X ∈ range x ∧ ∀ j, X * e j ∈ range x
  mon : a = ∏ j, e j ^ δ j ∧ ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j
def size2 (D : κ → Derivation F K K) {l : ℕ} (e : Fin l → K) (h : κ → K) : K := (∏ j, e j) * map_log_jacobian_det D h / ∏ i, h i
structure Ab [Algebra F S] [Algebra Qbar S] (s : β → S) (Δ : β ⊕ σ → Derivation Qbar S S) (x : ι → S) (Ψ : ℕ → ℕ → Submodule F S) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ w c w' c', Ψ w c * Ψ w' c' ≤ Ψ (w + w') (c + c')
  wr : ∀ w c f, (∀ o, f o ∈ Ψ w c) → wronskian9 (Δ <| .inr ·) f ∈ Ψ ((card σ + 1) * w + 1) ((card σ + 1) * c)
  ext : ∀ (v : β ⊕ σ → S) (P : MvPolynomial (β ⊕ σ) Qbar) g n r w c, map_log_jacobian_det Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, (g * ∏ i, v i) ^ n ∈ Ψ (n * w) (n * c) →
    (g * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * map_log_jacobian_det Δ v ∈ Ψ (r * w + 1) (r * c) → g * map_log_jacobian_det Δ v ∈ Ψ (w + 1) c
def upper_companion {L : Type} [Field L] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end cmFieldPropertiesProof
def ForAllDerivationsOverExtensions (p : ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra Ω L] [Algebra Qbar S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] (O : ValuationSubring L),
    (O →+* S) → (σ → Derivation Ω L L) → (β → S) → (β ⊕ σ → Derivation Qbar S S) → Prop) : Prop :=
  ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra Qbar Ω] [Algebra Ω L] [Algebra Qbar L] [IsScalarTower Qbar Ω L] [Algebra Qbar S] [Fintype β] [DecidableEq β] [Fintype σ]
    [DecidableEq σ] (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (y : σ → L) D s y' Δ, FinitelyGeneratedExtension Qbar L → IsTranscendenceBasis Qbar t → TranscendenceBasisWithDualDerivations (k := Ω) y D →
    IsValuationAdaptedBasis Qbar O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl none) → IsValuationUniformizer O (algebraMap Ω L (t none)) → Function.Surjective φ → IsLocalHom φ →
    (∀ c : Qbar, ∃ h, φ ⟨algebraMap Qbar L c, h⟩ = algebraMap Qbar S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t (some j)), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
    TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim s y') Δ → p Ω L S β σ O φ D s Δ
def ReductionOfTaggedSpaces : Prop := ForAllDerivationsOverExtensions fun Ω L S _ _ _ _ _ _ _ _ _ _ _ O φ D s Δ => ∀ (F ι : Type) [Field F] [Algebra F S] [Fintype ι] (x : ι → O), range (algebraMap F S) ⊆ upper_companion φ (range (algebraMap Ω L)) →
  ∃ Ψ : ℕ → ℕ → Submodule F S, Ab s Δ (φ ∘ x) Ψ ∧ ∀ w c, (Ψ w c : Set S) = upper_companion φ {g | TaggedIndex D w (fun O' => ht (fun i => (x i : L)) O' ^ c) g}
def ForAllCutOutTuples (p : ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra Qbar S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Fintype κ] [DecidableEq κ], (β → S) → (σ → S) → (κ → K) → (κ → Derivation F K K) → (β ⊕ σ ⊕ κ → Derivation Qbar S S) → Prop) : Prop :=
  ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra Qbar F] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra Qbar S] [IsScalarTower F K S] [IsScalarTower Qbar F S]
    [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] (s : β → F) ξ y D Δ, IsTranscendenceBasis Qbar s → TranscendenceBasisWithDualDerivations (k := F) y D →
    TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ → p F K S β σ κ (algebraMap F S ∘ s) ξ y D Δ
def satisfiesChartEquations {F S σ : Type} [Field F] [Field S] [Algebra F S] [Fintype σ] (U : Submodule F S) (a : S) (ξ : σ → S) (N : ℕ) : Prop := a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → a * ∏ i, ξ i ^ γ i ∈ U
def chart_factor_mem_filtration : Prop := ForAllCutOutTuples fun F K S _ σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a X l e (h : κ → K) δ lam W (ρ : K) w c c₀, Ab s Δ (algebraMap K S ∘ x) Ψ →
  insert 1 (range y) ⊆ range x → adjoin F (range x) = ⊤ → MonomialCertificate (l := l) x a X e h δ → map_log_jacobian_det D h ≠ 0 → 0 < W → satisfiesChartEquations (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) →
  (∀ v ∈ toFamily2 F x ^ (c + l + 1), algebraMap K S (ρ * v) ∈ Ψ w c₀) → ∀ γ : σ → ℕ, (∀ i, γ i ≤ 1) → ∀ v ∈ toFamily2 F x ^ c,
    algebraMap K S (ρ * (∏ j, e j ^ (δ j / W)) * size2 D e h * X ^ (l + 1) * v) * ∏ i, ξ i ^ γ i ∈ Ψ (w + lam + 1) c₀
def LocalJacobianFactorization : Prop := ForAllDerivationBases fun F K κ _ _ _ _ _ _ D => ∀ O : ValuationSubring K, Over F O → ∀ a ≠ (0 : K), ∀ u : κ → K, (∀ i, u i ∈ O) →
  ∃ (l : ℕ) (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ), MonomialCertificate (Option.elim · 1 e) a 1 e h δ ∧ (∀ j, e j ∈ O) ∧ map_log_jacobian_det D h ≠ 0 ∧ map_log_jacobian_det D u / size2 D e h ∈ O
def JacobianMonomialCertificate {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] [DecidableEq κ] (y : κ → K) (D : κ → Derivation F K K) {M n : ℕ} (x : Fin M → K) (a : K) (m : ℕ) (g : Fin n → K) : Prop :=
  insert 1 (range y) ⊆ range x ∧ adjoin F (range x) = ⊤ ∧ ∃ (b l : ℕ) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (δ : Fin b → Fin l → ℤ), (∀ i, MonomialCertificate x a (X i) (e i) (h i) (δ i) ∧
    map_log_jacobian_det D (h i) ≠ 0 ∧ ∀ j, X i * g j / size2 D (e i) (h i) ^ m ∈ range x) ∧ ∀ c, ∃ N, toFamily2 F x ^ (c + N) ≤ toFamily2 F (X ^ c) * toFamily2 F x ^ N
def exists_bounded_frame_cover : Prop := ForAllDerivationBases fun _ K _ _ _ _ _ _ y D => ∀ m > 0, ∀ a ≠ (0 : K), ∀ n (g : Fin n → K), (∀ j, g j ∈ inWidth D m) → ∃ (M : ℕ) (x : Fin M → K), JacobianMonomialCertificate y D x a m g
def frame_cover_power_mem_filtration : Prop := ForAllCutOutTuples fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a m n (g : Fin n → K) lam W, Ab s Δ (algebraMap K S ∘ x) Ψ →
  JacobianMonomialCertificate y D x a m g → 0 < W → satisfiesChartEquations (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) → ∃ c, ∀ J, ∀ f ∈ toFamily2 F g ^ (W * J), algebraMap K S (a ^ (m * J) * f) ∈ Ψ ((lam + 1) * m * W * J) c
def TowerCondition (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Algebra Qbar k] [Algebra Qbar F], Prop) : Prop :=
  PrimeDefects fun k F K _ _ _ _ _ _ => ∀ [Algebra Qbar k] [Algebra Qbar F] [IsScalarTower Qbar k F], FinitelyGeneratedExtension Qbar k → FinitelyGeneratedExtension k K → FinitenessOverClosure k K → p k F K
def exists_reduction_preserving_box : Prop := TowerCondition fun k F K _ _ _ _ _ _ _ _ => ∀ (U : Set K) N, Box k F U N → ∀ (β κ : Type) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] (s : β → F) (y : κ → K),
  IsTranscendenceBasis Qbar s → IsTranscendenceBasis F y → ∃ (Ω L S σ : Type) (_ : Field Ω) (_ : Field L) (_ : Field S) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Algebra Qbar Ω) (_ : Algebra k Ω)
    (_ : Algebra Ω L) (_ : Algebra Qbar L) (_ : Algebra k L) (_ : IsScalarTower Qbar Ω L) (_ : IsScalarTower k Ω L) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra Qbar S) (_ : IsScalarTower F K S)
    (_ : IsScalarTower Qbar F S) (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (z : σ → F) (ξ : σ → L) (compositeMap : σ → S) (j : K →ₐ[k] L) (a : K),
    GridBoundary Ω j ∧ IsTranscendenceBasis k z ∧ (∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, ξ i = c • j (algebraMap F K (z i)) + algebraMap Ω L c') ∧ FinitelyGeneratedExtension Qbar L ∧ IsTranscendenceBasis Qbar t ∧
    IsValuationAdaptedBasis Qbar O (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ y))) (.inl none) ∧ IsValuationUniformizer O (algebraMap Ω L (t none)) ∧ Function.Surjective φ ∧ IsLocalHom φ ∧
    (∀ c : Qbar, ∃ h, φ ⟨algebraMap Qbar L c, h⟩ = algebraMap Qbar S c) ∧ (∀ i, ∃ h, φ ⟨algebraMap Ω L (t (some i)), h⟩ = algebraMap F S (s i)) ∧ (∀ i, ∃ h, φ ⟨ξ i, h⟩ = compositeMap i) ∧
    (∀ f, ∃ h, φ ⟨j f, h⟩ = algebraMap K S f) ∧ range (algebraMap F S) = upper_companion φ (range (algebraMap Ω L)) ∧ AlgebraicIndependent K compositeMap ∧
    (∀ V : Set K, upper_companion φ (span Ω (j '' V)) ⊆ span (adjoin F (range compositeMap)) (algebraMap K S '' V)) ∧
    a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → algebraMap K S a * ∏ i, compositeMap i ^ γ i ∈ upper_companion φ (span Ω (j '' U))
def box_gives_logT_and_growth : Prop := TowerCondition fun k F K _ _ _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D lam W, TranscendenceBasisWithDualDerivations (k := k) z D → 0 < W → Box k F (inWidth D (lam * W) : Set K) (2 * W + 1) →
  (Function.Surjective (algebraMap F K) → HasNonzeroTaggedElement k K (lam + 1)) ∧ (GeneralType2 k K → ∀ m > 0, ∀ d : ℕ, HasNonzeroTaggedElement F K m → Algebra.trdeg F K = d →
    ∃ w, ∀ J, (W * J + d).choose d ≤ growthRate F (inWidth D ((lam + 1) * m * W * J + w) : Set K))
def BoxGrowthAssembly : Prop := DualDerivationsAndJacobianChange → adaptedBasisProperties → GeneralTypeStableUnderBaseChange → boundedCommonFieldExtension → BoxStabilityProperties → DerivationSpaceBaseChange → DerivationSpaceProperties → ReductionOfTaggedSpaces → chart_factor_mem_filtration → exists_bounded_frame_cover → frame_cover_power_mem_filtration → exists_reduction_preserving_box → box_gives_logT_and_growth
def CubicResidualsSpan : Prop := ForAllDerivationBases fun k K σ _ _ _ _ _ z D => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → ∀ m, ∀ g ≠ 0, TaggedIndex D m (fun O => (ht z O)⁻¹) g →
  span (adjoin k (range z)) (inWidth D ((card σ + 1) * m + 1) : Set K) = ⊤
def HypersurfaceUniformLogExponent : Prop := ∀ n e : ℕ, ∃ m > 0, ForAllFieldExtensions fun k K _ _ _ => ∀ z : Fin (n + 1) → K, adjoin k (range z) = ⊤ → Algebra.trdeg k K = n → FinitenessOverClosure k K →
  (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ e ∧ MvPolynomial.aeval z P = 0) → GeneralType2 k K → HasNonzeroTaggedElement k K m
def UniformLogExponentByTrdeg : Prop := ∀ n : ℕ, ∃ m > 0, ForAllFieldExtensions fun k K _ _ _ => ∀ [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → FinitenessOverClosure k K → Algebra.trdeg k K = n → GeneralType2 k K → HasNonzeroTaggedElement k K m
def UniformExponentAssembly : Prop := DualDerivationsAndJacobianChange → GeneralTypeStableUnderBaseChange → UniformBoxFromLargeDimension → BoxStabilityProperties → DerivationSpaceProperties → box_gives_logT_and_growth → CubicResidualsSpan → HypersurfaceUniformLogExponent → UniformLogExponentByTrdeg
def GeneralPositionBoundAssembly : Prop := DualDerivationsAndJacobianChange → GeneralTypeStableUnderBaseChange → GeneralTypeDescends → BaseChangeProperties2 → BoxStabilityProperties → DerivationSpaceBaseChange → DerivationSpaceProperties → box_gives_logT_and_growth → CubicResidualsSpan → UniformLogExponentByTrdeg → GeneralPosition2.Bounded2
def BoundedDegreeAlgebraicRelations : Prop := ForAllAlgClosedCharZero fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), GeneralPosition2.CutOutInWeight2 δ X → ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, MvPolynomial.aeval ξ P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0) → ∀ n (y : Fin n → L), (∀ i, y i ∈ toFamily2 k ξ) → ¬ AlgebraicIndependent k y →
    ∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ B ∧ MvPolynomial.aeval y P = 0
def UniformDenominatorClearing : Prop := ∀ N B m : ℕ, ∃ c, ForAllDerivationBases fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ toFamily2 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ B ∧ MvPolynomial.aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, TaggedIndex D m (fun O => ht ξ O ^ (2 * N * m)) g → d * g ∈ span k (insert 1 (range ξ)) ^ c
def BoundedPolynomialForIntegrality : Prop := ForAllAlgClosedCharZero fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), GeneralPosition2.CutOutInWeight2 δ X → ∀ e, GeneralPosition2.Dominates2 e X → GeneralPosition2.Dominates2 B X
def IntegralityFromBoundedness : Prop := DualDerivationsAndJacobianChange → DerivationSpaceProperties → BoundedDegreeAlgebraicRelations → UniformDenominatorClearing → GeneralPosition2.Bounded2 → BoundedPolynomialForIntegrality
def blockCoordinatesFirstOrder : Prop := BoundedPolynomialForIntegrality → GeneralPosition2.PeriodRepresentation → GeneralPosition2.Lang2
theorem bounded_and_lang_of_inputs (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) (sub : GeneralTypeStableUnderBaseChange) (hundred_le_lam : boundedCommonFieldExtension) (down2 : GeneralTypeDescends) (hBaseChange : BaseChangeProperties2) (hTaylorExpansion : TaylorExpansionProperties) (polynomialGrowth_proof : PowerDimensionGrowth) (zeta_zeros_proof : ZetaTheory) (ord : VanishingOrderBounds) (hVanishingDescent : HighOrderVanishingDescent) (vanishing_series_generate_ideal_proof : VanishingSeriesGenerateIdeal) (countingBound_of_relationPropagation : FilteredOrderCountingBound) (box : BoxConstructionAssembly)
    (sum_option_split : BoxStabilityProperties) (hDerivationBaseChange : DerivationSpaceBaseChange) (derivation_space_properties_proof : DerivationSpaceProperties) (psi : ReductionOfTaggedSpaces) (filtered_jacobian_product_estimate : chart_factor_mem_filtration) (arithmetic_frame_bounds_of_charts : exists_bounded_frame_cover) (frame_cover_of_chart_factor : frame_cover_power_mem_filtration) (reduction_box_of_analytic_propagation : exists_reduction_preserving_box) (tow : BoxGrowthAssembly) (form_homogeneous_quotient : CubicResidualsSpan) (grading_rep : HypersurfaceUniformLogExponent) (hm0 : UniformExponentAssembly) (hAuxBound6 : GeneralPositionBoundAssembly) (deg : BoundedDegreeAlgebraicRelations)
    (uniform_denominator_clearing_proof : UniformDenominatorClearing) (pow_bound_le_counting_bound : IntegralityFromBoundedness) (block_coordinates_first_order_holds : blockCoordinatesFirstOrder) : GeneralPosition2.Bounded2 ∧ (GeneralPosition2.PeriodRepresentation → GeneralPosition2.Lang2) :=
  have t := tow hDualDerivations hAdaptedBasisProps sub hundred_le_lam sum_option_split hDerivationBaseChange derivation_space_properties_proof psi filtered_jacobian_product_estimate arithmetic_frame_bounds_of_charts frame_cover_of_chart_factor reduction_box_of_analytic_propagation
  have b := hAuxBound6 hDualDerivations sub down2 hBaseChange sum_option_split hDerivationBaseChange derivation_space_properties_proof t form_homogeneous_quotient (hm0 hDualDerivations sub (box hDualDerivations hTaylorExpansion polynomialGrowth_proof zeta_zeros_proof ord hVanishingDescent vanishing_series_generate_ideal_proof countingBound_of_relationPropagation) sum_option_split derivation_space_properties_proof t form_homogeneous_quotient grading_rep)
  ⟨b, block_coordinates_first_order_holds (pow_bound_le_counting_bound hDualDerivations derivation_space_properties_proof deg uniform_denominator_clearing_proof b)⟩
end UniformBounds2
