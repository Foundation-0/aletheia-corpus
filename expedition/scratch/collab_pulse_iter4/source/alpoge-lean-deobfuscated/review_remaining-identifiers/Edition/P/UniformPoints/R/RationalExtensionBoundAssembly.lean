/- Reading edition
Combines residue lifting, weighted valuation bounds, and auxiliary field extension
criteria to establish the asserted extension condition for uniform points.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.R.ResidueLiftsInRationalExtensions
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.RationalExtensionLifts.C
open IntermediateField Set Module Submodule UniformPoints2.C
open UniformBounds2 (TranscendenceBasisWithDualDerivations FinitelyGeneratedExtension HasLogJacobianValuationBound UniformLevelControl IsDiscreteValuationRingOver IsValuationAdaptedBasis IsValuationUniformizer RatiosGenerate ht toFamily2 upper_companion)
open Coordinates4 (Qbar)
theorem rational_extension_lift_of_bigraded_bounds (hResidueSystem : ResidueBigradedSystem) (bigraded_power_criterion : BigradedPowerContainment) (local_charts_of_scaled_bounds : LocalChartsOfScaledBounds) (finite_witness_of_valuation_tests : GeneratingFamilyOfLocalCharts) (hComparison5 : LiftScaledLocalBounds) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (polynomial_independence_lift_of_ratios : UniformBounds2.BoundedSeminormKernelGenerators) {k L S M S' σ τ : Type} [Field k] [Algebra Qbar k]
    [Field L] [Field S] [Field M] [Field S'] [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M] [Algebra k S] [Algebra S S'] [Algebra k S']
    [IsScalarTower k S S'] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {O : ValuationSubring L} {φ : O →+* S} {O' : ValuationSubring M}
    {φ' : O' →+* S'} {X : M} {X' : S'} (c : ∀ c, rel φ (algebraMap k L c) (algebraMap k S c))
    (up : ∀ f r, rel φ f r → rel φ' (algebraMap L M f) (algebraMap S S' r)) (x : rel φ' X X') (hSurj39 : Function.Surjective φ') (l : IsLocalHom φ')
    (t : Transcendental L X) (a : adjoin L {X} = ⊤) (t' : Transcendental S X') (a' : adjoin S {X'} = ⊤) {u : σ → L} {i : σ}
    {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S} {Δ : τ → Derivation k S S} (f : TranscendenceBasisWithDualDerivations (k := k) u E) (f' : TranscendenceBasisWithDualDerivations (k := k) v Δ)
    (p : IsValuationUniformizer O' (algebraMap L M (u i))) (h : ∀ j, rel φ (u j.1) (v (ε j))) {R : ℕ → Submodule k L} (hR : ∀ a, ∀ g ∈ R a, u i ^ a * g ∈ O)
    (cn : ∀ (y : M) D, adjoin L {y} = ⊤ → TranscendenceBasisWithDualDerivations (k := k) (Option.elim · y (algebraMap L M ∘ u)) D → ∃ 𝒱 I, (∀ U ∈ insert I 𝒱, DominatesLocalSections D (y ^ 2)⁻¹ U) ∧
      IsValuationUniformizer I y⁻¹ ∧ ∀ c f, f ∈ span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap L M g * y ^ a} ↔ Le 𝒱 I y c f)
    {ι κ : Type} [Finite ι] [Finite κ] {b : ι → S} {g : κ → S} {w m : ℕ} (hwPos6 : 0 < w) (m0 : 0 < m) (fg : FinitelyGeneratedExtension Qbar k) (hbNeZero15 : b ≠ 0)
    (hb : ∀ j, b j ∈ upper_companion φ ((u i ^ w * ·) '' R w) ∧ UniformLevelControl Δ w (b j)) (g1 : RatiosGenerate k (range b))
    (hc : ∃ c ≠ 0, c ∈ upper_companion φ ((u i ^ (w + 1) * ·) '' R (w + 1))) (hg : ∀ j, g j ∈ weightedSections Δ (hMeasB Δ w b) m) :
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ toFamily2 k g ^ J, c * p ∈ upper_companion φ ((u i ^ (a + m * J) * ·) '' R (a + m * J)) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap Qbar k).injective
  let _ : Algebra Qbar M := ((algebraMap k M).comp (algebraMap Qbar k)).toAlgebra
  let _ : Algebra Qbar S' := ((algebraMap k S').comp (algebraMap Qbar k)).toAlgebra
  have : IsScalarTower Qbar k M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Qbar k S' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, hs⟩ := parameterFiber fg
  obtain ⟨D, D', u', E', Δ', ε', d, d', e', δ', hAdaptedBasis7, hu, r, hRProperty⟩ := rational_extension_lift_of_kernel_bounds c up x hDualDerivations polynomial_independence_lift_of_ratios fg hs l t a t' a' ε f f' p h
  obtain ⟨𝒱, I, n1, hPlaceCondition, hPlaceCriterion⟩ := cn _ D (scalar_substitution t a ((map_ne_zero _).1 p.1)).2 d
  have hXPrimeNeZero : X' ≠ 0 := fun e => t' (e ▸ isAlgebraic_zero)
  have hInvSqNeZero := inv_ne_zero (pow_ne_zero 2 hXPrimeNeZero)
  have o : 1 ≤ I.valuation (algebraMap L M (u i) * X) := by
    have := hPlaceCondition.2.1.le
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 fun e => hPlaceCondition.1 (by rw [e, inv_zero]))] at this
  have lv : ∀ a, ∀ r ∈ upper_companion φ ((u i ^ a * ·) '' R a), ∃ f, Le 𝒱 I (algebraMap L M (u i) * X) a f ∧ rel φ' f (algebraMap S S' r * X' ^ a) := fun a r q => by
    obtain ⟨_, ⟨g, q, rfl⟩, q'⟩ := mem_residue_image_iff.1 q
    exact ⟨_, (hPlaceCriterion a _).1 (subset_span ⟨a, le_rfl, g, q, rfl⟩), rel_mul_scaled_variable_pow up x q'⟩
  have hConstantsMem : ∀ a, ∀ U ∈ insert I 𝒱, algebraMap k M a ∈ U := fun a U q => (n1 U q).1.2 a
  obtain ⟨c₀, c0, hc⟩ := hc
  obtain ⟨N, y, hYProperty⟩ := finite_witness_of_valuation_tests k S' d'.fg _ _ D' d' ι κ _ _ _ m (local_charts_of_scaled_bounds k S' d'.fg _ _ D' d' ι κ _ _ _ m m0 hInvSqNeZero
    ((hComparison5 k S S' τ v Δ X' D' f' a' d' w hwPos6).2 ι κ b g m m0 hbNeZero15 (fun j => (hb j).2) hg))
  have hRelOfExists : ∀ c r, (∃ f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r) →
      r ∈ Subfield.closure {r | ∃ c f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r} := fun c r h => Subfield.subset_closure (by exact ⟨c, h⟩)
  have hGenResult := gen t' a' hbNeZero15 g1 c0 (fun a => hRelOfExists 0 _ ⟨_, ⟨fun U q => hConstantsMem a U (Or.inr q), by
    rw [pow_zero]; exact (I.valuation_le_one_iff _).2 (hConstantsMem a I (Or.inl rfl))⟩, rel_algebra_map c up a⟩) (fun j => hRelOfExists w _ (lv w _ (hb j).1)) (hRelOfExists _ _ (lv _ _ hc))
  obtain ⟨e, q, ρ, z, rfl, hDenCondition, hDenRelation, hDenCriterion⟩ := den (x := y) l o fun j => hGenResult _
  have θ : rel φ' (u' (.inr (some i)) * (algebraMap L M (u i) * ((algebraMap L M (u i) * X) ^ 2)⁻¹)) (X' ^ 2)⁻¹ := by
    have := p.1
    have := x.ne_zero_of_right_ne_zero hXPrimeNeZero
    convert (x.pow 2).inv_of_ne_zero l (pow_ne_zero 2 hXPrimeNeZero) using 1
    rw [hu]
    field_simp
  obtain ⟨Ψ, ac, ψ⟩ := hResidueSystem M S' _ _ O' φ' u' _ E' ε' _ Δ' hSurj39 l (fun a => rel_algebra_map c up (algebraMap Qbar k a)) e' hAdaptedBasis7 (by rw [hu]; exact p) r δ' 𝒱 I _ _ θ.1
    k (Fin N) z (fun U q => hRProperty U _ (n1 U q).1 (n1 U q).2) hPlaceCondition (θ.2.trans_ne hInvSqNeZero) (range_subset_iff.2 fun a => mem_residue_image_iff.2 ⟨_, hConstantsMem a, rel_algebra_map c up a⟩)
  rw [θ.2] at ac
  obtain ⟨δ, hDeltaProperty⟩ := bigraded_power_criterion k S' S' _ Empty _ _ Empty.elim _ D' Δ' hs d' δ' N (φ' ∘ z) Ψ ι κ _ 1 _ _ m w 0 1 ac hInvSqNeZero hYProperty (fun j => by
    obtain ⟨f, q, q'⟩ := lv w _ (hb j).1
    refine (ψ w 0).ge (mem_residue_image_iff.2 ⟨f, And.intro (fun U n => ?_) ?_, q'⟩)
    · rw [pow_zero]; exact (U.valuation_le_one_iff _).2 (q.1 U n)
    · rw [pow_zero, mul_one]; exact q.2) ⟨by simp, fun γ _ => by simpa using ac.one.1⟩
  have h1 : ∀ U : ValuationSubring M, U.valuation 1 ≤ ht (fun i => (z i : M)) U ^ δ := fun U => by
    rw [map_one]
    exact one_le_pow_of_one_le' (le_max_left _ _) δ
  obtain ⟨Q, hQProperty, -⟩ := right_base_of_compatible_forms c up x hR ((hPlaceCriterion _ _).2 (hDenCriterion 0 δ 1 (fun U _ => h1 U) (by rw [pow_zero, one_mul]; exact h1 I)))
  rw [mul_one] at hQProperty
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 fun n => pow_ne_zero δ hDenCondition (((hDenRelation.pow δ).right_unique hQProperty).trans (by rw [n, map_zero])),
    Q.natDegree, fun J π n => ?_⟩
  have hPiMulPow := hDeltaProperty J (algebraMap S S' π * (X' ^ m) ^ J) (by rw [one_mul J]; exact scale2 (X' ^ m) n)
  simp only [one_pow, one_mul] at hPiMulPow
  obtain ⟨F, hFBounds, hFResidue⟩ := mem_residue_image_iff.1 ((ψ _ δ).le hPiMulPow)
  obtain ⟨P, hPProperty, hExistsG⟩ := right_base_of_compatible_forms c up x hR ((hPlaceCriterion _ _).2 (hDenCriterion _ δ F hFBounds.1 hFBounds.2))
  obtain ⟨G, hGProperty, hGRelation⟩ := hExistsG (Q.natDegree + m * J)
  rw [top t' (p := π) (m := m) (J := J) (hPProperty.right_unique (hQProperty.mul hFResidue))]
  exact mem_residue_image_iff.2 ⟨_, ⟨G, hGProperty, rfl⟩, hGRelation⟩

theorem ext (ratFunc_extension_statement : UniformPoints2.C.RationalFunctionResidueExtension) (graded_mem_iff_valuation_bounds : UniformPoints2.C.GradedSpanValuationDescription) (hResidueSystem : UniformPoints2.C.ResidueBigradedSystem) (bigraded_power_criterion : UniformPoints2.C.BigradedPowerContainment) (local_charts_of_scaled_bounds : UniformPoints2.C.LocalChartsOfScaledBounds) (finite_witness_of_valuation_tests : UniformPoints2.C.GeneratingFamilyOfLocalCharts) (hComparison5 : UniformPoints2.C.LiftScaledLocalBounds)
    (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (polynomial_independence_lift_of_ratios : UniformBounds2.ComputableRelationDegreeForRatios) (hAdaptedBasis7 : UniformBounds2.adaptedBasisProperties) : UniformPoints2.C.ResiduePowerLifting := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ hSurj39 l c f d p h f' μ ι κ _ _ b g w hwPos6 m m0 fg z hbNeZero15 hb g1 hc hg
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap Qbar k).injective
  obtain ⟨O', φ', hPhiExtension, l', -, un, x, up⟩ := ratFunc_extension_statement L S O φ hSurj39 l
  obtain ⟨_, t, a⟩ := degreeBound3 k L
  obtain ⟨_, t', a'⟩ := degreeBound3 k S
  exact rational_extension_lift_of_bigraded_bounds hResidueSystem bigraded_power_criterion local_charts_of_scaled_bounds finite_witness_of_valuation_tests hComparison5 hDualDerivations polynomial_independence_lift_of_ratios c (fun f r q => by obtain ⟨h, rfl⟩ := q; exact up ⟨f, h⟩) x hPhiExtension l' t a t' a' ε f f' (un _ p) h (R := weightedSections E μ)
    (fun a g q => lift_of_homogeneous_coefficients hAdaptedBasis7 f d p z (fun g n r _ => by exact n O r _ p) q) (fun y D s s' => graded_mem_iff_valuation_bounds k L (RatFunc L) σ u E y D f s s' μ) hwPos6 m0 fg hbNeZero15 hb g1 hc hg
end UniformPoints2.RationalExtensionLifts.C
