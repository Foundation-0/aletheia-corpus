/- Reading edition
Shows a tagged element with inverse-height weighting multiplies coordinates into the
weighted derivation space, and records an assembly theorem from several product and height
inputs.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.UniformPoints.B.BoundedFieldRegularSections
import P.UniformPoints.F.FiniteGenerationAndSpanBounds
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.UniformPoints.F.FiltrationDimensionGrowth
import P.UniformPoints.R.RationalFunctionPlaceExtension
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.DiscreteValuationDerivation.C
open IntermediateField Set Module UniformBounds2 PolynomialGrowthBounds2.P
theorem mul_mem_derivationSpace_of_tagged {k N ι : Type} [Field k] [Field N] [Algebra k N] [Fintype ι] {n w : ℕ} {D : Fin n → Derivation k N N} {ν : ι → N} {θ : N} (hθ : TaggedIndex D w (fun O => (ht ν O)⁻¹) θ) (l : ι) :
    θ * ν l ∈ inWidth D w := mem_weightedDerivationSpace_iff.2 fun O o => (hθ O o).imp fun u h => ⟨h.1, by
  rw [map_mul, ← inv_mul_cancel₀ (zero_lt_one.trans_le (le_max_left _ _ : 1 ≤ ht ν O)).ne', mul_right_comm]
  exact mul_le_mul' h.2 (valuation_le_inv_height _ _ l)⟩
theorem derivation_closure_assembly (mul : UniformPoints2.P.GaloisWeightDescent) (descended_section_properties : UniformPoints2.P.DescendedSectionProperties) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformPoints2.C.AutomorphismBoundOfControlledGeneration := by
  intro mp pr n k N _ _ _ _ z D _ _ tb du ac gt v ev
  classical
  have := mp k N N gt.1 gt
  have fin : Finite (N ≃ₐ[k] N) := .of_injective _ AlgEquiv.coe_algHom_injective
  refine ⟨fin, ?_⟩
  have := Fintype.ofFinite (N ≃ₐ[k] N)
  obtain ⟨K, ga, fd, dg⟩ : ∃ K : IntermediateField k N, IsGalois K N ∧ FiniteDimensional K N ∧ finrank K N = Nat.card (N ≃ₐ[k] N) :=
    ⟨FixedPoints.intermediateField (N ≃ₐ[k] N), IsGalois.of_fixed_field N _, inferInstanceAs (FiniteDimensional (FixedPoints.subfield (N ≃ₐ[k] N) N) N),
      (FixedPoints.finrank_eq_card _ N).trans Nat.card_eq_fintype_card.symm⟩
  have al : ∀ a : N, IsAlgebraic K a := fun a => .of_finite _ a
  obtain ⟨z', hzMem, m'⟩ := exists_transcendence_basis_in_set tb K (by rwa [adjoin_self])
  obtain ⟨D', f', -⟩ := (hDualDerivations k N gt.1 _ z' hzMem).1
  have f : TranscendenceBasisWithDualDerivations (k := k) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨D₀, μ, f₀, -, hμ⟩ := mul k K N ga _ (fun i => ⟨z' i, m' i⟩) D' f'
  have key : ∀ m (g : K), AdaptedHeightBound D₀ μ m (fun _ => 1) g ↔ K.val g ∈ inWidth D' m := fun m g => by
    have := hμ Unit 0 0 m g
    simp only [zpow_zero] at this
    exact this.trans mem_weightedDerivationSpace_iff.symm
  obtain ⟨l, -, g₀, hgSpec, hg⟩ := (descended_section_properties k K N ga _ (fun i => ⟨z' i, m' i⟩) D' f').2 gt _ fun o : Option (Fin n) => K.val (o.elim 1 fun i => ⟨z' i, m' i⟩)
  generalize (fun i => (⟨z' i, m' i⟩ : K)) = x at f₀ hg
  have d₀ : (Matrix.of fun i j => D₀ i (x j)) = 1 := Matrix.ext fun a b => (f₀.dual a b).trans Matrix.one_apply.symm
  obtain ⟨μ', p1, p2⟩ : ∃ μ' : ValuationSubring K → ℕ, (∀ O, (∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O) → μ' O = 1) ∧
      ∀ O, ¬ (∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O) → μ' O = μ O := ⟨fun O => if ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O then 1 else μ O, fun _ h => if_pos h, fun _ h => if_neg h⟩
  have s1 : ∀ o : Option (Fin n), CertificateWiring.isDetControlled D₀ μ' l (g₀ * o.elim 1 x) := fun o O a b π i => by
    by_cases q : ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O
    · have m : ∀ j, x j ∈ O := fun j => q _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ j)))
      refine ⟨fun j => ⟨x j, m j⟩, ?_⟩
      show _ ≤ O.valuation (Matrix.of fun i j => D₀ i (x j)).det ^ l
      rw [d₀, Matrix.det_one, map_one, one_pow, O.valuation_le_one_iff]
      exact mul_mem (mul_mem (q _ (Finset.mem_insert_self _ _)) (by cases o; exacts [O.one_mem, m _])) (pow_mem π.2 _)
    · obtain ⟨u, m, t⟩ := (key l _).2 (by rw [map_mul]; exact mul_mem_derivationSpace_of_tagged hg o) O ⟨a, b⟩ π ((exists_uniform_multiplier_of_lifts O a π).1 i)
      rw [one_mul, ← p2 O q] at t
      exact ⟨fun j => ⟨u j, m j⟩, t⟩
  have s2 : ∀ m g, CertificateWiring.isDetControlled D₀ μ' m g → K.val g ∈ inWidth D' m := fun m g h => (key m g).1 fun O o π p => by
    obtain ⟨u, t⟩ := h O o.1 o.2 ⟨π, (O.valuation_le_one_iff π).1 p.2.1.le⟩ ((exists_uniform_multiplier_of_lifts O o.1 _).2 p)
    refine ⟨fun j => u j, fun j => (u j).2, le_trans ?_ (t.trans (one_mul _).ge)⟩
    by_cases q : ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O
    · rw [p1 O q, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, map_mul, map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' p.2.1.le _)
    · exact le_of_eq (by rw [p2 O q])
  have hBotAlg := pr n k K x D₀ f₀.fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) f₀.tb d₀ μ' _ p1
    ⟨l, isAlgebraic_of_transcendenceBasis_mem f₀.tb fun i => subset_adjoin k _ ⟨_, _, s1 (some i), s1 none, ((mul_div_mul_left _ _ hgSpec).trans (div_one _)).symm⟩⟩ _ le_rfl
  rw [← dg]
  refine cast_le_of_double_exp_bound finrank_pos ?_
  generalize 2 ^ 2 ^ (n + 12) = m at hBotAlg
  obtain ⟨y, ty, my⟩ := exists_transcendence_basis_in_set f₀.tb {a | ∃ g g', CertificateWiring.isDetControlled D₀ μ' m g ∧ CertificateWiring.isDetControlled D₀ μ' m g' ∧ a = g / g'} (isAlgebraic_of_transcendenceBasis_mem f₀.tb fun _ => hBotAlg.ge mem_top).1
  choose g g' r r' e using my
  obtain rfl := funext e
  have L := derivation_space_properties_proof k N gt.1 _ z' D' f'
  have mu := fun a => (L a).2.1
  obtain ⟨c, c0, hc⟩ := (L 0).2.2.1 _ z D f
  let ν := Module.finBasis K N
  obtain ⟨w, hwSpec, θ, hThetaSpec, hθ⟩ := (hundred_le_lam k N gt.1 _ z' D' f' _ ν).1 gt
  have t := mul_mem_derivationSpace_of_tagged hθ
  obtain ⟨J, hJEventually⟩ := Filter.eventually_atTop.1 ev
  have l₀ : Fin (finrank K N) := ⟨0, finrank_pos⟩
  have sp : ∀ j, Submodule.span k {g | GT.Regular2 D j g} = inWidth D j := fun j => le_antisymm (Submodule.span_le.2 fun _ => BoundedFieldRepresentations.mem_cubicResidual_of_regular) fun _ h => Submodule.subset_span (BoundedFieldRepresentations.regular_of_tagged_index_one (mem_weightedDerivationSpace_iff.1 h))
  have := pow_mul_le_finrank_of_algebraicIndependent_ratios mu K ν (g := fun a => K.val (g a)) (g' := fun a => K.val (g' a)) (by simpa only [Function.comp_def, map_div₀] using ty.1.map' (f := K.val) Subtype.val_injective)
    (fun a => div_mem (g a).2 (g' a).2) (fun a => ⟨s2 _ _ (r a), s2 _ _ (r' a)⟩) (mul_ne_zero hThetaSpec (pow_ne_zero J (mul_ne_zero hThetaSpec (ν.ne_zero l₀)))) (pow_ne_zero _ c0)
    (fun l => by rw [mul_right_comm]; exact mul_pow_mem_filtration mu (t l) (t l₀) J) (w + w * J) (derivation_space_properties_proof k N gt.1 _ z D f _).1 fun x => (hc _ x).1
  exact cast_le_pow_mul_of_pow_mul_le finrank_pos ((Nat.cast_le.2 this).trans (sp _ ▸ hJEventually _ (((Nat.le_mul_of_pos_left J hwSpec).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _))))
end UniformPoints2.DiscreteValuationDerivation.C
