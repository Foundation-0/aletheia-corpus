/- Reading edition
Shows regular sections over a Galois extension are stable under automorphisms, which
commute with the derivations and Jacobian determinants, and deduces structural properties
of descended sections and height witnesses.
-/

import P.UniformPoints.G.GaloisDescentOfSectionDegreeBounds
import P.AdditionalResults.D.DerivationSpaceInvariance
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints2.GaloisDescentSections.P
open IntermediateField Set UniformBounds2 UniformBounds2.DerivationSpaceInvariance UniformPoints2.P DerivationHeights.Frame2.J
variable {k K N σ σ' : Type} [Field k] [CharZero k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
  {z : σ → K} {D : σ → Derivation k N N} {z' : σ' → K} {D' : σ' → Derivation k N N} {m : ℕ}
theorem mem_descended_sections_iff {g : K} : g ∈ descendedSections K D m ↔ algebraMap K N g ∈ inWidth D m :=
  SetLike.ext_iff.1 (Submodule.span_eq ((inWidth D m).comap (IsScalarTower.toAlgHom k K N).toLinearMap)) g
theorem right_comap_alg_equiv (s : N ≃ₐ[K] N) {O : ValuationSubring N} (o : IsDiscreteValuationRingOver k O) : IsDiscreteValuationRingOver k (O.comap (s : N →+* N)) := by
  have := o.1
  refine ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (RingEquiv.ofBijective ((s : N →+* N).restrict (O.comap (s : N →+* N)) O fun _ h => h)
    ⟨fun a b e => Subtype.ext (s.injective (congrArg Subtype.val e)), fun a => ⟨⟨s.symm a, show s (s.symm a) ∈ O by rw [s.apply_symm_apply]; exact a.2⟩,
      Subtype.ext (s.apply_symm_apply a)⟩⟩).symm, fun c => ?_⟩
  show s (algebraMap k N c) ∈ O
  rw [show s (algebraMap k N c) = algebraMap k N c from (s.restrictScalars k).commutes c]
  exact o.2 c
variable (left_supplement_of_base : UniformBounds2.DualDerivationsAndJacobianChange) (f : TranscendenceBasisWithDualDerivations (k := k) (algebraMap K N ∘ z) D)
include left_supplement_of_base f
theorem derivation_apply_alg_equiv (s : N ≃ₐ[K] N) (i : σ) (a : N) : D i (s a) = s (D i a) := by
  let E : σ → Derivation k N N := fun i => .mk' ((s.symm.restrictScalars k).toLinearMap ∘ₗ (D i).toLinearMap ∘ₗ (s.restrictScalars k).toLinearMap) fun a b => by
    show s.symm (D i (s (a * b))) = a * s.symm (D i (s b)) + b * s.symm (D i (s a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, s.symm_apply_apply, s.symm_apply_apply]
  have e : E = D := (left_supplement_of_base k N f.fg σ _ f.tb).1.unique ⟨f.fg, f.tb, fun a b => by
    show s.symm (D a (s (algebraMap K N (z b)))) = _
    rw [s.commutes, show D a (algebraMap K N (z b)) = _ from f.dual a b, apply_ite s.symm, map_one, map_zero]⟩ f
  exact s.symm_apply_eq.1 (congrArg (fun F : σ → Derivation k N N => F i a) e)
theorem jacobian_det_comp_automorphism (s : N ≃ₐ[K] N) (u : σ → N) : map_log_jacobian_det D (s ∘ u) = s (map_log_jacobian_det D u) :=
  (congrArg Matrix.det (Matrix.ext fun a b => derivation_apply_alg_equiv left_supplement_of_base f s a (u b))).trans ((s : N →+* N).map_det (Matrix.of fun a b => D a (u b))).symm
theorem alg_equiv_mem_in_width (s : N ≃ₐ[K] N) {g : N} (h : g ∈ inWidth D m) : s g ∈ inWidth D m := mem_cubicResidual_iff_forall_bound.2 fun O o => by
  obtain ⟨u, p, q⟩ := mem_cubicResidual_iff_forall_bound.1 h _ (right_comap_alg_equiv s o)
  rw [one_mul, ← map_pow, ValuationSubring.valuation_le_iff] at q
  obtain ⟨a, rfl⟩ := q
  refine ⟨s ∘ u, p, ?_⟩
  rw [jacobian_det_comp_automorphism left_supplement_of_base f, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_mul' ((O.valuation_le_one_iff _).2 a.2) le_rfl
variable [IsGalois K N] [FiniteDimensional K N]
theorem exists_scale_descended_sections_iff (f' : TranscendenceBasisWithDualDerivations (k := k) (algebraMap K N ∘ z') D') : ∃ c ≠ (0 : K), ∀ m g, g ∈ descendedSections K D m ↔ c ^ m * g ∈ descendedSections K D' m := by
  obtain ⟨e⟩ := transcendenceBasis_equiv f.tb f'.tb
  obtain ⟨c0, hc⟩ := (left_supplement_of_base k N f.fg σ _ f.tb).2 _ _ (homogeneousCoefficients_comp_equiv2 f' e)
  obtain ⟨c, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (map_log_jacobian_det (D' ∘ e) (algebraMap K N ∘ z))).2 fun s =>
    (jacobian_det_comp_automorphism left_supplement_of_base (z := z' ∘ e) (homogeneousCoefficients_comp_equiv2 f' e) s _).symm.trans (congrArg _ (funext fun i => s.commutes _))
  rw [← q] at c0 hc
  refine ⟨c, (_root_.map_ne_zero _).1 c0, fun m g => ?_⟩
  rw [mem_descended_sections_iff, mem_descended_sections_iff, mem_cubicResidual_iff_forall_bound, mem_cubicResidual_iff_forall_bound]
  refine forall₂_congr fun O _ => ?_
  rw [← heightConductorBound_comp_equiv_iff D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc D f u, map_mul, map_mul, map_mul, map_pow, map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
omit left_supplement_of_base f in
theorem inverse_height_bound_iff_descended_sections {ι : Type} [Fintype ι] {x : ι → K} {g : K} : TaggedIndex D m (fun O => (ht (algebraMap K N ∘ x) O)⁻¹) (algebraMap K N g) ↔ g ∈ descendedSections K D m ∧ ∀ i, x i * g ∈ descendedSections K D m := by
  simp only [tagged_inv_height_iff, mem_descended_sections_iff, map_mul, Function.comp_apply]
theorem descended_height_witness_iff : HasDescendedHeightWitness k K N m ↔ ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ descendedSections K D m ∧ ∀ i, y i * g ∈ descendedSections K D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, hGNe14, h⟩
    obtain ⟨c, c0, hc⟩ := exists_scale_descended_sections_iff left_supplement_of_base f' f
    obtain ⟨e⟩ := transcendenceBasis_equiv f.tb f'.tb
    exact ⟨z' ∘ e, f'.tb.of_comp_algebraMap.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) hGNe14, (hc m g).1 (inverse_height_bound_iff_descended_sections.1 h).1,
      fun i => by rw [mul_left_comm]; exact (hc m _).1 ((inverse_height_bound_iff_descended_sections.1 h).2 _)⟩
  · rintro ⟨y, tb, g, hGNe14, h⟩
    obtain ⟨D', f', -⟩ := (left_supplement_of_base k N f.fg σ (algebraMap K N ∘ y) tb.algebraMap_comp).1
    obtain ⟨c, c0, hc⟩ := exists_scale_descended_sections_iff left_supplement_of_base f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) hGNe14, inverse_height_bound_iff_descended_sections.2 ⟨(hc m g).1 h.1, fun i => by rw [mul_left_comm]; exact (hc m _).1 (h.2 i)⟩⟩
omit left_supplement_of_base f

theorem descended_section_properties (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) : UniformPoints2.P.DescendedSectionProperties := by
  intro k K N _ _ _ _ _ _ _ _ ga σ _ _ z D f
  have : FiniteDimensional K N := FinitelyGeneratedExtension.fin (FinitelyGeneratedExtension.top K f.fg)
  refine ⟨fun m => ⟨fun g h => mem_descended_sections_iff.2 ?_, Submodule.fg_of_fg_map_injective (IsScalarTower.toAlgHom k K N).toLinearMap (algebraMap K N).injective
    ((derivation_space_properties_proof k N f.fg σ _ D f m).1.of_le fun _ ⟨a, h, e⟩ => e ▸ mem_descended_sections_iff.1 h), fun j hjMem h => ?_, fun h => ?_, fun ⟨h, al⟩ => ?_⟩, fun gt ι _ x => ?_⟩
  · rw [trace_eq_sum_automorphisms]
    exact sum_mem fun s _ => alg_equiv_mem_in_width hDualDerivations f s h
  · obtain ⟨σ', _, _, z', D', f', g, hGNe14, h⟩ := h
    refine ⟨σ', inferInstance, inferInstance, z', D', f', g ^ j, pow_ne_zero _ hGNe14, fun O o => ?_⟩
    rw [map_pow]
    exact ((h O o).pow j).mono (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (one_le_height7 _ _)) hjMem.ne')
  · obtain ⟨y, tb, g, hGNe14, h1, h2⟩ := (descended_height_witness_iff hDualDerivations f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, hGNe14⟩, isAlgebraic_mono3 (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ hGNe14).symm⟩
  · obtain ⟨g, h1, hGNe14⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ descendedSections K D m, a / g ∈ adjoin k {a | a * g ∈ descendedSections K D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ descendedSections K D m by rwa [div_mul_cancel₀ _ hGNe14])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ descendedSections K D m}) K := isAlgebraic_mono3 (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ hGNe14]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ descendedSections K D m}
    obtain ⟨e⟩ := transcendenceBasis_equiv f.tb.of_comp_algebraMap t2
    exact (descended_height_witness_iff hDualDerivations f).2 ⟨_, t2.comp_equiv e, g, hGNe14, h1, fun i => t1 (e i).2⟩
  · classical
    obtain ⟨m, m0, g, hGNe14, h⟩ := (hundred_le_lam k N f.fg σ _ D f ι x).1 gt
    refine ⟨m + ∑ _s ∈ Finset.univ.erase (1 : N ≃ₐ[K] N), m, by omega, Algebra.norm K g, Algebra.norm_ne_zero_iff.2 hGNe14, fun O o => ?_⟩
    rw [Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    exact ((h O o).mul (heightConductorBound_prod _ (γ := fun _ => 1) fun s _ => mem_cubicResidual_iff_forall_bound.1 (alg_equiv_mem_in_width hDualDerivations f s (tagged_inv_height_iff.1 h).1) O o)).mono (by rw [Finset.prod_const_one, mul_one])
end UniformPoints2.GaloisDescentSections.P
