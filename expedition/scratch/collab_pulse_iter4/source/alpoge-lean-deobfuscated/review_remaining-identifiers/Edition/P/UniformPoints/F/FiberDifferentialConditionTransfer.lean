/- Reading edition
Transfers a condition on indexed families by reindexing and comparing differential bounds
and integrality hypotheses, then combines auxiliary results for fibers.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.AdditionalResults.I.IntermediateFieldsAndOrbitDegreeBounds
import P.UniformPoints.T.TranscendenceBasisFromSubspace
import P.UniformPoints.W.WeightedGaussValuations
import P.UniformPoints.R.RationalFunctionFiberBaseChange
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.FiberDifferentialBounds.C
open Set UniformBounds2 UniformPoints2.C
theorem logHeight2 {k F M σ τ ι ι' κ κ' : Type} [Field k] [Field F] [Field M] [Algebra k M] [Algebra F M] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {E : σ → Derivation k M M}
    {E' : τ → Derivation F M M} {Θ theta12 : M} {b : ι → M} {b' : ι' → M} {m : ℕ} {f : κ → M} (ε : κ' → κ) (h : hBasis2 E' F theta12 b' m f) (a : ∀ O, IsDiscreteValuationRingOver F O → ∀ x, HasLogJacobianValuationBound E' O m (x * theta12 ^ m) 1 → HasLogJacobianValuationBound E O m (x * Θ ^ m) 1)
    (c : ∀ O, IsDiscreteValuationRingOver F O → (∀ i, b i ∈ O) → ∀ i, b' i ∈ O) : hBasis2 E F Θ b m (f ∘ ε) := fun O d j l => ⟨fun π u => by
  have := (h O d (ε j) l).1 π u
  rw [mul_right_comm] at this ⊢
  exact a O d _ this, fun n => a O d _ ((h O d (ε j) l).2 (c O d n))⟩
theorem eval2 (flt : UniformPoints2.C.ScaledBasisOfLowerDimensionBound) (hComparison5 : UniformPoints2.C.LiftScaledLocalBounds) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (rel : UniformBounds2.ComputableRelationDegreeForRatios) (coordBounds : UniformBounds2.localJacobianBoundProperties) : UniformPoints2.C.RelativeScaledBasisBound := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E hDualBase gen hDualExt _ μ l F _ _ _ _ hFgOverQbar _ p _ ⟨hlPos, v, g, tb, hRegular, hg⟩ d B hp _ hTrdeg
  have derivation_apply_algebra_map := GaussValuations.C.derivation_apply_algebra_map hDualBase hDualExt
  have tr := GaussValuations.C.translateWitt hDualBase hDualExt
  have hyPos := GaussValuations.C.hyPos hDualBase hDualExt
  have hEvalOption (w : M) (h : σ → K) : DerivationHeights.Frame2.J.map_log_jacobian_det E (Option.elim · w (algebraMap K M ∘ h)) = E none w * algebraMap K M (DerivationHeights.Frame2.J.map_log_jacobian_det D h) := by
    rw [DerivationHeights.Frame2.J.map_log_jacobian_det, GaussValuations.C.det_eq_none_mul_submatrix _ fun b => (derivation_apply_algebra_map none (h b)).trans (map_zero _), DerivationHeights.Frame2.J.map_log_jacobian_det, RingHom.map_det]
    exact congrArg (_ * Matrix.det ·) (Matrix.ext fun a b => derivation_apply_algebra_map (some a) (h b))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨hFin, _, hSpec⟩ := finite_generation_of_field_range_fg (F := F) Coordinates4.Qbar hFgOverQbar hDualExt.fg (GT.IntermediateFieldTheory.fg_of_le_of_fg le_top hDualExt.fg)
  have hgMem (o : Option σ) : g * o.elim 1 v ∈ weightedSections D μ l := hg _ (by cases o <;> simp)
  have kl (o : Option σ) : UniformLevelControl D l (g * o.elim 1 v) := ((weighted_section_properties k K hDualBase.fg σ z D hDualBase).1 μ l).2.2.1 p _ (hgMem o)
  suffices s : ∃ (f : Fin (d + 1) → M) (m : ℕ), 0 < m ∧ m ≤ (d + 4) * B ∧ IsTranscendenceBasis F f ∧ hBasis2 E F (y ^ 2)⁻¹ (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) m f by
    obtain ⟨f, m, m0, le, hTransBasis, h⟩ := s
    refine ⟨l, _, (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) ∘ (Fintype.equivFin (Option σ)).symm, f, m, m0, le, fun i => Submodule.subset_span ⟨l, le_rfl, _, hgMem _, rfl⟩, hTransBasis,
      fun O o j q => ⟨(h O o j q).1, fun n => (h O o j q).2 fun i => ?_⟩⟩
    simpa using n (Fintype.equivFin (Option σ) i)
  by_cases ins : ∀ a, algebraMap F M a ∈ range (algebraMap K M)
  · obtain ⟨_, _, _⟩ := exists_scalar_tower_of_range_le (k := k) ins
    obtain ⟨e, be⟩ := exists_fin_transcendence_basis_subfamily (isAlgebraic_of_subset_field_adjoin (F := F) tb.isAlgebraic (IntermediateField.subset_adjoin F (range v))) (trdeg_eq_of_extension_succ hDualBase.tb hDualExt.tb hTrdeg)
    obtain ⟨v', e', hExt, q, h⟩ := TranscendenceHeights.C.ext hDualBase.tb be
    have t1 : Algebra.trdeg F M = Cardinal.mk (Option (Fin d)) := hTrdeg.trans (by simp)
    obtain ⟨J, D', E', hJNeZero, f', g', a, a'⟩ := eq_zero_of_zsmul_eq_zero hDualBase hDualExt derivation_apply_algebra_map tr hEvalOption hDualDerivations rel hExt e' (q ▸ be) h t1
    have hJNe : algebraMap K M J ≠ 0 := (map_ne_zero _).2 hJNeZero
    have c0 : g / J ^ l ≠ 0 := div_ne_zero hRegular (pow_ne_zero _ hJNeZero)
    have hScaled (o : Option (Fin d)) : UniformLevelControl D' l (g / J ^ l * (o.map e).elim 1 v) := fun O o' π u => (a O o' _ _).1 (by
      rw [mul_right_comm, mul_right_comm (g / J ^ l), div_mul_cancel₀ _ (pow_ne_zero _ hJNeZero)]
      exact kl _ O (valuation_condition_restrict_scalars o') π u)
    obtain ⟨hMem, mb'⟩ := (weighted_section_properties F K f'.fg _ _ D' f').2.1 _ (fun o : Option (Fin d) => g / J ^ l * (o.map e).elim 1 v) l hlPos
    obtain ⟨m, le, m0, u, c, bu, c1, hc⟩ := hp F K f'.fg _ _ D' f' _ l hSpec False.elim (Fintype.card_fin d) (fun _ => lt_max_of_lt_left one_pos) hMem ⟨hlPos, v ∘ e, _, be, c0, by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [mb' hScaled none, mb' hScaled (some i)]⟩
    refine ⟨_, m, m0, le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), (transcendence_basis_scaled_coords bu.1 c1 ((mul_comm y _ ▸ transcendental_const_mul tr hJNeZero : Transcendental K (y * algebraMap K M J)).pow m0) t1).comp_equiv (finSuccEquiv d),
      logHeight2 _ ((hComparison5 F K M _ _ D' _ E' f' (adjoin_mul_const_eq_top gen hJNeZero) g' l hlPos).2 _ _ _ (fun o : Option (Fin d) => c * o.elim 1 u) m m0 (Function.ne_iff.2 ⟨none, mul_ne_zero c0 one_ne_zero⟩) hScaled
        fun o => hc _ (by cases o <;> simp)) (fun O o x w => ?_) fun O _ n o => ?_⟩
    · have := (a' O o _ _).2 w
      rwa [mul_assoc, ← mul_pow, mul_pow y, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero 2 hJNe)] at this
    · refine mem_of_eq_of_mem ?_ (n (o.map e))
      simp only [map_mul, map_div₀, map_pow, mul_pow]
      field_simp
  obtain ⟨t, ht⟩ := not_forall.1 ins
  have tt := transcendental_of_not_mem_base_range gen tr ht
  obtain ⟨e, be⟩ := exists_fin_transcendence_basis_subfamily (Y := algebraMap K M ∘ v) (isAlgebraic_of_subset_field_adjoin (F := F) (transcendence_basis_cons_transcendental tb.1 tt hDualExt.tb.cardinalMk_eq_trdeg.ge).isAlgebraic
    (range_subset_iff.2 (Option.forall.2 ⟨IntermediateField.algebraMap_mem _ t, fun i => IntermediateField.subset_adjoin F _ (mem_range_self i)⟩))) hTrdeg
  obtain ⟨D', f', -⟩ := (hDualDerivations F M hFin _ _ be).1
  obtain ⟨c, c0, hc⟩ := (weighted_section_properties k M hDualExt.fg _ _ E hDualExt).2.2 F _ _ D' f'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hlPos.ne'
  obtain ⟨W, ψ, hW, hψ⟩ := exists_common_fiber_multiplier hDualBase gen hDualExt tr hEvalOption coordBounds tb tt hRegular l fun o O d n π u => by
    have := (hComparison5 k K M σ z D y E hDualBase gen hDualExt _ hlPos).1 _ (kl o) O d n π u
    simpa only [ceil_div_self_of_pos hlPos, Nat.add_sub_cancel] using this
  have hgNe : algebraMap K M g ≠ 0 := (map_ne_zero _).2 hRegular
  obtain ⟨m, m0, le, f, hTransBasis, h⟩ := flt d B hp F M hFin _ _ D' f' ((y ^ 2)⁻¹ * c) (fun o => algebraMap K M (g * (o.map e).elim 1 v) * y ^ (l + 1) * ψ) (W + 1) W.succ_pos hSpec (Fintype.card_fin _)
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hyPos)) c0) (fun o O d π u => by
      simp only [ceil_div_self_of_pos W.succ_pos, Nat.add_sub_cancel]
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact (hc O d _ _ _).2 ((hψ O d).2 _ π u)) (by
      convert be using 1
      funext i
      simp only [Option.map, Option.elim, map_mul, map_one, Function.comp]
      field_simp)
  exact ⟨f, m, m0, le, hTransBasis, logHeight2 id h (fun O o x w => (hc O o _ _ _).1 (by rwa [mul_pow, ← mul_assoc] at w)) fun O o n i => mul_mem (n _) ((hψ O o).1 n)⟩
end UniformPoints2.FiberDifferentialBounds.C
