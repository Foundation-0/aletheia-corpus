/- Reading edition
Constructs generating coordinates and a common nonzero multiplier satisfying section
membership conditions with degree between l and (n + 3)l.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.AdditionalResults.B.BoxBoundsAndTranscendenceDegreeDrop
import P.AdditionalResults.D.DerivationSpaceInvariance
import P.UniformPoints.C.ComputableCommonMultipleConstruction
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.UniformBoundReduction
open IntermediateField GT DerivationHeights.Frame2.J Set Module UniformBounds2 UniformBounds2.BoxDimensionInduction
open Fintype (card)
open Coordinates4 (Qbar)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n l : ℕ}
theorem exists_inverse_height_bound_of_log (h : HasNonzeroTaggedElement k K l) (e : Algebra.trdeg k K = n) : ∃ (z : Fin n → K) (D : Fin n → Derivation k K K), TranscendenceBasisWithDualDerivations z D ∧ ∃ u ≠ 0, TaggedIndex D l (fun O => (ht z O)⁻¹) u := by
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := h
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  obtain ⟨ε⟩ : Nonempty (Fin n ≃ σ) := ⟨(Fintype.equivFinOfCardEq hc).symm⟩
  refine ⟨z ∘ ε, D ∘ ε, DerivationSpaceInvariance.homogeneousCoefficients_comp_equiv2 f ε, u, u0, fun O o => ?_⟩
  obtain ⟨w, hwMem, hwSpec⟩ := (hu O o).mono (inv_anti₀ (height_pos (z ∘ ε) O) (ht_mono_of_range_subset (range_comp_subset_range ε z)))
  exact ⟨w ∘ ε, fun i => hwMem _, by rwa [DerivationSpaceInvariance.jacobian_comp_equiv]⟩
theorem inverse_height_bound_of_sections {ι : Type} [Fintype ι] {D : Fin n → Derivation k K K} {x : ι → K} {c : K} (a : c ∈ inWidth D l) (b : ∀ i, c * x i ∈ inWidth D l) : TaggedIndex D l (fun O => (ht x O)⁻¹) c := fun O o => by
  obtain ⟨β, m, hBeta, e⟩ := exists_mem_valuation_eq_height x O
  have h : c * β ∈ inWidth D l := by
    rcases m with rfl | ⟨i, rfl⟩
    · rwa [mul_one]
    · exact b i
  have := (mem_weightedDerivationSpace_iff.1 h O o).smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [mul_one, map_inv₀, e])
  rwa [mul_comm c, inv_mul_cancel_left₀ hBeta] at this
theorem exists_adapted_coordinates_of_logT (form_homogeneous_quotient : UniformBounds2.CubicResidualsSpan) [CharZero k] [Algebra Qbar k] (q : FinitelyGeneratedExtension Qbar k) (hlPos8 : 0 < l) (h : HasNonzeroTaggedElement k K l) (e : Algebra.trdeg k K = n) : ∃ (x : Fin (n + 1) → K) (D : Fin n → Derivation k K K) (c : K) (L : ℕ),
    TranscendenceBasisWithDualDerivations (x ∘ Fin.succ) D ∧ adjoin k (range x) = ⊤ ∧ c ≠ 0 ∧ c ∈ inWidth D L ∧ (∀ i, c * x i ∈ inWidth D L) ∧ l ≤ L ∧ L ≤ (n + 3) * l := by
  obtain ⟨z, D, f, u, u0, hu⟩ := exists_inverse_height_bound_of_log h e
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := exists_primitive_ratio _ (form_homogeneous_quotient k K f.fg _ z D f q l u u0 hu)
  rw [Fintype.card_fin] at hr hs
  have a : u ∈ inWidth D l := mem_weightedDerivationSpace_iff.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (one_le_height7 _ _))
  have b : ∀ i, z i * u ∈ inWidth D l := fun i => mem_weightedDerivationSpace_iff.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (valuation_le_inv_height _ _ i) (height_pos _ _).le)
  refine ⟨Fin.cons (r / s) z, D, u * s, _, f, ?_, mul_ne_zero u0 s0, mul_mem_graded_piece_add a hs, fun i => ?_, Nat.le_add_right _ _, by nlinarith⟩
  · rw [Fin.range_cons, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact mul_mem_graded_piece_add a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact mul_mem_graded_piece_add (b _) hs
theorem assemble_generating_coordinates (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (form_homogeneous_quotient : UniformBounds2.CubicResidualsSpan) : UniformPoints2.fieldResultsFromLevelBounds := by
  rintro ⟨C, hCProp, hC⟩ ⟨B, hBProp, hB⟩
  obtain ⟨F, cF, hF⟩ := exists_computable_common_multiple hCProp hBProp
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, hBezout, hParamBound, hCoordDep, hCoordWeight⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ HasNonzeroTaggedElement k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (hDualDerivations k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (derivation_space_properties_proof k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (derivation_space_properties_proof k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨hlPos8, lv⟩, hMin⟩ : ∃ l, (0 < l ∧ HasNonzeroTaggedElement k K l) ∧ ∀ l', 0 < l' ∧ HasNonzeroTaggedElement k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := exists_inverse_height_bound_of_log lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : map_log_jacobian_det D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine generation_of_positive_multiple derivation_space_properties_proof lv (hCoordWeight l hlPos8 ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := exists_adapted_coordinates_of_logT form_homogeneous_quotient q hlPos8 lv e
  obtain ⟨μ, hMu, m1, hMuSpec⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at hParamBound hCoordDep m1 t0
  by_cases v : ∀ b > 0, finrank k (inWidth D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n hBezout x D L c n0 f top ?_ ⟨hlPos8.trans_le lL, c0, inverse_height_bound_of_sections hc hx, fun b hbPos3 => ?_⟩ False.elim))
    · rcases pow_le_finrank_or_exists_aeval_eq_zero x _ _ (derivation_space_properties_proof k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (graded_piece_pow_le _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (hundred_le_lam t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans hCoordDep, p⟩
    · rw [Fintype.card_fin]
      exact (v b hbPos3).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b hParamBound) n)
  · push Not at v
    obtain ⟨b, hbPos3, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ hMu _ _ (Nat.mul_pos t0 hbPos3) (m1 b) v
    exact .inl (hMuSpec ((hMin l' ⟨p0, p2⟩).trans p1))
end UniformPoints2.UniformBoundReduction
