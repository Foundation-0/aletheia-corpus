/- Reading edition
Constructs a positive common multiple within an iterated Ackermann bound and combines
field estimates to establish the recursive field bound.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.G.GeneratingCoordinatesFromLogCondition
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ExplicitFieldInduction.W
open IntermediateField GT DerivationHeights.Frame2.J Set Module UniformBounds2 UniformBounds2.BoxDimensionInduction
open UniformPoints2.UniformBoundReduction (exists_inverse_height_bound_of_log inverse_height_bound_of_sections exists_adapted_coordinates_of_logT low hundred_le_lam)
open Fintype (card)
open Coordinates4 (Qbar)
theorem field_size_le_ack_iterate {j x c n : ℕ} (hc : UniformPoints2.W.Control 7 j x c) (hn : n ≤ x) : UniformPoints2.W.Control 7 (j + 8) x ((n + 1) * (2 * (c + 1) * (n + 3) * (n + 1)) ^ n + 2 * (c + 1) * (n + 3) + n) := by
  have t : UniformPoints2.W.Control 7 (j + 1 + 1 + 1) x (2 * (c + 1) * (n + 3)) := .mul (.mul .discriminant_estimates_le_bound (.succ_of_scale_by_q hc)) (.succ_of_scale_by_q (.pairSub hn))
  exact UniformPoints2.W.Control.add (.add (.mul (.succ_of_scale_by_q (.pairSub hn)) (.pow (.mul t (.succ_of_scale_by_q (.pairSub hn))) (.pairSub hn))) (t.mono (by omega))) (.pairSub hn)
theorem exists_bounded_common_multiple {C : ℕ → ℕ → ℕ} (hCComputable : ∀ n m, C n m ≤ UniformPoints2.W.E 100 (n + m)) {B : ℕ → ℕ} (hBComputable : ∀ s, B s ≤ UniformPoints2.W.E (100 ^ 7) s) : ∃ f : ℕ → ℕ → ℕ, (∀ n m, f n m ≤ UniformPoints2.W.E (100 ^ 8) (n + m)) ∧
    ∀ n m, 0 < f n m ∧ ∃ s, n ≤ s ∧ 2 * (C n m + 1) * (n + 3) ≤ s ∧ (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n ≤ s ∧ ∀ l > 0, l ≤ 2 * C n m ∨ l ≤ B s → l ∣ f n m := by
  refine ⟨fun n m => (C n m + C n m + B ((n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n)).factorial, fun n m => UniformPoints2.W.Control.mono (UniformPoints2.W.Control.branchSelector (UniformPoints2.W.Control.add ((UniformPoints2.W.Control.add (hCComputable n m) (hCComputable n m)).mono (by norm_num))
    (UniformPoints2.W.Control.map_mem2 (hBComputable _) (field_size_le_ack_iterate (hCComputable n m) (Nat.le_add_right n m))))) (by norm_num), fun n m => ⟨Nat.factorial_pos _, (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n + 2 * (C n m + 1) * (n + 3) + n, Nat.le_add_left _ _, (Nat.le_add_left _ _).trans (Nat.le_add_right _ _),
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), fun l hlPos8 h => Nat.dvd_factorial hlPos8 (h.elim (fun a => (a.trans_eq (two_mul _)).trans (Nat.le_add_right _ _)) fun a => a.trans (Nat.le_add_left _ _))⟩⟩
theorem exponent_arith_bound (computable_bound_of_box_estimates : UniformPoints2.W.computableLevelFromGrowth) (hGeneralFieldBound : UniformPoints2.W.generalFieldLevelBound) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (form_homogeneous_quotient : UniformBounds2.CubicResidualsSpan) : UniformPoints2.W.ExplicitGeneralTypeLevelRecursion := by
  obtain ⟨C, hCComputable, hC⟩ := computable_bound_of_box_estimates
  obtain ⟨B, hBComputable, hB⟩ := hGeneralFieldBound
  obtain ⟨F, cF, hF⟩ := exists_bounded_common_multiple hCComputable hBComputable
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, hBezout, hParamBound, hDegBound, hCoordWeight⟩ := hF n m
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
  generalize 2 * (C n m + 1) * (n + 3) = t at hParamBound hDegBound m1 t0
  by_cases v : ∀ b > 0, finrank k (inWidth D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n hBezout x D L c n0 f top ?_ ⟨hlPos8.trans_le lL, c0, inverse_height_bound_of_sections hc hx, fun b hbPos3 => ?_⟩ False.elim))
    · rcases pow_le_finrank_or_exists_aeval_eq_zero x _ _ (derivation_space_properties_proof k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (graded_piece_pow_le _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (hundred_le_lam t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans hDegBound, p⟩
    · rw [Fintype.card_fin]
      exact (v b hbPos3).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b hParamBound) n)
  · push Not at v
    obtain ⟨b, hbPos3, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ hMu _ _ (Nat.mul_pos t0 hbPos3) (m1 b) v
    exact .inl (hMuSpec ((hMin l' ⟨p0, p2⟩).trans p1))
end UniformPoints2.ExplicitFieldInduction.W
