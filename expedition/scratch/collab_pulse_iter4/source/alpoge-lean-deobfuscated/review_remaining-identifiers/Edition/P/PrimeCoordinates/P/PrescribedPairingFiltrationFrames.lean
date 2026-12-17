/- Reading edition
Defines filtrations with prescribed pairings against coordinates and derives frames,
generic fibres and local pairing formulas from them. It then constructs such filtrations
from extremal pairs by adding constant lifts.
-/

module

public import P.PrimeCoordinates.P.ProjectiveLineCoordinatePairings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {G B L Z : EquivariantFiltrationPair a} {w η : FrobeniusProjectiveFiltration p M}
structure PrescribedPairingFiltration (L G : EquivariantFiltrationPair a) (η : FrobeniusProjectiveFiltration p M) : Prop where
  fin : η.HasFiniteDegree2
  norm_sq_eq_weighted_step_sum : norm2 η ^ 2 = pairing4 G G / 2
  full : ∀ s, ProjectiveFiltration.localPairing (embed2 p s) (G.coordinateSetoid s) η = pairing4 G G / 2
  con : ∀ s, ProjectiveFiltration.localPairing (embed2 p s) (L.coordinateSetoid s) η = pairing4 L G / 2
  dg : η.degree4 = pairing4 L G
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem projective_embedding_ne_of_ne {s t : OnePoint (ZMod p)} (h : s ≠ t) : embed2 (K := K) p s ≠ embed2 p t :=
  (embed2 p).injective.ne h
namespace PrescribedPairingFiltration
theorem eventual_base_mem (h : PrescribedPairingFiltration L G η) {s t u} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    Frame η (embed2 p s) (embed2 p t) (embed2 p u) (L.coordinateSetoid s) (L.coordinateSetoid t) (G.coordinateSetoid u) :=
  ⟨projective_embedding_ne_of_ne hst, projective_embedding_ne_of_ne hsu, projective_embedding_ne_of_ne htu, L.opposite_projective_midpoints hst, h.fin, by linarith [h.con s, h.con t, h.dg],
    by linarith [norm_coordinate_sq_eq_half G u, h.norm_sq_eq_weighted_step_sum, h.full u]⟩
theorem eval2 (h : PrescribedPairingFiltration L G η) (s) : η.eval2 (embed2 p s) = G.coordinateSetoid s :=
  generic_fiber_eq_of_local_pairing_ge (by linarith [norm_coordinate_sq_eq_half G s, h.norm_sq_eq_weighted_step_sum, h.full s])
theorem local_pairing_eq2 (h : PrescribedPairingFiltration L G η) (hDataZ : Compatible3 Z L) (s) :
    ProjectiveFiltration.localPairing (embed2 p s) (Z.coordinateSetoid s) η = pairing4 L G / 2 - crossPairing Z L G := by
  obtain ⟨t, u, hst, hsu, htu⟩ := exists_two_distinct_other_points s
  rw [(h.eventual_base_mem hst hsu htu).local_pairing_eq2 (orthogonal_of_distinct_coordinates hDataZ hst), h.con, crossPairing_any_points Z L G hst hsu htu]
  ring
theorem compatible_pairing_sum_formula (h : PrescribedPairingFiltration L G η) (hDataZ : Compatible3 Z L) :
    indexWeight Z η = (p - 1) * pairing4 L G / 2 - (p + 1) * crossPairing Z L G := by
  rw [AbcCriteria.compatible_pairing_sum_formula, Finset.sum_congr rfl fun s _ => h.local_pairing_eq2 hDataZ s, sum_projective_points, h.dg]
  ring
end PrescribedPairingFiltration
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem eq_of_pair_bounds_and_sum {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n)
    (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have imported_bound_spec : ∀ r, x r = n := fun r => by
    obtain ⟨s, t, hrs, hRNeT, hst⟩ := exists_two_distinct_other_points r
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {r, s, t})
      fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hrs, hRNeT]), Finset.sum_pair hst, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, card_prime_projective_line, nsmul_eq_mul] at this
    push_cast at this
    linarith [hD s t hst, hx r]
  obtain ⟨s, t, -, -, hst⟩ := exists_two_distinct_other_points (OnePoint.infty : OnePoint (ZMod p))
  rw [Finset.sum_congr rfl fun s _ => imported_bound_spec s, sum_projective_points] at h
  exact ⟨imported_bound_spec, by linarith [hD s t hst, imported_bound_spec s, imported_bound_spec t]⟩
theorem exists_self_pairing_filtration (hL : L.IsExtremal) :
    ∃ w : FrobeniusProjectiveFiltration p M, PrescribedPairingFiltration L L w ∧ ((p : ℝ≥0) - 1) • w = projectiveLimitFiltration L := by
  have hc : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by
    rw [NNReal.coe_sub (by exact_mod_cast (Fact.out : p.Prime).one_le), NNReal.coe_natCast,
      NNReal.coe_one]
  have hc0 : (p : ℝ≥0) - 1 ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hc]
    exact ne_of_gt (by linarith [two_le_prime_real (p := p)])
  set w := ((p : ℝ≥0) - 1)⁻¹ • projectiveLimitFiltration L
  have hU := (extremal_iff_S_eq L).1 hL
  have hfin : w.HasFiniteDegree2 := (model_satisfies_limit_condition L).fin.smul _
  have hNormSqEq : norm2 w ^ 2 = pairing4 L L / 2 := by
    rw [normOf_smul, norm_from_zero_lift_formula, hU, ← mul_assoc, NNReal.coe_inv, hc,
      inv_mul_cancel₀ (by linarith [two_le_prime_real (p := p)]), one_mul, norm_coordinate_sq_eq_half]
  have hd : w.degree4 = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * (projectiveLimitFiltration L).degree4 := by
    simp only [w, ProjectiveFiltration.degree4, ProjectiveFiltration.extended_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hPairing := index_weight_model_eq_sq L
  rw [compatible_pairing_sum_formula, hU, mul_pow, norm_coordinate_sq_eq_half] at hPairing
  have hx : ∀ s, ProjectiveFiltration.localPairing (embed2 p s) (L.coordinateSetoid s) w ≤ pairing4 L L / 2 := fun s => by
    linarith [two_mul_local_pairing_le_norm_sq_add (embed2 p s) (L.coordinateSetoid s) w, norm_coordinate_sq_eq_half L s]
  obtain ⟨imported_bound_spec, hD⟩ := eq_of_pair_bounds_and_sum hx
    (fun s t hst => opposite_local_pairings_le_degree (projective_embedding_ne_of_ne hst) (L.opposite_projective_midpoints hst) hfin) (by
    simp only [w, ProjectiveFiltration.local_pairing_smul_right, ← Finset.mul_sum, hd, ← mul_sub, hPairing, NNReal.coe_inv, hc]
    field_simp
    rfl)
  refine ⟨w, ⟨hfin, hNormSqEq, imported_bound_spec, imported_bound_spec, by rw [hD]; ring⟩, ?_⟩
  rw [_root_.smul_smul, mul_inv_cancel₀ hc0, _root_.one_smul]
section
variable (hw : PrescribedPairingFiltration L L w) (h : IsCompatibleSum G B L)
include h
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem pairing_decomposition :
    pairing4 L G = pairing4 G G + pairing4 B G ∧ pairing4 L B = pairing4 B G + pairing4 B B ∧ pairing4 L L = pairing4 L G + pairing4 L B := by
  have hCompatGL : Compatible3 G L := Le.realizations_compatible ⟨B, h⟩
  have hCompatBL : Compatible3 B L := Le.realizations_compatible ⟨G, h.symm⟩
  refine ⟨h.pairing4 G.compatible_refl h.1.symm, ?_, ?_⟩
  · rw [h.pairing4 h.1 B.compatible_refl, pairing_comm2 G B]
  · rw [h.pairing4 hCompatGL hCompatBL, pairing_comm2 G L, pairing_comm2 B L]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem coordinate_eq_box_of_ne {c e} (hce : c ≠ e) : G.coordinateSetoid c = L.coordinateSetoid c ⊞₂ B.coordinateSetoid e := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  have hsq : norm2 (L.coordinateSetoid c ⊞₂ B.coordinateSetoid e) ^ 2 = pairing4 G G / 2 := by
    rw [normOf_box_sq, norm_coordinate_sq_eq_half, norm_coordinate_sq_eq_half, gram_distinct_coordinates (Le.realizations_compatible ⟨G, h.symm⟩).symm hce]
    linarith
  refine eq_add_of_norm_le (le_of_eq ((sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1
    (by rw [hsq, norm_coordinate_sq_eq_half]))) ?_
  rw [hsq, gram_same_coordinate (Le.realizations_compatible ⟨B, h⟩), gram_distinct_coordinates h.1 hce, pairing_comm2 G L, pairing_comm2 G B]
  linarith
include hw
theorem gram_constantLift_eq_neg_half (e) : pairing2 w (ProjectiveFiltration.constantLift _ (B.coordinateSetoid e)) = -pairing4 L B / 2 := by
  obtain ⟨t, u, het, hENeU, htu⟩ := exists_two_distinct_other_points e
  rw [(hw.eventual_base_mem het hENeU htu).gram_constantLift (orthogonal_of_distinct_coordinates (Le.realizations_compatible ⟨G, h.symm⟩) het),
    gram_distinct_coordinates (Le.realizations_compatible ⟨G, h.symm⟩).symm hENeU.symm]
theorem norm_sq_box_constantLift (e) : norm2 (w ⊞₂ ProjectiveFiltration.constantLift _ (B.coordinateSetoid e)) ^ 2 = pairing4 G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  rw [normOf_box_sq, ← inner_self (ProjectiveFiltration.constantLift _ _), ProjectiveFiltration.gram_constantLift, inner_self, gram_constantLift_eq_neg_half hw h, hw.norm_sq_eq_weighted_step_sum,
    norm_coordinate_sq_eq_half]
  linarith
theorem frame_box_constantLift {s e c} (hse : s ≠ e) (hScaled8 : s ≠ c) (hENeC : e ≠ c) :
    Frame (w ⊞₂ ProjectiveFiltration.constantLift _ (B.coordinateSetoid e)) (embed2 p s) (embed2 p e) (embed2 p c) (L.coordinateSetoid s) (L.coordinateSetoid e)
      (G.coordinateSetoid c) := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  have hCompatSymm := (Le.realizations_compatible ⟨G, h.symm⟩).symm
  have hPairComm := pairing_comm2 G B
  have hfin := hw.fin.box (constant_lift_has_finite_degree (B.coordinateSetoid e))
  have key := three_point_score_add_gram_le (projective_embedding_ne_of_ne hse) (projective_embedding_ne_of_ne hScaled8) (projective_embedding_ne_of_ne hENeC) (L.coordinateSetoid s) (L.coordinateSetoid e) (G.coordinateSetoid c)
    (B.coordinateSetoid e) hw.fin
  have hc := ProjectiveFiltration.local_pairing_add_limit_le w (embed2 p c) (L.coordinateSetoid c) (B.coordinateSetoid e)
  rw [← coordinate_eq_box_of_ne h hENeC.symm, hw.con, inner_comm, gram_constantLift_eq_neg_half hw h] at hc
  rw [hw.con, hw.con, hw.dg, gram_distinct_coordinates hCompatSymm hse, gram_same_coordinate hCompatSymm, gram_distinct_coordinates h.1 hENeC.symm] at key
  have two := opposite_local_pairings_le_degree (projective_embedding_ne_of_ne hse) (L.opposite_projective_midpoints hse) hfin
  have up := two_mul_local_pairing_le_norm_sq_add (embed2 p c) (G.coordinateSetoid c) (w ⊞₂ ProjectiveFiltration.constantLift _ (B.coordinateSetoid e))
  rw [norm_coordinate_sq_eq_half, norm_sq_box_constantLift hw h] at up
  refine ⟨projective_embedding_ne_of_ne hse, projective_embedding_ne_of_ne hScaled8, projective_embedding_ne_of_ne hENeC, L.opposite_projective_midpoints hse, hfin, by linarith, ?_⟩
  rw [norm_coordinate_sq_eq_half, norm_sq_box_constantLift hw h]
  linarith
theorem half_pairing_le_gram_box (e) : pairing4 L G / 2 ≤ pairing2 w (w ⊞₂ ProjectiveFiltration.constantLift _ (B.coordinateSetoid e)) := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  linarith [inner_box_left_of_compatible w w (ProjectiveFiltration.constantLift _ (B.coordinateSetoid e)), inner_self w, hw.norm_sq_eq_weighted_step_sum, gram_constantLift_eq_neg_half hw h e]
theorem box_constantLift_independent (s e) : w ⊞₂ ProjectiveFiltration.constantLift _ (B.coordinateSetoid s) = w ⊞₂ ProjectiveFiltration.constantLift _ (B.coordinateSetoid e) := by
  rcases eq_or_ne s e with rfl | hse
  · rfl
  obtain ⟨c, hScaled8, hENeC⟩ := exists_point_ne_both s e
  have hcst := (frame_box_constantLift hw h hse hScaled8 hENeC).gram_constantLift (orthogonal_of_distinct_coordinates (Le.realizations_compatible ⟨G, h.symm⟩) hse)
  rw [gram_distinct_coordinates h.1 hScaled8.symm] at hcst
  have := inner_box_left_of_compatible (w ⊞₂ ProjectiveFiltration.constantLift _ (B.coordinateSetoid e)) w (ProjectiveFiltration.constantLift _ (B.coordinateSetoid s))
  refine eq_of_norm_le_and_sq_le_gram ?_
  rw [norm_sq_box_constantLift hw h, norm_sq_box_constantLift hw h, inner_comm]
  linarith [half_pairing_le_gram_box hw h e, inner_comm w (w ⊞₂ ProjectiveFiltration.constantLift _ (B.coordinateSetoid e)), (pairing_decomposition h).1,
    pairing_comm2 G B]
theorem prescribed_pairing_box_constantLift (e) : PrescribedPairingFiltration L G (w ⊞₂ ProjectiveFiltration.constantLift _ (B.coordinateSetoid e)) := by
  set ξ := w ⊞₂ ProjectiveFiltration.constantLift _ (B.coordinateSetoid e)
  have fr : ∀ {s t u}, s ≠ t → s ≠ u → t ≠ u →
      Frame ξ (embed2 p s) (embed2 p t) (embed2 p u) (L.coordinateSetoid s) (L.coordinateSetoid t) (G.coordinateSetoid u) :=
    fun hst hsu htu => by have := frame_box_constantLift hw h hst hsu htu; rwa [box_constantLift_independent hw h _ e] at this
  have full : ∀ s, ProjectiveFiltration.localPairing (embed2 p s) (G.coordinateSetoid s) ξ = pairing4 G G / 2 := fun s => by
    obtain ⟨t, u, hst, hsu, htu⟩ := exists_two_distinct_other_points s
    have := (fr htu hst.symm hsu.symm).full
    have up := two_mul_local_pairing_le_norm_sq_add (embed2 p s) (G.coordinateSetoid s) ξ
    rw [norm_coordinate_sq_eq_half, norm_sq_box_constantLift hw h] at this up
    linarith
  have con : ∀ s, ProjectiveFiltration.localPairing (embed2 p s) (L.coordinateSetoid s) ξ = pairing4 L G / 2 := fun s => by
    obtain ⟨t, u, hst, hsu, htu⟩ := exists_two_distinct_other_points s
    have := (fr hst hsu htu).local_pairing_eq2 (orthogonal_of_distinct_coordinates (Le.realizations_compatible ⟨B, h⟩) hst)
    rw [full, ← neg_neg (pairing2 _ _), ← crossPairing_any_points G L G hst hsu htu, crossPairing_comm, crossPairing_of_sum h h.1.symm] at this
    linarith [(pairing_decomposition h).1]
  obtain ⟨t, u, hst, hsu, htu⟩ := exists_two_distinct_other_points (OnePoint.infty : OnePoint (ZMod p))
  have := (fr hst hsu htu).dg
  have two := opposite_local_pairings_le_degree (projective_embedding_ne_of_ne hst) (L.opposite_projective_midpoints hst) (fr hst hsu htu).fin
  exact ⟨(fr hst hsu htu).fin, norm_sq_box_constantLift hw h e, full, con, by linarith [con OnePoint.infty, con t]⟩
end
end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
