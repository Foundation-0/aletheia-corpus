/- Reading edition
Counts the p+1 points of the projective line over ZMod p and records the scaling and
symmetry of pairings. It also studies coordinates of compatible pairs, saturated lifts and
their filtration scores.
-/

module

public import P.PrimeCoordinates.C.CrossPairingOfEquivariantFiltrationPairs
public import P.PrimeCoordinates.T.ThreeBranchFrameLocalPairings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

theorem card_prime_projective_line : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (by rw [ZMod.card])
theorem two_le_prime_real : (2 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).two_le
theorem exists_point_ne_both (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have := (Fact.out : p.Prime).two_le
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ, card_prime_projective_line]; omega) :
      ({s, t} : Finset _).card < Finset.univ.card)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩
theorem exists_two_distinct_other_points (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, hst, -⟩ := exists_point_ne_both s s
  obtain ⟨u, hsu, htu⟩ := exists_point_ne_both s t
  exact ⟨t, u, hst, hsu, htu⟩
theorem sum_projective_points (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  simp [card_prime_projective_line]

variable {X Y Z L : EquivariantFiltrationPair a}

theorem pairing_comm2 (X Y : EquivariantFiltrationPair a) : pairing4 X Y = pairing4 Y X := inner_comm _ _
theorem pairing_smul_smul2 (s t : ℝ≥0) (X Y : EquivariantFiltrationPair a) :
    pairing4 (s • X) (t • Y) = s * t * pairing4 X Y := inner_smul_smul s t (X.f 0) (Y.f 0)
theorem pairing_smul_left (s : ℝ≥0) (X Y : EquivariantFiltrationPair a) : pairing4 (s • X) Y = s * pairing4 X Y :=
  inner_smul_left2 s (X.f 0) (Y.f 0)
theorem pairing_smul_right (t : ℝ≥0) (X Y : EquivariantFiltrationPair a) : pairing4 X (t • Y) = t * pairing4 X Y :=
  inner_smul_right2 t (X.f 0) (Y.f 0)
theorem pairing_self (X : EquivariantFiltrationPair a) : pairing4 X X = norm2 (X.f 0) ^ 2 := inner_self _
theorem gram_same_coordinate (h : Compatible3 X Y) (s) : pairing2 (X.coordinateSetoid s) (Y.coordinateSetoid s) = pairing4 X Y / 2 := by
  classical
  rw [h.gram_projective_midpoints, if_pos rfl]
theorem gram_distinct_coordinates (h : Compatible3 X Y) {s t} (hst : s ≠ t) :
    pairing2 (X.coordinateSetoid s) (Y.coordinateSetoid t) = -pairing4 X Y / 2 := by
  classical
  rw [h.gram_projective_midpoints, if_neg hst]
theorem norm_coordinate_sq_eq_half (X : EquivariantFiltrationPair a) (s) : norm2 (X.coordinateSetoid s) ^ 2 = pairing4 X X / 2 := by
  rw [← inner_self]
  exact gram_same_coordinate X.compatible_refl s
theorem orthogonal_of_distinct_coordinates (h : Compatible3 X Y) {s t} (hst : s ≠ t) : Orthogonal2 (Y.coordinateSetoid s) (Y.coordinateSetoid t) (X.coordinateSetoid s) := by
  rw [Orthogonal2, gram_same_coordinate h, gram_distinct_coordinates h hst]
  ring
theorem dist_coordinate_sq_eq_pairing (h : Compatible3 X Y) (s) :
    dist (X.coordinateSetoid s) (Y.coordinateSetoid s) ^ 2 = (pairing4 X X + pairing4 Y Y - 2 * pairing4 X Y) / 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, norm_coordinate_sq_eq_half, norm_coordinate_sq_eq_half, gram_same_coordinate h]
  ring
theorem dist_coordinate_eq (h : Compatible3 X Y) (s t) :
    dist (X.coordinateSetoid s) (Y.coordinateSetoid s) = dist (X.coordinateSetoid t) (Y.coordinateSetoid t) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_coordinate_sq_eq_pairing h, dist_coordinate_sq_eq_pairing h])

variable [Algebra (ZMod p) K]

def component2 (X : EquivariantFiltrationPair a) (v : OnePoint K) : M.F := X.coordinateSetoid (Function.invFun (embed2 p) v)

theorem shifted_step_prime_embedding (X : EquivariantFiltrationPair a) (s) : component2 X (embed2 p s) = X.coordinateSetoid s := by
  rw [component2, Function.leftInverse_invFun (embed2 p).injective]
variable [Infinite K] [CharP K p] [PerfectRing K p]

def projectiveLimitFiltration (X : EquivariantFiltrationPair a) : FrobeniusProjectiveFiltration p M := projectiveLimit p (Finset.univ.map (embed2 p)) (component2 X)

def indexWeight (X : EquivariantFiltrationPair a) (η : FrobeniusProjectiveFiltration p M) : ℝ := ProjectiveFiltration.filtrationScore (Finset.univ.map (embed2 p)) (component2 X) η

theorem compatible_pairing_sum_formula (X : EquivariantFiltrationPair a) (η : FrobeniusProjectiveFiltration p M) :
    indexWeight X η = ∑ s, ProjectiveFiltration.localPairing (embed2 p s) (X.coordinateSetoid s) η - η.degree4 := by
  rw [indexWeight, ProjectiveFiltration.filtrationScore, Finset.sum_map]
  simp only [shifted_step_prime_embedding]
theorem model_generic_fiber_eq_star (X : EquivariantFiltrationPair a) (t) : (projectiveLimitFiltration X).eval2 t = X.star 1 t := by
  simp [projectiveLimitFiltration, generic_fiber_projective_limit, EquivariantFiltrationPair.star, projectiveStar]
  rfl
theorem norm_from_zero_lift_formula (X : EquivariantFiltrationPair a) : norm2 (projectiveLimitFiltration X) = X.S := by
  rw [EquivariantFiltrationPair.S, ← model_generic_fiber_eq_star, ProjectiveFiltration.normFromZero_genericFiber]
theorem model_satisfies_limit_condition (X : EquivariantFiltrationPair a) : ProjectiveFiltration.IsSupportingFiltration (Finset.univ.map (embed2 p)) (component2 X) (projectiveLimitFiltration X) :=
  projective_limit_condition p _ _
theorem filtrationScore_le_genericInner (X : EquivariantFiltrationPair a) {η : FrobeniusProjectiveFiltration p M} (h : η.HasFiniteDegree2) : indexWeight X η ≤ pairing2 η (projectiveLimitFiltration X) :=
  (model_satisfies_limit_condition X).le η h
theorem index_weight_model_eq_sq (X : EquivariantFiltrationPair a) : indexWeight X (projectiveLimitFiltration X) = X.S ^ 2 :=
  norm_from_zero_lift_formula X ▸ (model_satisfies_limit_condition X).eq
theorem norm_sq_variation_bounds {R : EquivariantFiltrationPair a} (h : Compatible3 X R) :
    X.S ^ 2 - R.S ^ 2 - 2 * (indexWeight X (projectiveLimitFiltration R) - indexWeight R (projectiveLimitFiltration R)) ≤
      2 * ((p + 1) * dist (X.coordinateSetoid OnePoint.infty) (R.coordinateSetoid OnePoint.infty)) ^ 2 := by
  have e := ((model_satisfies_limit_condition R).norm_sq_variation_bounds (model_satisfies_limit_condition X)).2
  have hs : ∑ s, dist (component2 R (embed2 p s)) (component2 X (embed2 p s)) =
      (p + 1) * dist (X.coordinateSetoid OnePoint.infty) (R.coordinateSetoid OnePoint.infty) := by
    rw [← sum_projective_points]
    exact Finset.sum_congr rfl fun s _ => by rw [shifted_step_prime_embedding, shifted_step_prime_embedding, dist_comm, dist_coordinate_eq h]
  rw [Finset.sum_map, hs, norm_from_zero_lift_formula, norm_from_zero_lift_formula] at e
  exact e
end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
