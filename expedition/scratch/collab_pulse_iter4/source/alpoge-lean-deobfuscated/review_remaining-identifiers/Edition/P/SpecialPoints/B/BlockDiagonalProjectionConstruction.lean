/- Reading edition
Shows convex mixing of domain points by commuting idempotents, eigenvalue rationality, and
that the trace of a block diagonal assembly equals the sum of block traces, combining
these into a wiring construction.
-/

import P.SpecialPoints.T.TraceFormComparisonAndHeightBounds
import P.SpecialSubvarieties.B.BlockDiagonalSiegelEmbedding

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B
open Matrix PureShimura2 PureShimura2.L
open HermitianTransfer (PeriodRepresentation)
open HermitianTransfer.B (rhoLinear zCombination rho_linear_bracket rho_linear_injective affine_commutator_rho central_commutes_rho central_commutes_central to_real_rho_linear to_real_central_linear)
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex hcLe2 toR intMatrixToReal2 IsInfinitesimallySymplectic complex_structure_properties local_uniformization)
open GrowthBounds (ScaleAtLeast65536 E Le)
open GrowthBounds.U.BlockDiagonalCompat (φ block_infinitesimally_symplectic_iff map_blockDiagonal blockMatrix_apply blockMatrix_injective blockDiagonal_mem_upperHalf block_real_part_eq e2)
variable {D : Datum2} {g m R : ℕ} (c : PeriodRepresentation D.L D.y₀ g m) {x y v : Vec2 D.n ℝ} {σ : CoordinateFamily g}

theorem idempotent_combination_mem {e : SquareMatrix D.n ℝ} (i : e * e = e) (h : ∀ x, e * ad D.L ℝ x = ad D.L ℝ x * e) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    e *ᵥ x + (1 - e) *ᵥ y ∈ D.X := by
  have h' : ∀ x, (1 - e) * ad D.L ℝ x = ad D.L ℝ x * (1 - e) := fun x => by rw [sub_mul, mul_sub, h, one_mul, mul_one]
  have k : ∀ x ∈ D.X, e *ᵥ x + (1 - e) *ᵥ y ∈ periodPoints2 D.L := fun x hx => by
    obtain ⟨a1, a2⟩ := mem_periods_of_mem_domain hx
    obtain ⟨hyFirst, hySecond⟩ := mem_periods_of_mem_domain hy
    have ha := h x
    have hb := h y
    have t := killing_self_adjoint_of_commutes_ad h
    rw [periodPoints2, Set.mem_setOf, ad_add, ad_mul_vec_of_commutes_ad h, ad_mul_vec_of_commutes_ad h']
    generalize ad D.L ℝ x = a, ad D.L ℝ y = b, killingMatrix2 D.L ℝ = κ at *
    have m : ∀ a b a' b' : SquareMatrix D.n ℝ, e * a = a * e → e * b = b * e →
        (e * a + (1 - e) * b) * (e * a' + (1 - e) * b') = e * (a * a') + (1 - e) * (b * b') := fun a b a' b' p q => by
      linear_combination (norm := noncomm_ring) (i * (a - b) - e * p - (1 - e) * q) * (a' - b')
    refine ⟨by rw [pow_three, m a b a b ha hb, m a b _ _ ha hb, ← pow_three, ← pow_three, a1, hyFirst, mul_neg, mul_neg, neg_add], ?_⟩
    have f : -(κ * (1 + (2 : ℝ) • (e * a + (1 - e) * b) ^ 2)) = eᴴ * -(κ * (1 + (2 : ℝ) • a ^ 2)) * e +
        (1 - e)ᴴ * -(κ * (1 + (2 : ℝ) • b ^ 2)) * (1 - e) := by
      rw [sq, m a b a b ha hb, conjTranspose_sub, conjTranspose_one, conjTranspose_eq_transpose_of_trivial]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) t * ((1 + (2 : ℝ) • a ^ 2) * e - (1 + (2 : ℝ) • b ^ 2) * (1 - e)) + (2 : ℝ) • (κ * (i + i * a ^ 2 +
        i * b ^ 2 - e * (ha * a + a * ha) + (1 - e) * (hb * b + b * hb)))
    have p1 := a2.posSemidef.conjTranspose_mul_mul_same e
    have p2 := hySecond.posSemidef.conjTranspose_mul_mul_same (1 - e)
    rw [f]
    refine .of_dotProduct_mulVec_pos (p1.add p2).1 fun v v0 => ?_
    have q : ∀ Q A : SquareMatrix D.n ℝ, star v ⬝ᵥ (Aᴴ * Q * A) *ᵥ v = star (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v := fun Q A => by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [add_mulVec, dotProduct_add]
    by_cases z : e *ᵥ v = 0
    · exact add_pos_of_nonneg_of_pos (p1.dotProduct_mulVec_nonneg v) (q _ _ ▸ hySecond.dotProduct_mulVec_pos (by
        rwa [sub_mulVec, one_mulVec, z, sub_zero]))
    · exact add_pos_of_pos_of_nonneg (q _ _ ▸ a2.dotProduct_mulVec_pos z) (p2.dotProduct_mulVec_nonneg v)
  exact (component_eq_domain hy).le ((isPreconnected_connectedComponentIn.image (fun x => e *ᵥ x + (1 - e) *ᵥ y) (Continuous.continuousOn
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const))).subset_connectedComponentIn
    ⟨y, hy, by simp [sub_mulVec]⟩ (by rintro _ ⟨x, hx, rfl⟩; exact k x hx) ⟨x, hx, rfl⟩)

theorem embed2 (hy : y ∈ D.X) (o : c.Corresponds σ y) (p : v ∈ D.pp y) (v0 : v ≠ 0) {a : ℝ} (e : logDeriv2 c ℝ *ᵥ v = a • v) :
    ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k := by
  obtain ⟨s, t, u, f, -, toPoint2⟩ := analytic_frame_coordinates_exist _ D.L y (mem_periods_of_mem_domain hy) v ((lie_domain_chart_structure D y hy).2.1.ge p)
  have st : ∀ z, ∀ x ∈ LinearMap.eqLocus (logDeriv2 c ℝ).mulVecLin (a • LinearMap.id),
      Lie.monoElt D.L ℝ z x ∈ LinearMap.eqLocus (logDeriv2 c ℝ).mulVecLin (a • LinearMap.id) := fun z x (h : logDeriv2 c ℝ *ᵥ x = a • x) =>
    show logDeriv2 c ℝ *ᵥ ad D.L ℝ z *ᵥ x = a • ad D.L ℝ z *ᵥ x by rw [mulVec_mulVec, comparison_commutes_ad, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨i⟩ : Nonempty (Fin s) := not_isEmpty_iff.1 fun _ => v0 (f.sum.trans (Finset.sum_of_isEmpty _))
  replace toPoint2 : logDeriv2 c ℝ *ᵥ u i = a • u i := toPoint2 _ (fun x _ => st x) (st y) e i
  obtain ⟨-, u0, u1, hLeMul3⟩ := f.pos i
  generalize u i = w at toPoint2 u0 u1 hLeMul3
  have j := ((complex_structure_properties g).1 _ o.1.1).1
  have h1 := HermitianTransfer.U.exceptionRateNNReal complex_structure_properties o w
  have h2 := affine_commutator_rho c y w
  have k := congrArg (rhoLinear ℝ c) hLeMul3
  rw [show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ w = -w from mem_lie_pp_iff.1 u1, map_neg, neg_neg] at h1
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, rho_linear_bracket, rho_linear_bracket c w (_ *ᵥ y), ad_mul_vec_antisymm, map_neg] at k
  rw [← o.2] at h2
  have hRhoAnticommutes : rhoLinear ℝ c w * hcLe2 σ = -(hcLe2 σ * rhoLinear ℝ c w) := by
    linear_combination (norm := noncomm_ring) j * rhoLinear ℝ c w * hcLe2 σ - hcLe2 σ * h1
  rw [show rhoLinear ℝ c (ad D.L ℝ y *ᵥ w) = -(rhoLinear ℝ c w * hcLe2 σ) by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (hRhoAnticommutes - h2), neg_neg] at k
  have hFourSmulRhoCube : (4 : ℝ) • rhoLinear ℝ c w ^ 3 = rhoLinear ℝ c w := by
    generalize hcLe2 σ = J, rhoLinear ℝ c w = A at k j hRhoAnticommutes
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * hRhoAnticommutes) - A * hRhoAnticommutes * A) * J
  have β : (4 : ℝ) • ad D.L ℝ w ^ 5 + ad D.L ℝ w = (5 : ℝ) • ad D.L ℝ w ^ 3 := mulVec_injective (funext fun x => rho_linear_injective c (by
    simp only [add_mulVec, smul_mulVec, pow_succ, pow_zero, one_mul, ← mulVec_mulVec, map_add, map_smul, rho_linear_bracket]
    generalize rhoLinear ℝ c w = A, rhoLinear ℝ c x = X at hFourSmulRhoCube
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) A * A * hFourSmulRhoCube * X - hFourSmulRhoCube * X - (5 : ℝ) • (A * hFourSmulRhoCube * X * A) - (10 : ℝ) • (A * A * X * hFourSmulRhoCube) +
      (10 : ℝ) • (hFourSmulRhoCube * X * A * A) + (5 : ℝ) • (A * X * hFourSmulRhoCube * A) - X * hFourSmulRhoCube * A * A + X * hFourSmulRhoCube))
  have t0 := dot_trace_form_mul_vec_eq_trace_mul c w w
  rw [← killing_mul_comparison_eq_trace_form, ← mulVec_mulVec, toPoint2, mulVec_smul, dotProduct_smul, killing_eq_trace_ad_mul, smul_eq_mul] at t0
  have hRhoNeZero : rhoLinear ℝ c w ≠ 0 := fun z => u0 (rho_linear_injective c (z.trans (map_zero _).symm))
  generalize rhoLinear ℝ c w = A, ad D.L ℝ w = B at hFourSmulRhoCube β t0 hRhoNeZero
  have t1 := HermitianTransfer.FrameCompactness.trace_eq_rank_of_idempotent3 (e := (4 : ℝ) • (A * A)) (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (hFourSmulRhoCube * A))
  have t2 := HermitianTransfer.FrameCompactness.trace_eq_rank_of_idempotent3 (e := (4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B)) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 / 9 : ℝ) • B ^ 3 + (1 / 3 : ℝ) • B) * β)
  have hMatrixEstimate := HermitianTransfer.FrameCompactness.trace_eq_rank_of_idempotent3 (e := (16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((64 / 9 : ℝ) • B ^ 3 - (16 / 3 : ℝ) • B) * β)
  have hScaledSquareRankNeZero : ((4 : ℝ) • (A * A)).rank ≠ 0 := fun z => hRhoNeZero (by
    have : ((4 : ℝ) • (A * A)).mulVecLin = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z)
    rw [← hFourSmulRhoCube, pow_three', ← smul_mul_assoc, toLin'.map_eq_zero_iff.1 this, zero_mul])
  have r1 := rank_le_card_width ((4 : ℝ) • (A * A))
  have r2 := rank_le_width ((4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B))
  have hRankLeWidth := rank_le_width ((16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4)
  simp only [trace_sub, trace_smul, smul_eq_mul, Fintype.card_sum, Fintype.card_fin] at t1 t2 hMatrixEstimate r1
  generalize Matrix.rank ((4 : ℝ) • (A * A)) = i, Matrix.rank (_ - (1 / 3 : ℝ) • (B * B)) = k₁ at *
  generalize Matrix.rank (_ - (16 / 3 : ℝ) • B ^ 4) = k₂ at *
  have q : a * (4 * k₁ + k₂ : ℕ) = i := by push_cast; linear_combination t1 + 4 * t0 - a * (4 * t2 + hMatrixEstimate)
  have hK6 : ((4 * k₁ + k₂ : ℕ) : ℝ) ≠ 0 := right_ne_zero_of_mul (q.trans_ne (Nat.cast_ne_zero.2 hScaledSquareRankNeZero))
  exact ⟨i, _, by omega, r1, Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 hK6), by omega, eq_div_of_mul_eq hK6 q⟩

theorem consequence_of_common_and_shared {n : ℕ} {Q T G : SquareMatrix n ℝ} (C : RestIndex Q T) {l : ℝ} (h : (T - l • 1) * (T - l • 1) * G * ((T - l • 1) * (T - l • 1)) =
    (T - l • 1) * (T - l • 1)) : 1 - (T - l • 1) * G * (T - l • 1) = C.E l := by
  have e : T - l • 1 = C.F (id - l • 1) := by rw [map_sub, C.id, map_smul, map_one]
  have k : C.F (id - l • 1)⁻¹ * ((T - l • 1) * (T - l • 1)) = T - l • 1 := by
    rw [e, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun x => (mul_assoc _ _ _).symm.trans (inv_mul_mul_self _))
  refine C.ext' fun a _ v ev => ?_
  have n : (T - l • 1) *ᵥ v = (a - l) • v := by rw [sub_mulVec, ev, smul_mulVec, one_mulVec, sub_smul]
  generalize T - l • 1 = ν at h k n
  by_cases z : a = l
  · rw [sub_mulVec, ← mulVec_mulVec, n, ← z, C.proj_mulVec_of_eigen ev, sub_self, zero_smul, mulVec_zero, sub_zero, one_mulVec]
  · rw [C.projector_mulVec_eq_zero_of_ne ev z, ← smul_eq_zero_iff_right (sub_ne_zero.2 z), ← mulVec_smul, ← n, mulVec_mulVec, show (1 - ν * G * ν) * ν = 0 by
      linear_combination (norm := noncomm_ring) k * G * ν * ν - C.F (id - l • 1)⁻¹ * h - k, zero_mulVec]
theorem ratMatrixToReal_injective {n : ℕ} {A B : SquareMatrix n ℚ} (h : realMatrix A = realMatrix B) : A = B := Matrix.map_injective Rat.cast_injective h
variable {c}
theorem exists_bounded_commuting_idempotents (lin : BoundedGeneralizedInverse) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (n : IsBoundedApproximation D R) (s : hermitianDataHeightAtMost c R) : ∃ j ≤ E 1 R, ∃ (ε : Fin j → SquareMatrix D.n ℚ) (q : ℕ), 0 < q ∧ q ≤ E 1 R ∧
    (∀ i, realMatrix (ε i) * realMatrix (ε i) = realMatrix (ε i) ∧ (∀ x, realMatrix (ε i) * ad D.L ℝ x = ad D.L ℝ x * realMatrix (ε i)) ∧ ∀ a b, HeightAtMost2 (E 5 R) (ε i a b)) ∧
    (∀ x, (∀ i, ε i *ᵥ x = 0) → x = 0) ∧ ∀ y ∈ D.X, ∀ v ∈ D.pp y, ∑ i, logDeriv2 c ℝ *ᵥ realMatrix (ε i) *ᵥ v = (q : ℝ) • v := by
  classical
  have b := n.1
  have n1 := n.2.1.1
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  obtain ⟨Q, cartanForm_map_one, hMemQ⟩ : ∃ Q : Finset ℚ, Q.card ≤ (g + g) * (5 * D.n) ∧ ∀ a, a ∈ Q ↔
      ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k :=
    ⟨(Finset.Ioc 0 (g + g) ×ˢ Finset.Ioc 0 (5 * D.n)).image fun p => p.1 / p.2, Finset.card_image_le.trans (by simp), fun a => by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc, Prod.exists, and_assoc, eq_comm]⟩
  have x1 : Le 1 R (g + g) := .add (.pairSub s.1) (.pairSub s.1)
  have hFiveDimBound : Le 1 R (5 * D.n) := .mul .discriminant_estimates_le_bound (.pairSub n1)
  have : ∀ a : Q, ∃ (μ : ℕ) (e : SquareMatrix D.n ℚ), 0 < μ ∧ μ ≤ (g + g).factorial * (5 * D.n) ∧ μ * a.1 = (g + g).factorial ∧ matrixTracedHeight 10 (E 4 R) e ∧
      ∀ y (C : RestIndex (extendModuli D.L y) (logDeriv2 c ℝ)), realMatrix e = C.E a.1 := fun ⟨a, ha⟩ => by
    obtain ⟨i, k, i0, one_le_I_two, hK6, k1_2, e⟩ := (hMemQ a).1 ha
    obtain ⟨μ, hμ⟩ := Nat.dvd_factorial i0 one_le_I_two
    have ν : matrixTracedHeight 13 (E 2 R) (logDeriv2 c ℚ - a • 1) := (comparison_matrix_traced_height lin n s).sub2 (matrixTracedHeight.smul (.pairSub (heightAtMost_iff.2 ⟨i, k, Nat.le_add_right_of_le one_le_I_two, hK6,
      Nat.le_add_left_of_le k1_2, by simpa using e⟩) (GrowthBounds.up (GrowthBounds.le_E_one_of_Le b (x1.add hFiveDimBound).mono))) .one2)
    obtain ⟨G, g1, g2⟩ := lin _ _ (E 3 R) _ (b.E 3) (GrowthBounds.le_E_of_le 3 l) (GrowthBounds.le_E_of_le 3 l) fun x y => (ν.mul (b.E 2) (GrowthBounds.le_E_of_le 2 l) ν x y).heightAtMost_E_succ b
    have ν' : matrixTracedHeight 0 (E 4 R) (logDeriv2 c ℚ - a • 1) := fun x y => .pairSub ((ν x y).heightAtMost_E_succ b) (GrowthBounds.up le_rfl)
    have hMuPos : 0 < μ := Nat.pos_of_mul_pos_left (hμ ▸ Nat.factorial_pos _)
    rw [GrowthBounds.E_comp] at g2
    refine ⟨μ * k, 1 - (logDeriv2 c ℚ - a • 1) * G * (logDeriv2 c ℚ - a • 1), by positivity, Nat.mul_le_mul (hμ ▸ Nat.le_mul_of_pos_left _ i0) k1_2,
      by simp only [hμ, e]; push_cast; field_simp, matrixTracedHeight.one2.sub2 ((ν'.mul (b.E 4) (GrowthBounds.le_E_of_le 4 l) fun x y => .pairSub (g2 x y) le_rfl).mul (b.E 4)
        (GrowthBounds.le_E_of_le 4 l) ν'.mono), fun y C => ?_⟩
    have r : realMatrix (logDeriv2 c ℚ - a • 1) = logDeriv2 c ℝ - (a : ℝ) • 1 := by
      rw [← real_cast_comparison]
      ext i j
      simp only [realMatrix, map_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
      split_ifs <;> simp
    replace g1 := congrArg realMatrix g1
    simp only [ratMatrixToReal_mul, r] at g1
    rw [← consequence_of_common_and_shared C g1, ← r, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, ← realMatrix_one]
    exact Matrix.map_sub _ Rat.cast_sub _ _
  choose μ e hMuPos μ1 μ2 e1 e2 using this
  have e0 : realMatrix (1 - ∑ a, e a) = 1 - ∑ a, realMatrix (e a) := by
    rw [← realMatrix_one]; ext; simp only [realMatrix, map_apply, Matrix.sub_apply, Matrix.sum_apply, Rat.cast_sub, Rat.cast_sum]
  have toPoint2 := fun y (hy : y ∈ D.X) => nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 (mem_periods_of_mem_domain hy)) (comparison_self_adjoint_domain_form c y)
  obtain ⟨C⟩ := toPoint2 _ EntrywiseAnalyticAt.P.base_point_mem_domain
  have hProjectionMul : ∀ a a', realMatrix (e a) * realMatrix (e a') = if a = a' then realMatrix (e a) else 0 := fun a a' => mulVec_injective (funext fun v => by
    change _ *ᵥ v = _ *ᵥ v
    rw [← mulVec_mulVec, e2 a _ C, e2 a' _ C]
    split_ifs with h
    · rw [h, C.proj_mulVec_of_eigen (C.mulVec_proj_eigen _ v)]
    · rw [C.projector_mulVec_eq_zero_of_ne (C.mulVec_proj_eigen _ v) fun o => h (Subtype.ext (Rat.cast_injective o.symm)), zero_mulVec])
  have hProjectionCommutesAd : ∀ a x, realMatrix (e a) * ad D.L ℝ x = ad D.L ℝ x * realMatrix (e a) := fun a x => by
    rw [e2 a _ C]
    exact C.slotDegree C (φ := id) (fun a _ v h => by rw [mulVec_mulVec, comparison_commutes_ad, ← mulVec_mulVec, h, mulVec_smul, id]) _
  have countable_algebraicClosure_rat : Le 2 R (Fintype.card Q) := (x1.mul hFiveDimBound).of_le2 (by simpa using cartanForm_map_one)
  let π := (Fintype.equivFin (Option (Σ a : Q, Fin (μ a)))).symm
  refine ⟨_, GrowthBounds.le_E_one_of_Le b ?_, fun i => (π i).elim (1 - ∑ a, e a) fun p => e p.1, (g + g).factorial, Nat.factorial_pos _,
    GrowthBounds.le_E_one_of_Le b x1.factorial3.mono, fun i => ?_, fun x h => ?_, fun y hy v p => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
    exact Le.add (Le.sum2 countable_algebraicClosure_rat.mono fun a _ => ((x1.factorial3.mul hFiveDimBound.mono).of_le2 (μ1 a)).mono) .discriminant_estimates_le_bound
  · beta_reduce
    obtain _ | p := π i
    · refine ⟨?_, fun x => ?_, fun x y => (matrixTracedHeight.one2.sub2 (matrixTracedHeight.sum2 (b.E 4) (GrowthBounds.up (GrowthBounds.le_E_one_of_Le b countable_algebraicClosure_rat.mono)) e1) x y).heightAtMost_E_succ b⟩ <;>
        rw [Option.elim, e0]
      · simp [sub_mul, mul_sub, Finset.sum_mul_sum, hProjectionMul]
      · simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, hProjectionCommutesAd, one_mul, mul_one]
    · exact ⟨(hProjectionMul _ _).trans (if_pos rfl), hProjectionCommutesAd _, fun x y => (e1 _ x y).heightAtMost_E_succ b⟩
  · have h0 := h (π.symm none)
    have h1 := fun a => h (π.symm (some ⟨a, 0, hMuPos a⟩))
    simp only [π.apply_symm_apply, Option.elim] at h0 h1
    simpa [sub_mulVec, sum_mulVec, h1] using h0
  obtain ⟨C⟩ := toPoint2 y hy
  obtain ⟨σ, o⟩ := on g _ m _ _ c D.mem y hy
  have hProjectionSum : ∑ a, realMatrix (e a) *ᵥ v = v := by
    rw [← C.sum_proj_mulVec v]
    simp only [mulVec_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases z : C.E a *ᵥ v = 0
    · simp [z]
    obtain ⟨i, k, i0, one_le_I_two, hK6, k1_2, r⟩ := embed2 c hy o (C.diagonal_equalizer_stable (by
      rintro _ ⟨x, rfl⟩
      exact ⟨logDeriv2 c ℝ *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, comparison_commutes_ad]⟩) _ v p) z (C.mulVec_proj_eigen a v)
    have r' : a = ((i / k : ℚ) : ℝ) := by rw [r]; push_cast; rfl
    rw [Finset.sum_eq_single ⟨_, (hMemQ _).2 ⟨i, k, i0, one_le_I_two, hK6, k1_2, rfl⟩⟩ (fun a' _ d => by
      rw [e2 a' _ C, C.projector_mulVec_eq_zero_of_ne (C.mulVec_proj_eigen _ v) fun o => d (Subtype.ext (Rat.cast_injective (o.symm.trans r')))]) (by simp), e2 _ _ C, ← r',
      C.proj_mulVec_of_eigen (C.mulVec_proj_eigen _ v)]
  rw [π.sum_comp fun o => logDeriv2 c ℝ *ᵥ realMatrix (o.elim (1 - ∑ a, e a) fun p => e p.1) *ᵥ v, Fintype.sum_option, Fintype.sum_sigma]
  simp only [Option.elim, e0, sub_mulVec, one_mulVec, sum_mulVec, hProjectionSum, sub_self, mulVec_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  conv_rhs => rw [← hProjectionSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e2 a _ C, C.mulVec_proj_eigen, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  exact congrArg (· • _) (by exact_mod_cast μ2 a)
theorem trace_blockDiag_eq_sum {j : ℕ} (A : Fin j → MatrixFamily g ℝ) : (φ ℝ A).trace = ∑ i, (A i).trace := by
  rw [← trace_blockDiagonal]
  exact (e2 g j).symm.sum_comp fun p => blockDiagonal A p p
theorem matrixTracedHeight.φ {j k : ℕ} {A : Fin j → MatrixFamily g ℚ} (h : ∀ i, matrixTracedHeight k R (A i)) : matrixTracedHeight k R (φ ℚ A) := fun x y => by
  obtain ⟨⟨p, i⟩, rfl⟩ := (e2 g j).surjective x
  obtain ⟨⟨q, i'⟩, rfl⟩ := (e2 g j).surjective y
  rw [blockMatrix_apply]
  exact tracedHeight.ite6 _ (h i p q)

theorem wiring_construction (on : HermitianTransfer.HermitianPointsHaveDomainLifts) : PeriodRepresentationFromInverseAndTorsion := fun lin hAux D g m c R n s => by
  obtain ⟨j, hjSpec, ε, q, q0, cartanForm_map_one, h1, h2, h3⟩ := exists_bounded_commuting_idempotents lin on n s
  obtain ⟨y, u, ⟨hy, u1, hLeMul3⟩, hPairSpec⟩ := hAux D R n
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hLeMul3
  choose τ hτ using fun i => on g _ m _ _ c D.mem _ (idempotent_combination_mem (h1 i).1 (h1 i).2.1 EntrywiseAnalyticAt.P.base_point_mem_domain hy)
  have b := n.1
  have l := GrowthBounds.le_E_of_le 5 (show Fintype.card (Fin D.n) ≤ R by simpa using n.2.1.1)
  have one_le_I_two : ∀ i, ε i * ε i = ε i := fun i => ratMatrixToReal_injective (by rw [ratMatrixToReal_mul, (h1 i).1])
  have hEpsilonCommutesAd : ∀ i x, ε i * ad D.L ℚ x = ad D.L ℚ x * ε i := fun i x => ratMatrixToReal_injective (by rw [ratMatrixToReal_mul, ratMatrixToReal_mul, ← ad_rat_cast_real, (h1 i).2.1])
  have monoElt : ∀ (e e' : SquareMatrix D.n ℚ) x x', (∀ x, e * ad D.L ℚ x = ad D.L ℚ x * e) → (∀ x, e' * ad D.L ℚ x = ad D.L ℚ x * e') →
      ad D.L ℚ (e *ᵥ x) *ᵥ e' *ᵥ x' = (e * e') *ᵥ ad D.L ℚ x *ᵥ x' := fun e e' x x' p p' => by
    rw [ad_mul_vec_of_commutes_ad p, mulVec_mulVec, mul_assoc, ← p', ← mul_assoc, mulVec_mulVec]
  have hComplementCommutesAd : ∀ i x, (1 - ε i) * ad D.L ℚ x = ad D.L ℚ x * (1 - ε i) := fun i x => by rw [sub_mul, mul_sub, hEpsilonCommutesAd, one_mul, mul_one]
  obtain ⟨P, W, p1, p2, hPWSpec⟩ : ∃ (P : Fin (m + D.n) → Vec2 D.n ℚ) (W : Fin (m + D.n) → Vec2 m ℚ), (∀ k l, ad D.L ℚ (P k) *ᵥ P l = 0) ∧
      (∀ k, (∀ i, tracedHeight 0 (E 5 R) (P k i)) ∧ ∀ i, tracedHeight 0 (E 5 R) (W k i)) ∧
      ∃ t : Vec2 (m + D.n) ℝ, ∑ k, t k • countable_algebraicClosure_rat (P k) = (2 : ℝ) • y ∧ ∑ k, t k • countable_algebraicClosure_rat (W k) = c.t :=
    ⟨Fin.append 0 u, Fin.append (fun k i => if i = k then 1 else 0) 0, fun k l => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [ad_zero, u1],
      fun k => by
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
        exacts [⟨fun _ => .ite6 False .one2, fun _ => .ite6 _ .one2⟩, ⟨fun i => .pairSub (hPairSpec k i) le_rfl, fun _ => .ite6 False .one2⟩],
      Fin.append c.t ((2 : ℝ) • a), by rw [← ha]; ext i; simp [Fin.sum_univ_add, countable_algebraicClosure_rat, Finset.mul_sum, mul_assoc], by
        ext i; simp [Fin.sum_univ_add, countable_algebraicClosure_rat, apply_ite]⟩
  obtain ⟨t, t1, t2⟩ := hPWSpec
  have sp : ∀ x w, IsInfinitesimallySymplectic (rhoLinear ℚ c x + zCombination ℚ c w) := fun x w => HermitianTransfer.B.generated_lie_is_symplectic c local_uniformization _ ((HermitianTransfer.B.mem_lie_span_iff_rho_add_central c _).2 ⟨x, w, rfl⟩)
  have hPhiBasisSum : ∀ x : Vec2 D.n ℚ, ∑ k, x k • φ ℚ (fun i => rhoLinear ℚ c (ε i *ᵥ Pi.single k 1)) = φ ℚ fun i => rhoLinear ℚ c (ε i *ᵥ x) := fun x => by
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, ← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ' x]
  have sr : ∀ x : Vec2 D.n ℝ, ∑ k, x k • (φ ℚ fun i => rhoLinear ℚ c (ε i *ᵥ Pi.single k 1)).map (Rat.cast : ℚ → ℝ) =
      φ ℝ fun i => rhoLinear ℝ c (realMatrix (ε i) *ᵥ x) := fun x => by
    simp only [map_blockDiagonal _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, show ∀ z, (rhoLinear ℚ c z).map Rat.cast = rhoLinear ℝ c (countable_algebraicClosure_rat z) from to_real_rho_linear c, ← map_smul, ← map_sum]
    exact congrArg _ (funext fun k => by simp [countable_algebraicClosure_rat, realMatrix, mulVec, dotProduct, Pi.single_apply, mul_comm])
  have cm : ∀ (A B : Fin j → Vec2 D.n ℚ) w w', (∀ i, ad D.L ℚ (A i) *ᵥ B i = 0) → φ ℚ (fun i => rhoLinear ℚ c (A i) + zCombination ℚ c w) *
      φ ℚ (fun i => rhoLinear ℚ c (B i) + zCombination ℚ c w') = φ ℚ (fun i => rhoLinear ℚ c (B i) + zCombination ℚ c w') * φ ℚ fun i => rhoLinear ℚ c (A i) + zCombination ℚ c w :=
    fun A B w w' h => by
      rw [← map_mul, ← map_mul]
      exact congrArg _ (funext fun i => sub_eq_zero.1 ((HermitianTransfer.B.commutator_rho_add_central c _ _ _ _).trans (by rw [h, map_zero])))
  have hs : ∀ {κ : Type} [Fintype κ] {k} {x : κ → ℚ} {A : κ → MatrixFamily g ℚ}, Fintype.card κ ≤ E 5 R → (∀ i, tracedHeight k (E 5 R) (x i)) →
      (∀ i a b, HeightAtMost2 R (A i a b)) → matrixTracedHeight (k + 4) (E 5 R) (∑ i, x i • (A i).map (Rat.cast : ℚ → ℚ)) := fun l p p' =>
    matrixTracedHeight.sum2 (b.E 5) l fun i => matrixTracedHeight.smul (p i) fun _ _ => .pairSub (p' i _ _) (GrowthBounds.le_E _ _)
  have he : ∀ i, matrixTracedHeight 0 (E 5 R) (ε i) := fun i x y => .pairSub ((h1 i).2.2 x y) le_rfl
  refine ⟨j * g, m + D.n, ⟨fun k => φ ℚ fun i => rhoLinear ℚ c (ε i *ᵥ Pi.single k 1),
    fun k => φ ℚ fun i => rhoLinear ℚ c ((1 - ε i) *ᵥ P k) + zCombination ℚ c (W k), t, GrowthBounds.U.shiftedVertexProduct τ, Fintype.linearIndependent_iff.2 fun x h =>
      congrFun (h2 x fun i => rho_linear_injective c ((congrFun (blockMatrix_injective _ ((hPhiBasisSum x).symm.trans (h.trans (map_zero _).symm))) i).trans (map_zero _).symm)),
    fun k l => ?_, fun k => (block_infinitesimally_symplectic_iff _).2 fun i => by simpa using sp _ 0, fun k => (block_infinitesimally_symplectic_iff _).2 fun i => sp _ _,
    fun k => ⟨fun l => by
      simpa only [map_zero, add_zero] using cm _ (fun i => ε i *ᵥ Pi.single l 1) (W k) 0 fun i => by
        rw [monoElt _ _ _ _ (hComplementCommutesAd i) (hEpsilonCommutesAd i), sub_mul, one_mul, one_le_I_two, sub_self, zero_mulVec],
      fun l => cm _ _ _ _ fun i => by rw [monoElt _ _ _ _ (hComplementCommutesAd i) (hComplementCommutesAd i), p1, mulVec_zero]⟩,
    blockDiagonal_mem_upperHalf fun i => (hτ i).1.1, (((complex_structure_properties _).1 _ (blockDiagonal_mem_upperHalf fun i => (hτ i).1.1)).2.2.2.2 _).2 ?_⟩, q, q0, GrowthBounds.up cartanForm_map_one,
    ⟨GrowthBounds.up (GrowthBounds.le_E_succ_of_Le b (.mul (.pairSub hjSpec) (.pairSub (GrowthBounds.le_E_of_le 1 s.1)))), GrowthBounds.up (GrowthBounds.le_E_one_of_Le b (.add (.pairSub s.2.1) (.pairSub n.2.1.1))),
      fun k x y => heightAtMost_mono ((matrixTracedHeight.φ (fun i => hs l (fun x => tracedHeight.sum2 (b.E 5) (.pairSub l) fun z => (he i x z).mul (by
        rw [Pi.single_apply]; exact .ite6 _ .one2)) s.2.2.1) x y).heightAtMost_E_succ b) (GrowthBounds.up le_rfl),
      fun k x y => heightAtMost_mono ((matrixTracedHeight.φ (fun i => (hs l (fun x => tracedHeight.sum2 (b.E 5) (.pairSub l) fun z => (matrixTracedHeight.one2.sub2 (he i) x z).mul
        ((p2 k).1 z).mono) s.2.2.1).add (hs (GrowthBounds.le_E_of_le 5 (by simpa using s.2.1)) (p2 k).2 s.2.2.2).mono) x y).heightAtMost_E_succ b) (GrowthBounds.up le_rfl)⟩,
    fun y hy v p => ?_⟩
  · rw [hPhiBasisSum fun s => D.L.c k s l, ← map_mul, ← map_mul, ← map_sub]
    refine congrArg _ (funext fun i => (rho_linear_bracket c _ _).symm.trans (congrArg _ ?_))
    rw [monoElt _ _ _ _ (hEpsilonCommutesAd i) (hEpsilonCommutesAd i), one_le_I_two, ad_eq_ad_linear, adLinear, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl
  · rw [block_real_part_eq fun i => (hτ i).1.1, sr]
    simp only [map_blockDiagonal _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum, ← map_add]
    refine congrArg _ (funext fun i => ?_)
    have r : realMatrix (1 - ε i) = 1 - realMatrix (ε i) := realMatrix_one ▸ Matrix.map_sub _ Rat.cast_sub _ _
    simp only [(hτ i).2, HermitianTransfer.B.double_eq_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, show ∀ z w, (rhoLinear ℚ c z + zCombination ℚ c w).map Rat.cast =
      rhoLinear ℝ c (countable_algebraicClosure_rat z) + zCombination ℝ c (countable_algebraicClosure_rat w) from fun z w => (HermitianTransfer.B.toR_add2 _ _).trans (congrArg₂ (· + ·) (to_real_rho_linear c z) (to_real_central_linear c w)), smul_add,
      Finset.sum_add_distrib, ← realMatrix_mulVec_cast, r, map_add]
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, t1, t2, add_assoc]
  · rw [HermitianTransfer.PeriodRepresentation.rho2, sr, sq, ← map_mul, trace_blockDiag_eq_sum, ← smul_eq_mul (q : ℝ), ← dotProduct_smul, ← mulVec_smul, ← h3 y hy v p, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : realMatrix (ε i) *ᵥ logDeriv2 c ℝ *ᵥ realMatrix (ε i) *ᵥ v = logDeriv2 c ℝ *ᵥ realMatrix (ε i) *ᵥ v := ad_injective D.mem (by
      rw [ad_mul_vec_of_commutes_ad (h1 i).2.1, (h1 i).2.1, ad_mul_vec_of_commutes_ad (comparison_commutes_ad c), ad_mul_vec_of_commutes_ad (h1 i).2.1, (h1 i).2.1, mul_assoc, mul_assoc, (h1 i).1])
    rw [Pi.mul_apply, ← dot_trace_form_mul_vec_eq_trace_mul, ← killing_mul_comparison_eq_trace_form, ← mulVec_mulVec, ← vecMul_transpose (realMatrix (ε i)) v, ← dotProduct_mulVec, vecMul_transpose,
      mulVec_mulVec _ _ (killingMatrix2 D.L ℝ), killing_self_adjoint_of_commutes_ad (h1 i).2.1, ← mulVec_mulVec, e]

end PureShimuraBounds2.B
