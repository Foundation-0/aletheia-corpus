/- Reading edition
Uses matrix entry estimates and Killing form inequalities to obtain bounded congruence
reductions and construct finite families of representatives with explicit cardinality
bounds.
-/

import P.SpecialPoints.M.MatrixReductionAndIntegralSizeCriteria
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.PureShimura.R.RationalMatrixActionsAndCongruence
import P.PureShimura.C.CartanInvolutionSl2Decomposition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z.GenericValueBounds
open PureShimura2 PureShimura2.Z PureShimura2.Z.logT PureShimura2.H PureShimura2.L PureShimura2.LinearGroup Matrix AlgebraicHeight
attribute [local irreducible] scale2
variable {n k l R X a b q d : ℕ} {F : ℕ → ℕ} {D : Datum2} {L : LieLattice2 n} {M N g g' : SquareMatrix n ℝ} {y : Vec2 n ℝ}
theorem ack_iterate_mono_index3 (h : k ≤ l) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) h R
theorem hIndicatorF (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (k : ℕ) (h : k ≤ 99 := by omega) : scale2^[k] R ≤ F R := (iterate_le_A_one_of_large b).trans ((ack_iterate_mono_index3 (by omega)).trans (g.le R))
theorem growth_iterate_le_enlargement (g : MonotoneWithAckermannLowerBound F) (h : k ≤ 99) : F^[k] R ≤ hxPolar F R :=
  Function.monotone_iterate_of_id_le (f := F) (fun x => (ack_iterate_mono_index3 (Nat.zero_le 9)).trans (g.le x)) h R
theorem bounded_root_of_linear_relation {K : Type} [CommRing K] {z : K} {u v : ℤ} (p : 0 < u) (h : u ≤ b) (h' : |v| ≤ b) (e : u * z = v) : flagWeightsSatisfy b z := by
  have c : ∀ i, (Polynomial.C u * .X + .C (-v)).coeff i = (if i = 1 then u else 0) + if i = 0 then -v else 0 :=
    fun i => by rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have d : 1 ≤ b := by omega
  refine ⟨Polynomial.C u * Polynomial.X + Polynomial.C (-v), fun z => ?_, (Polynomial.natDegree_linear_le (a := u) (b := -v)).trans d,
    fun i => ?_, ?_⟩
  · have := c 1
    rw [z, Polynomial.coeff_zero, if_pos rfl, if_neg one_ne_zero] at this
    omega
  · rw [c, abs_le]
    rw [abs_le] at h'
    split_ifs <;> omega
  · rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast, e, Int.cast_neg, add_neg_cancel]
theorem bounded_root_of_rat_num_den {r : ℚ} (h : r.den ≤ b) (h' : |r.num| ≤ b) : flagWeightsSatisfy b r :=
  bounded_root_of_linear_relation (Nat.cast_pos.2 r.den_pos) (Nat.cast_le.2 h) h' ((congrArg (· * r) (Int.cast_natCast _)).trans r.den_mul_eq_num)
def Control (X k : ℕ) (M : SquareMatrix n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
theorem scaleChain (c : n ≤ X) {f : Fin n → ℝ} (h : ∀ i, |f i| ≤ (X : ℝ) ^ k) : |∑ i, f i| ≤ (X : ℝ) ^ (k + 1) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by
    rw [Finset.card_fin, nsmul_eq_mul, pow_succ']; gcongr))
theorem zero_add_shift_eq_mixed_add_zero {u v : ℝ} (h : |u| ≤ (X : ℝ) ^ k) (h' : |v| ≤ (X : ℝ) ^ l) : |u * v| ≤ (X : ℝ) ^ (k + l) := by rw [abs_mul, pow_add]; gcongr
theorem Control.mul (h : Control X k M) (c : n ≤ X) (h' : Control X l N) : Control X (k + l + 1) (M * N) := fun _ _ => scaleChain c fun _ => zero_add_shift_eq_mixed_add_zero (h _ _) (h' _ _)
theorem matrix_bound_int_cast {B : SquareMatrix n ℤ} (h : ∀ i j, |B i j| ≤ X) : Control X 1 (B.map Int.cast) := fun i j => by
  rw [pow_one, map_apply]; exact_mod_cast h i j
theorem scaledBoxBudget (s : Small2 L X) : Control X 4 (killingMatrix2 L ℝ) := fun i j => by
  have := scaleChain s.1 fun a => (matrix_bound_int_cast (s.2 i)).mul s.1 (matrix_bound_int_cast (s.2 j)) a a
  simpa [killingMatrix2, trace, mul_apply] using this
theorem matrix_bound_of_small (s : Small2 L X) (c : 3 ≤ X) (h : ∀ i, |y i| ≤ X) : Control X 13 (extendModuli L y) := fun i j => by
  have a : Control X 3 (ad L ℝ y) := fun i j => by
    rw [ad, Matrix.sum_apply]; exact scaleChain s.1 fun a => zero_add_shift_eq_mixed_add_zero ((h a).trans_eq (pow_one _).symm) (matrix_bound_int_cast (s.2 a) i j)
  refine (abs_neg _).trans_le ((scaledBoxBudget s).mul (l := 8) s.1 (fun i j => ?_) i j)
  have t : |(ad L ℝ y * ad L ℝ y) i j| ≤ (X : ℝ) ^ 7 := a.mul s.1 a i j
  have x : (3 : ℝ) ≤ X := by exact_mod_cast c
  have o : |(1 : SquareMatrix n ℝ) i j| ≤ (X : ℝ) ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (by linarith))
  change |(1 : SquareMatrix n ℝ) i j + 2 * (ad L ℝ y ^ 2) i j| ≤ _
  rw [pow_two, pow_succ _ 7]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith [mul_le_mul_of_nonneg_left x ((abs_nonneg _).trans o)]
theorem period_quadratic_form_invariant (h : harm L g) (e : g * g' = 1) (y v) : g *ᵥ v ⬝ᵥ extendModuli L (g *ᵥ y) *ᵥ g *ᵥ v = v ⬝ᵥ extendModuli L y *ᵥ v := by
  have t : twistMatrix L (g *ᵥ y) * g = g * twistMatrix L y := by
    rw [twistMatrix, twistMatrix, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_two, pow_two, mul_assoc, ← h y, ← mul_assoc, ← h y,
      mul_assoc]
  change _ ⬝ᵥ (-(killingMatrix2 L ℝ * twistMatrix L _)) *ᵥ _ = _ ⬝ᵥ (-(killingMatrix2 L ℝ * twistMatrix L _)) *ᵥ _
  rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, h.killingMatrix2 e]
theorem killing_pairing_sq_le (h : y ∈ periodPoints2 L) (u w) : (u ⬝ᵥ killingMatrix2 L ℝ *ᵥ w) ^ 2 ≤ (u ⬝ᵥ extendModuli L y *ᵥ u) * (w ⬝ᵥ extendModuli L y *ᵥ w) := by
  have hSymmDot : ∀ M : SquareMatrix n ℝ, Mᵀ = M → ∀ u w, u ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ u := fun M e u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, e, dotProduct_comm]
  have e : ∀ w, extendModuli L y *ᵥ w = -(killingMatrix2 L ℝ *ᵥ twistMatrix L y *ᵥ w) := fun w => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  have := discrim_le_zero (a := u ⬝ᵥ extendModuli L y *ᵥ u) (b := -2 * (u ⬝ᵥ killingMatrix2 L ℝ *ᵥ w)) (c := w ⬝ᵥ extendModuli L y *ᵥ w) fun t => by
    have := (hodgeMetric_posDef2 h).posSemidef.dotProduct_mulVec_nonneg (t • u + twistMatrix L y *ᵥ w)
    rw [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hSymmDot (extendModuli L y) (hodgeMetric_posDef2 h).1 (twistMatrix L y *ᵥ w) (t • u), e (twistMatrix L y *ᵥ w), encoding_of_combined_input h,
      dotProduct_neg (twistMatrix L y *ᵥ w), hSymmDot (killingMatrix2 L ℝ) (Matrix.ext fun _ _ => congrArg Int.cast (trace_mul_comm _ _)) (twistMatrix L y *ᵥ w), ← dotProduct_neg,
      ← e] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_neg] at this
    linarith
  rw [discrim] at this
  linarith
theorem admissible_of_congruence_mul {α γ} (q0 : 0 < q) (h : HasBoundedDenominator D q α) (m : γ ∈ D.level2 3) : HasBoundedDenominator D q (castMap2 γ * α) :=
  ⟨basisChange_mul (basisChange_of_mem_congruence m) h.1, den_dvd_of_smul_mem_integral q0 (by rw [← mul_smul_comm]; exact mul_mem ⟨γ.1, rfl⟩ (smul_mem_integral_of_den_dvd h.2))⟩

theorem bounded_congruence_reduction : congruenceReductionCriterion := fun F inducedMap hFMono _ D R b s l q hBound66 q0 α h => by
  obtain ⟨γ, m, P, hGammaProp, hPathEnd, χ, -, hWidthBound, hTwoMulDistLe, hTernaryWeights⟩ := (hFMono D R s).1 _ (mapsTo2 h.1 (mem_connectedComponentIn D.mem))
  have h' := admissible_of_congruence_mul q0 h m
  rw [← actOn_intCast_eq_arithmeticAction, ← action_mul4] at hPathEnd hTwoMulDistLe hTernaryWeights
  refine ⟨γ, m, ?_⟩
  generalize castMap2 γ * α = β at *
  have x1 : R + 1 ≤ F R := le_trans (by nlinarith) ((square_le_bound R).trans (hIndicatorF inducedMap s.1 1))
  have hFRGe : 65536 ≤ F R := le_trans s.1 (by omega)
  replace l : F R ^ 18 ≤ b := (twice_pow_le (by omega) (by omega)).trans ((hIndicatorF inducedMap hFRGe 1).trans ((growth_iterate_le_enlargement (k := 2) inducedMap (by omega)).trans l))
  generalize F R = X at *
  have c : D.n ≤ X := s.2.1.1.trans (by omega)
  have x0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have B := matrix_bound_of_small (L := D.L) (y := D.y₀) ⟨c, fun i j k => (s.2.1.2 i j k).trans (by omega)⟩ (by omega) fun i => by
    obtain ⟨p, p1, p2, hPDegree, hPAeval⟩ := s.2.2 (i, ())
    have := (K.EqualityExpansion.algebraic_height_properties R (D.y₀ i) ⟨p, p1, p2, hPDegree, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ p).trans
      ((congrArg _ hPAeval).trans (map_zero _))⟩).1
    rw [Complex.norm_real] at this
    exact this.trans (by exact_mod_cast x1)
  have e : realMatrix β * realMatrix β⁻¹ = 1 := by rw [← ratMatrixToReal_mul, mul_nonsing_inv _ (isUnit_det_of_basisChange h'.1), realMatrix_one]
  have hm : harm D.L (realMatrix β) := realMatrix_mul_ad_eq_ad_mul h'.1.2.2
  have hMatMulInv : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map Int.cast = 1 := (map_mul (Int.castRingHom ℝ).mapMatrix _ _).symm.trans (by simp)
  have v : ∀ j, realMatrix β *ᵥ Pi.single j 1 ⬝ᵥ extendModuli D.L (realMatrix β *ᵥ D.y₀) *ᵥ realMatrix β *ᵥ Pi.single j 1 ≤ (X : ℝ) ^ 13 := fun j => by
    rw [period_quadratic_form_invariant hm e]; simpa using (le_abs_self _).trans (B j j)
  have hQuadForm : ∀ (T : SquareMatrix D.n ℝ) u, u ⬝ᵥ (Tᵀ * D.twistedKillingForm (modularAction D β D.y₀) * T) *ᵥ u = T *ᵥ u ⬝ᵥ extendModuli D.L (realMatrix β *ᵥ D.y₀) *ᵥ T *ᵥ u := fun T u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  obtain ⟨Z, hZSpec⟩ := smul_mem_integral_of_den_dvd h'.2
  have lo : ∀ i, 1 ≤ (X : ℝ) ^ 16 * χ i := fun i => by
    have t : ∀ j, ((P.1ᵀ * killingMatrix2 D.L ℤ * Z) i j : ℝ) = q * (P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ realMatrix β *ᵥ Pi.single j 1) := fun j => by
      have : (Int.castRingHom ℝ).mapMatrix (P.1ᵀ * killingMatrix2 D.L ℤ * Z) = (q : ℝ) • ((P.1.map Int.cast)ᵀ * killingMatrix2 D.L ℝ * realMatrix β) := by
        rw [map_mul, map_mul, ← mul_smul_comm]
        exact congrArg _ (Matrix.ext fun a j => by simpa [realMatrix] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ hZSpec a j))
      rw [← vecMul_transpose (P.1.map _), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, single_one_dotProduct]
      exact congrFun₂ this i j
    obtain ⟨j, n⟩ : ∃ j, (P.1ᵀ * killingMatrix2 D.L ℤ * Z) i j ≠ 0 := by_contra fun z => by
      have : height_mul2 _ (P.1ᵀ * killingMatrix2 D.L ℤ * Z) = (castMap2 P)ᵀ * killingMatrix2 D.L ℚ * q • β := by rw [map_mul, map_mul, hZSpec]; rfl
      replace := congrArg det this
      rw [← RingHom.map_det, det_eq_zero_of_row_eq_zero i (not_exists_not.1 z), map_zero, det_mul, det_mul, det_transpose,
        ← Nat.cast_smul_eq_nsmul ℚ, det_smul] at this
      exact mul_ne_zero (mul_ne_zero ((isUnit_iff_isUnit_det _).1 (P.isUnit.map (height_mul2 _))).ne_zero (killing_det_ne_zero D.mem))
        (mul_ne_zero (by positivity) (isUnit_det_of_basisChange h'.1).ne_zero) this.symm
    have a := killing_pairing_sq_le (connectedComponentIn_subset _ _ hPathEnd) (P.1.map Int.cast *ᵥ Pi.single i 1) (realMatrix β *ᵥ Pi.single j 1)
    have u : P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ extendModuli D.L (realMatrix β *ᵥ D.y₀) *ᵥ P.1.map Int.cast *ᵥ Pi.single i 1 ≤ X * χ i := by
      rw [← hQuadForm, mulVec_single_one, single_one_dotProduct]
      exact (le_abs_self _).trans ((inv_mul_le_iff₀ x0).1 (one_div (X : ℝ) ▸ hTwoMulDistLe i i))
    have o : (1 : ℝ) ≤ ((P.1ᵀ * killingMatrix2 D.L ℤ * Z) i j : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs n)
    have := hWidthBound i
    rw [t, mul_pow] at o
    exact o.trans ((mul_le_mul (pow_le_pow_left₀ q.cast_nonneg (Nat.cast_le.2 (by omega : q ≤ X)) 2) (a.trans (mul_le_mul u (v j)
      ((hodgeMetric_posDef2 (connectedComponentIn_subset _ _ hPathEnd)).posSemidef.dotProduct_mulVec_nonneg _) (by positivity))) (sq_nonneg _)
        (sq_nonneg _)).trans_eq (by ring))
  have hEntryBound : Control X 15 (P⁻¹.1.map Int.cast * realMatrix β) := fun i j => abs_le_of_sq_le_sq (by
    have := hTernaryWeights ((P⁻¹.1.map Int.cast * realMatrix β) *ᵥ Pi.single j 1)
    rw [hQuadForm, mulVec_mulVec _ (P.1.map _), ← mul_assoc, hMatMulInv, one_mul, one_div, inv_mul_le_iff₀ x0, mulVec_single_one (_ * _)] at this
    have := ((Finset.single_le_sum (fun a _ => mul_nonneg (hWidthBound a).le (sq_nonneg _)) (Finset.mem_univ i)).trans this).trans
      (mul_le_mul_of_nonneg_left (v j) x0.le)
    exact (le_mul_of_one_le_left (sq_nonneg _) (lo i)).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left this
      (by positivity)).trans_eq (by ring)))) (by positivity)
  intro i j
  have := (matrix_bound_int_cast fun i j => (hGammaProp i j).1).mul c hEntryBound i j
  rw [← mul_assoc, hMatMulInv, one_mul] at this
  have d : (β i j).den ≤ X := (Nat.le_of_dvd q0 (h'.2 i j)).trans (by omega)
  refine alg_bound_mono (bounded_root_of_rat_num_den (d.trans (Nat.le_self_pow (by omega) X)) ?_) l
  have := zero_add_shift_eq_mixed_add_zero (k := 1) (u := (β i j).den) (by rw [Nat.abs_cast, pow_one]; exact_mod_cast d) this
  rw [show ((β i j).den : ℝ) * realMatrix β i j = (β i j).num by rw [realMatrix, map_apply]; exact_mod_cast Rat.den_mul_eq_num _] at this
  exact_mod_cast this

theorem exists_congruence_representatives (q0 : 0 < q) (d0 : 0 < d) {B₀} (hA : height_mul2 _ B₀ = d • (killingMatrix2 D.L ℚ)⁻¹) (S : SquareMatrix D.n ℚ → Prop) (s1 : S 1)
    (s2 : ∀ α, HasBoundedDenominator D q α → ∃ γ ∈ D.level2 3, S (castMap2 γ * α)) : ∃ 𝒜 : Fin (((3 * (d * q) ^ 2) ^ D.n) ^ D.n + 1) → SquareMatrix D.n ℚ, 𝒜 0 = 1 ∧
      GradingRep (3 * (d * q) ^ 2) 𝒜 ∧ (∀ i, S (𝒜 i)) ∧ ∀ α, HasBoundedDenominator D q α → ∃ i, ∃ δ ∈ D.level2 3, α = castMap2 δ * 𝒜 i := by
  have hDQPos := Nat.mul_pos d0 q0
  have hScaledPairMem : ∀ α, HasBoundedDenominator D q α → (d * q) • α ∈ intMatrixSubring D.n ∧ (d * q) • α⁻¹ ∈ intMatrixSubring D.n := fun α h => by
    obtain ⟨B, e⟩ := smul_mem_integral_of_den_dvd h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (smul_mem_integral_of_den_dvd h.2) d, B₀ * Bᵀ * killingMatrix2 D.L ℤ, ?_⟩
    rw [map_mul, map_mul, hA, show height_mul2 _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show height_mul2 _ (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (killingMatrix2 D.L ℚ)⁻¹ * αᵀ * killingMatrix2 D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, transpose_killing_conj_eq h.1, nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : HasBoundedDenominator D q 1 := ⟨basisChange_one, den_dvd_of_smul_mem_integral q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at hDQPos hScaledPairMem
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (hScaledPairMem α h).1
  choose r r1 r2 using fun t : SquareMatrix D.n (ZMod (3 * Q ^ 2)) => show ∃ β, HasBoundedDenominator D q β ∧ ∀ α, HasBoundedDenominator D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, HasBoundedDenominator D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  choose! γ g1 g2 using s2
  have e : SquareMatrix D.n (ZMod (3 * Q ^ 2)) ≃ Fin (((3 * Q ^ 2) ^ D.n) ^ D.n) :=
    Fintype.equivFinOfCardEq (α := Fin D.n → Fin D.n → ZMod (3 * Q ^ 2)) (by simp)
  have hQProp : ∀ i, HasBoundedDenominator D q ((Fin.cons 1 fun i => castMap2 (γ (r (e.symm i))) * r (e.symm i) : Fin (_ + 1) → SquareMatrix D.n ℚ) i) :=
    Fin.cases o fun i => admissible_of_congruence_mul q0 (r1 _) (g1 _ (r1 _))
  refine ⟨_, rfl, ⟨by positivity, ⟨Q, dvd_rfl, fun i => ⟨⟨(hQProp i).1, den_dvd_of_smul_mem_integral hDQPos (hScaledPairMem _ (hQProp i)).1⟩, basisChange_inv (hQProp i).1, den_dvd_of_smul_mem_integral hDQPos (hScaledPairMem _ (hQProp i)).2⟩⟩,
    fun i γ g => ?_⟩, Fin.cases s1 fun i => g2 _ (r1 _), fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := exists_integral_conjugate (hQProp i).1 (hScaledPairMem _ (hQProp i)).1 (hScaledPairMem _ (hQProp i)).2 dvd_rfl (congr_one_of_mem_congruence g)
    obtain ⟨δ, b1, b2⟩ := exists_mem_congruence_eq_one_add_smul (basisChange_mul (basisChange_mul (hQProp i).1 (basisChange_of_mem_congruence g)) (basisChange_inv (hQProp i).1)) s c
    exact ⟨δ, b1, by rw [b2, nonsing_inv_mul_cancel_right _ _ (isUnit_det_of_basisChange (hQProp i).1)]⟩
  · obtain ⟨S, s, c⟩ := congr_iff_exists_integral_diff.1 (congr_iff_reduce_eq2.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := eq_of_nat_smul_eq hDQPos (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, b1, b2⟩ := exists_mem_congruence_eq_one_add_smul (M := 3) (basisChange_mul h.1 (basisChange_inv b.1)) (mul_mem s (hScaledPairMem β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (isUnit_det_of_basisChange b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    refine ⟨δ * (γ β)⁻¹, mul_mem b1 (inv_mem (g1 β b)), ?_⟩
    rw [← mul_assoc, show castMap2 _ * castMap2 _ = castMap2 δ from (cast_integral_matrix_mul _ _).symm.trans (by rw [inv_mul_cancel_right]; rfl), b2,
      nonsing_inv_mul_cancel_right _ _ (isUnit_det_of_basisChange b.1)]
theorem subalgebra_eq_top_of_generators : finiteRepresentativesOfReduction := fun F inducedMap scaleChain D R b s l q hBound66 q0 => by
  replace l : F R ≤ b := (growth_iterate_le_enlargement (k := 1) inducedMap (by omega)).trans l
  have r : 65536 ≤ R := s.1
  have c : ((killingMatrix2 D.L ℤ).det : ℚ) = (killingMatrix2 D.L ℚ).det := Int.cast_det _
  have n : (killingMatrix2 D.L ℤ).det ≠ 0 := fun z => killing_det_ne_zero D.mem (by rw [← c, z, Int.cast_zero])
  have u : R ≤ F R := hIndicatorF inducedMap s.1 0
  obtain ⟨𝒜, h⟩ := exists_congruence_representatives (B₀ := (killingMatrix2 D.L ℤ).det.sign • (killingMatrix2 D.L ℤ).adjugate) q0 (Int.natAbs_pos.2 n) (by
    rw [map_zsmul, RingHom.map_adjugate, inv_def, Ring.inverse_eq_inv', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_natCast,
      ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, c, mul_inv_cancel_right₀ (killing_det_ne_zero D.mem), Int.cast_smul_eq_zsmul]; rfl) (ReducedFourVertexData b)
    (fun i j => alg_bound_mono (bounded_root_of_rat_num_den (b := 1) (by rw [one_apply]; split_ifs <;> simp) (by rw [one_apply]; split_ifs <;> simp))
      (by omega)) (scaleChain D R b s l q hBound66 q0)
  refine ⟨_, _, 𝒜, le_trans ?_ ((hIndicatorF inducedMap s.1 9).trans l), h⟩
  have d : (killingMatrix2 D.L ℤ).det.natAbs ≤ D.n.factorial * (R ^ 4) ^ D.n := by
    have := det_le (A := killingMatrix2 D.L ℤ) (abv := .abs) (x := R ^ 4) fun i j => by
      have := scaledBoxBudget s.2.1 i j
      simp only [killingMatrix2, of_apply, AbsoluteValue.abs_apply, Int.cast_id] at this ⊢
      exact_mod_cast this
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have t : ∀ k, scale2 (scale2^[k] R) = scale2^[k + 1] R := fun k => (Function.iterate_succ_apply' _ _ _).symm
  have m : ∀ k {a b}, a ≤ scale2^[k] R → b ≤ scale2^[k] R → a * b ≤ scale2^[k + 1] R := fun k _ _ a b => (val_prod_le_add a b).trans_eq (t k)
  have p : ∀ k {a b}, a ≤ scale2^[k] R → b ≤ R → a ^ b ≤ scale2^[k + 1] R := fun k _ _ a b =>
    (twice_pow_le (a.trans (Nat.le_add_right _ _)) ((b.trans (ground_le_iterated_scale k R)).trans (Nat.le_add_right _ _))).trans_eq (t k)
  have a := m 5 (a := 3) (le_trans (by omega) (ground_le_iterated_scale _ R)) (p 4 (b := 2) (m 3 (d.trans (m 2 ((Nat.factorial_le (s.2.1.1.trans (ground_le_iterated_scale 1 R))).trans
    ((factorial_le_tensorPow _).trans_eq (t 1))) (p 1 (p 0 le_rfl (by omega)) s.2.1.1))) (hBound66.trans (ground_le_iterated_scale _ R))) (by omega))
  have a' := p 7 (p 6 a s.2.1.1) s.2.1.1
  replace a := a.trans (iterated_scale_mono (l := 8) (by omega) R)
  exact (add_le_add a a').trans (le_trans (by nlinarith) ((square_le_bound (scale2^[8] R)).trans_eq (t 8)))

end PureShimuraBounds2.Z.GenericValueBounds
