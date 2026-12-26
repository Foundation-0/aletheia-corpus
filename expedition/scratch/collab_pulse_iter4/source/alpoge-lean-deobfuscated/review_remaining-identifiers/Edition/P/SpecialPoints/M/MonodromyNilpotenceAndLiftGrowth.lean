/- Reading edition
Uses congruence divisibility and growth estimates to prove triple vanishing of monodromy
differences, construct bounded rational logarithms, and bound analytic lift growth.
-/

import P.SpecialPoints.P.PeriodDomainHeightComparisonStatements
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.P.PeriodDomainEquivalence
import P.Siegel.L.LaplacianAndUpperHalfPlaneSchwarzPick

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.UniformResiduesBelowDepth
open PureShimura2 PureShimura2.Datum2 PureShimura2.FinitenessEstimates.encodedChartWitness Matrix Complex Filter Topology Metric Asymptotics
open PureShimuraBounds2.K (Sc levelPowerOperator le_affineLineGrading_of_le hFrame7 le_ack_six_of_scale_bound double_ack_level_le_ack_six)
open PureShimura2.L (hgZero2 harm)
open PureShimura2.N (isAutomorphismMatrix)
open Siegel2.AnalyticUniformization (upperHalf SchwarzPickUpperHalfPlane)
variable {n : ℕ}

theorem exists_scaled_trace_projection {γ : SquareMatrix n ℤ} (h : sameValueAt 3 γ 1) (k : ℕ) : ∃ W : SquareMatrix n ℤ, W.det ≠ 0 ∧ γ ^ 3 ^ k - 1 = (3 : ℤ) ^ k • (W * (γ - 1)) := by
  choose A hA using h
  have e : γ - 1 = (3 : ℤ) • Matrix.of A := Matrix.ext hA
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨W, w, f⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c, c = (3 : ℤ) ^ k • (W * Matrix.of A) := ⟨_, rfl⟩
    have f' : γ ^ 3 ^ k = 1 + (3 : ℤ) • c := by rw [← sub_eq_iff_eq_add', f, e, hc, mul_smul_comm, smul_comm]
    refine ⟨(1 + (3 : ℤ) • (c + c * c)) * W, ?_, ?_⟩
    · rw [det_mul, det_one_add_smul]
      exact mul_ne_zero (by omega) w
    · rw [pow_succ 3 k, pow_mul, pow_succ' (3 : ℤ) k, mul_smul, mul_assoc, ← mul_smul_comm ((3 : ℤ) ^ k), ← f, f']
      simp only [pow_succ, pow_zero, one_mul, add_sub_cancel_left, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_one,
        mul_assoc]
      module
theorem fixed_of_three_pow_fixed {γ M : SquareMatrix n ℤ} (h : sameValueAt 3 γ 1) {k : ℕ} (e : (γ ^ 3 ^ k - 1) * M = 0) : (γ - 1) * M = 0 := by
  obtain ⟨W, w, f⟩ := exists_scaled_trace_projection h k
  rw [f, smul_mul_assoc, mul_assoc] at e
  have := congrArg (W.adjugate * ·) ((smul_eq_zero.1 e).resolve_left (by positivity))
  beta_reduce at this
  rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, mul_zero] at this
  exact (smul_eq_zero.1 this).resolve_left w
def EntrywiseBigONinePow (f : ℕ → SquareMatrix n ℤ) : Prop := ∀ i j, (fun k => (f k i j : ℝ)) =O[atTop] fun k => (9 : ℝ) ^ k
theorem EntrywiseBigONinePow.sub2 {f g : ℕ → SquareMatrix n ℤ} (h : EntrywiseBigONinePow f) (h' : EntrywiseBigONinePow g) : EntrywiseBigONinePow fun k => f k - g k := fun i j =>
  ((h i j).sub (h' i j)).congr_left fun _ => (Int.cast_sub _ _).symm
theorem ResidueVector {P : SquareMatrix n ℤ → Prop} (q : ∀ a, P a → sameValueAt 3 a 1 ∧ EntrywiseBigONinePow fun k => a ^ 3 ^ k) (o : P 1) (m : ∀ {a b}, P a → P b → P (a * b))
    {a b c : SquareMatrix n ℤ} (ha : P a) (hb : P b) (hc : P c) (exists_fourth_roots : Commute a b) (ac : Commute a c) (quarterMin : Commute b c) :
    (c - 1) * ((b - 1) * (a - 1)) = 0 := by
  have h := (((q _ (m (m ha hb) hc)).2.sub2 (q _ (m ha hb)).2).sub2 ((q _ (m ha hc)).2.sub2 (q _ ha).2)).sub2
    (((q _ (m hb hc)).2.sub2 (q _ hb).2).sub2 ((q _ hc).2.sub2 (q _ o).2))
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => ((h i j).trans_isLittleO
    (isLittleO_pow_pow_of_lt_left (r₂ := 27) (by norm_num) (by norm_num))).bound one_half_pos).exists
  have e0 : (a * b * c) ^ 3 ^ k - (a * b) ^ 3 ^ k - ((a * c) ^ 3 ^ k - a ^ 3 ^ k) - ((b * c) ^ 3 ^ k - b ^ 3 ^ k - (c ^ 3 ^ k - 1 ^ 3 ^ k)) =
      (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) := by
    rw [(ac.mul_left quarterMin).mul_pow, exists_fourth_roots.mul_pow, ac.mul_pow, quarterMin.mul_pow, one_pow]
    simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc]
    abel
  obtain ⟨E, e1⟩ : ∃ E, (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) = (27 : ℤ) ^ k • E := by
    obtain ⟨_, -, f1⟩ := exists_scaled_trace_projection (q _ ha).1 k
    obtain ⟨_, -, f2⟩ := exists_scaled_trace_projection (q _ hb).1 k
    obtain ⟨_, -, hCombined3⟩ := exists_scaled_trace_projection (q _ hc).1 k
    rw [f1, f2, hCombined3, smul_mul_smul_comm, smul_mul_smul_comm, ← mul_pow, ← mul_pow]
    exact ⟨_, rfl⟩
  obtain rfl : E = 0 := Matrix.ext fun i j => by_contra fun z => by
    have l := hk i j
    have p : (0 : ℝ) < 27 ^ k := by positivity
    have u : (1 : ℝ) ≤ |(E i j : ℝ)| := by exact_mod_cast Int.one_le_abs z
    beta_reduce at l
    rw [e0, e1, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, norm_mul, Real.norm_of_nonneg p.le,
      Real.norm_eq_abs] at l
    nlinarith
  have cm : ∀ {x y : SquareMatrix n ℤ}, Commute x y → Commute (x - 1) (y ^ 3 ^ k - 1) := fun h =>
    ((h.pow_right _).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have e2 := fixed_of_three_pow_fixed (q _ ha).1 (e1.trans (smul_zero _))
  rw [(cm exists_fourth_roots).left_comm] at e2
  have e3 := fixed_of_three_pow_fixed (q _ hb).1 e2
  rw [(cm ac).eq, (cm quarterMin).left_comm] at e3
  exact fixed_of_three_pow_fixed (q _ hc).1 e3

theorem size2 {L : LieLattice2 n} {y : Vec2 n ℝ} (h : y ∈ periodPoints2 L) {U : SquareMatrix n ℚ} (a : harm L (1 + U)) (z : U * (U * U) = 0) :
    ∃ N, U - (2 : ℚ)⁻¹ • (U * U) = ad L ℚ N := PureShimura2.L.exists_ad_of_derivation h fun x => by
  have st : ∀ s t : ℚ, harm L (1 + s • U + t • (U * U)) → harm L (1 + (s + 1) • U + (t + s) • (U * U)) := fun s t b => by
    convert a.mul b using 1
    simp only [mul_add, add_mul, mul_smul_comm, one_mul, mul_one, z]
    module
  have h1 : harm L (1 + (1 : ℚ) • U + (0 : ℚ) • (U * U)) := by rwa [one_smul, zero_smul, add_zero]
  have e1 := h1 x
  have e2 := st _ _ h1 x
  have e3 := st _ _ (st _ _ h1) x
  have hIter := st _ _ (st _ _ (st _ _ h1)) x
  generalize U * U = W at e1 e2 e3 hIter ⊢
  simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, PureShimura2.L.ad_add, PureShimura2.L.ad_sub, PureShimura2.L.ad_smul, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at e1 e2 e3 hIter ⊢
  linear_combination (norm := module) (-4 : ℚ) • e1 + (3 : ℚ) • e2 - (4 / 3 : ℚ) • e3 + (1 / 4 : ℚ) • hIter

variable {D : Datum2}
theorem har (hLower8 : SchwarzPickUpperHalfPlane) {β : ℂ → Vec2 D.n ℝ} (m : Set.MapsTo β upperHalf D.X) (a : DifferentiableOn ℂ (fun u => D.co D.y₀ (β u)) upperHalf) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ upperHalf, ‖β u + D.y₀‖ ≤ C * Siegel2.AnalyticUniformization.ackermannBound2 u := by
  obtain ⟨b, hb⟩ : ∃ b : ℂ → Vec2 D.n ℝ, ∀ u, b u = fun i => (D.co D.y₀ (β u) i).re := ⟨_, fun _ => rfl⟩
  have h : ∀ u ∈ upperHalf, b u ∈ L.shiftedVertexProduct D.L D.y₀ ∧ (1 - ad D.L ℝ (b u)) *ᵥ (β u + D.y₀) = (2 : ℝ) • D.y₀ := fun u hu => by
    obtain ⟨c, hc, e⟩ := (L.hermitianDomain_complexModel_eq_image D.mem).1.subset (m hu)
    have : b u = c := by rw [hb, ← e, L.coord_cayley_eq_residue D.mem hc]; exact L.residue_re_eq _ _
    rw [this, mulVec_add, (L.cayley_eq_iff hc).1 e.symm, ← add_mulVec, add_add_sub_cancel, add_mulVec, one_mulVec, two_smul]
    exact ⟨hc, rfl⟩
  obtain ⟨s, s0, hs⟩ := FunctionalTranscendence.BoundedDomainChart.exists_pos_quadratic_lower (h I (by simp : 0 < I.im)).1.2
  refine ⟨2 * (D.n * ‖L.extendModuli D.L D.y₀ *ᵥ D.y₀‖) / s, by positivity, fun u hu => ?_⟩
  have u0 : 0 < u.im := hu
  have hPos : 0 < Siegel2.AnalyticUniformization.ackermannBound2 u := div_pos (pow_pos (norm_pos_iff.2 fun e => by
    have := congrArg im e
    rw [add_im, I_im, zero_im] at this
    linarith) 2) u0
  have e := (h u hu).2
  generalize β u + D.y₀ = v at e ⊢
  by_cases z : v = 0
  · rw [z, norm_zero]; positivity
  have im : ∀ w, (I * (((v ⬝ᵥ L.extendModuli D.L D.y₀ *ᵥ v : ℝ) : ℂ) + ∑ i, (((v ᵥ* (L.extendModuli D.L D.y₀ * ad D.L ℝ v)) i : ℝ) : ℂ) * D.co D.y₀ (β w) i)).im =
      v ⬝ᵥ (L.extendModuli D.L D.y₀ * (1 - ad D.L ℝ (b w))) *ᵥ v := fun w => by
    rw [mul_sub, mul_one, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, L.ad_mul_vec_antisymm, mulVec_neg, dotProduct_neg, sub_neg_eq_add,
      mulVec_mulVec, dotProduct_mulVec v (_ * _), hb, I_mul_im, add_re, ofReal_re, re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => re_ofReal_mul _ _)
  have k := (hLower8 _ (((DifferentiableOn.fun_sum fun i _ => (differentiableOn_pi.1 a i).const_mul _).const_add _).const_mul I)
    (fun w hw => ((h w hw).1.2.dotProduct_mulVec_pos z).trans_eq (im w).symm) u hu).1
  rw [im, im, div_le_iff₀ hPos, ← mulVec_mulVec v _ (1 - ad D.L ℝ (b u)), e, mulVec_smul, dotProduct_smul, smul_eq_mul] at k
  have d := (le_abs_self _).trans (abs_dotProduct_le_card_mul2 (norm_le_pi_norm v) (norm_le_pi_norm (L.extendModuli D.L D.y₀ *ᵥ D.y₀)))
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 z)
  nlinarith [(hs v).trans k, mul_le_mul_of_nonneg_right d hPos.le]

section
variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {s : Sc} {i j : ℕ} {x x' : K} {P P' : SquareMatrix n K}
def ExpansionTermIndex (s : Sc) (j : ℕ) (x : K) : Prop := |x| ≤ (s.affineLineGrading j : K)
def mulSpec (s : Sc) (j : ℕ) (P : SquareMatrix n K) : Prop := ∀ p q, ExpansionTermIndex s j (P p q)
theorem ExpansionTermIndex.of_dist_le2 (m : ℕ) [levelPowerOperator s m i] (h : |x| ≤ m) (l : i ≤ j := by first | decide | omega) : ExpansionTermIndex s j x := h.trans (Nat.cast_le.2 (le_affineLineGrading_of_le s m j l))
theorem ExpansionTermIndex.up (h : ExpansionTermIndex s i x) (l : i ≤ j := by omega) : ExpansionTermIndex s j x := .of_dist_le2 (s.affineLineGrading i) h l
theorem mulSpec.up (h : mulSpec s i P) (l : i ≤ j := by omega) : mulSpec s j P := fun p q => (h p q).up l
theorem ExpansionTermIndex.mul (h : ExpansionTermIndex s j x) (h' : ExpansionTermIndex s j x') : ExpansionTermIndex s (j + 1) (x * x') := .of_dist_le2 (s.affineLineGrading j * s.affineLineGrading j) (by
  rw [abs_mul, Nat.cast_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _))
theorem ExpansionTermIndex.add (h : ExpansionTermIndex s j x) (h' : ExpansionTermIndex s j x') : ExpansionTermIndex s (j + 1) (x + x') := .of_dist_le2 (s.affineLineGrading j + s.affineLineGrading j) (by
  rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add h h'))
theorem ExpansionTermIndex.neg2 (h : ExpansionTermIndex s j x) : ExpansionTermIndex s j (-x) := (abs_neg x).trans_le h
theorem ExpansionTermIndex.sub2 (h : ExpansionTermIndex s j x) (h' : ExpansionTermIndex s j x') : ExpansionTermIndex s (j + 1) (x - x') := sub_eq_add_neg x x' ▸ h.add h'.neg2
theorem ExpansionTermIndex.splitting_map {z : ℤ} (h : ExpansionTermIndex s j z) : ExpansionTermIndex s j (z : K) := by unfold ExpansionTermIndex at *; exact_mod_cast h
theorem mulSpec.one2 : mulSpec s j (1 : SquareMatrix n K) := fun p q => .of_dist_le2 1 (by rw [one_apply]; split_ifs <;> simp)
theorem ExpansionTermIndex.bound_of_expansion_term_index {R : ℕ} {b : ScaleAtLeast65536 R} (h : ExpansionTermIndex (hFrame7 b) j x) (l : j ≤ 9999 := by omega) : |x| ≤ A 1 R := le_trans h (Nat.cast_le.2 (double_ack_level_le_ack_six b j l))
variable [levelPowerOperator s n 0]
theorem ExpansionTermIndex.sum2 {f : Fin n → K} (h : ∀ k, ExpansionTermIndex s j (f k)) : ExpansionTermIndex s (j + 1) (∑ k, f k) := .of_dist_le2 (n * s.affineLineGrading j)
  ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h k).trans_eq (by simp)))
theorem ExpansionTermIndex.ofReal_dotProduct {u v : Fin n → K} (h : ∀ k, ExpansionTermIndex s j (u k)) (h' : ∀ k, ExpansionTermIndex s j (v k)) : ExpansionTermIndex s (j + 2) (u ⬝ᵥ v) := .sum2 fun k => (h k).mul (h' k)
theorem mulSpec.mul (h : mulSpec s j P) (h' : mulSpec s j P') : mulSpec s (j + 2) (P * P') := fun p q => ExpansionTermIndex.ofReal_dotProduct (h p) fun k => h' k q
theorem mulSpec.det (h : mulSpec s j P) : ExpansionTermIndex s (j + 2) P.det := .of_dist_le2 (n.factorial * s.affineLineGrading j ^ n)
  ((Matrix.det_le (abv := AbsoluteValue.abs) h).trans_eq (by simp))
theorem mulSpec.adjoin_eq_ev (h : mulSpec s j P) : mulSpec s (j + 2) P.adjugate := fun p q => adjugate_apply P p q ▸ mulSpec.det fun k l => by
  rw [updateRow_apply]
  split_ifs
  exacts [.of_dist_le2 1 (by rw [Pi.single_apply]; split_ifs <;> simp), h k l]
end
theorem coord_sq_le_inv_diag_mul_quad {P : SquareMatrix n ℝ} (h : P.PosDef) (x : Vec2 n ℝ) (i : Fin n) : x i ^ 2 ≤ P⁻¹ i i * (x ⬝ᵥ P *ᵥ x) := by
  have e : P *ᵥ P⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (P⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ P *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Pᵀ = P from h.1, e, single_one_dotProduct]
  rw [show P⁻¹ i i = (P⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize P⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ P *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    linarith
  rw [discrim] at this
  linarith
theorem killing_det_ne_zero2 : (killingMatrix2 D.L ℤ).det ≠ 0 := Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.killing_det_ne_zero (R := ℝ) D.mem))
section
variable {s : Sc} [levelPowerOperator s D.n 0] (hc : ∀ i, mulSpec s 0 (D.L.c i)) {y y' : Vec2 D.n ℝ}
include hc
theorem hCompat9 : mulSpec s 3 (killingMatrix2 D.L ℤ) := fun p q => ExpansionTermIndex.sum2 fun k => (hc p).mul (hc q) k k
theorem metric_and_inverse_scale_bounds (m : y ∈ periodPoints2 D.L) (q : ‖y‖ ≤ s.affineLineGrading 0) : mulSpec s 8 (D.twistedKillingForm y) ∧ mulSpec s 8 (D.twistedKillingForm y)⁻¹ := by
  have hKillingBound : mulSpec s 3 (killingMatrix2 D.L ℝ) := fun p q => (hCompat9 hc p q).splitting_map
  have d : ExpansionTermIndex s 5 (killingMatrix2 D.L ℝ).det⁻¹ := .of_dist_le2 1 (by
    rw [abs_inv, Nat.cast_one, ← show ((killingMatrix2 D.L ℤ).det : ℝ) = (killingMatrix2 D.L ℝ).det from Int.cast_det _]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs killing_det_ne_zero2))
  have hKillingInvBound : mulSpec s 6 (killingMatrix2 D.L ℝ)⁻¹ := fun p q => by rw [Matrix.inv_def, Ring.inverse_eq_inv]; exact d.mul (hKillingBound.adjoin_eq_ev p q)
  have a : mulSpec s 2 (ad D.L ℝ y) := fun p r => by
    rw [ad, Matrix.sum_apply]; exact ExpansionTermIndex.sum2 fun k => ExpansionTermIndex.mul ((norm_le_pi_norm y k).trans q) (hc k p r).splitting_map
  have t : mulSpec s 6 (L.twistMatrix D.L y) := fun p q => by
    rw [L.twistMatrix, sq]; exact (mulSpec.one2 p q).add ((ExpansionTermIndex.of_dist_le2 (x := (2 : ℝ)) 2 (by norm_num)).mul (a.mul a p q))
  have e : (D.twistedKillingForm y)⁻¹ = -(L.twistMatrix D.L y * (killingMatrix2 D.L ℝ)⁻¹) := inv_eq_right_inv (by
    change -(killingMatrix2 D.L ℝ * L.twistMatrix D.L y) * _ = 1
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (L.twistMatrix D.L y), L.involution_mul_self m.1, one_mul, mul_nonsing_inv _ (L.killing_det_ne_zero D.mem).isUnit])
  exact ⟨fun p q => (hKillingBound.up.mul t p q).neg2, e ▸ fun p q => (t.mul hKillingInvBound p q).neg2⟩
theorem budget (m : y ∈ D.X) (m' : y' ∈ D.X) (q : ‖y‖ ≤ s.affineLineGrading 0) {κ : ℝ} (k : 1 ≤ κ) (e : H.Eqv D κ y y') : ‖y'‖ ≤ s.affineLineGrading 12 * κ ∧
    ∀ a, isAutomorphismMatrix D a → a *ᵥ y = y' → ∀ p r, |a p r| ≤ s.affineLineGrading 12 * κ ∧ |a⁻¹ p r| ≤ s.affineLineGrading 12 * κ := by
  obtain ⟨scale, hScale⟩ := metric_and_inverse_scale_bounds hc (L.mem_periods_of_mem_domain m) q
  have hSlotNonneg : (0 : ℝ) ≤ s.affineLineGrading 12 := Nat.cast_nonneg _
  have lo : ∀ x w, x ⬝ᵥ D.twistedKillingForm y *ᵥ x ≤ κ * w → ExpansionTermIndex s 12 w → ∀ i, |x i| ≤ s.affineLineGrading 12 * κ := fun x w h b i =>
    abs_le_of_sq_le_sq ((coord_sq_le_inv_diag_mul_quad (posDef_succ_smul_sub_of_form_le m) x i).trans ((mul_le_mul ((le_abs_self _).trans ((hScale i i).up (j := 12))) (h.trans (mul_le_mul
      (le_self_pow₀ k two_ne_zero) ((le_abs_self _).trans b) (nonneg_of_mul_nonneg_right ((twistedKillingForm_nonneg m x).trans h) (by linarith))
        (by positivity))) (twistedKillingForm_nonneg m x) hSlotNonneg).trans_eq (by ring))) (by positivity)
  have qq : ∀ y ∈ D.X, y ⬝ᵥ D.twistedKillingForm y *ᵥ y = D.y₀ ⬝ᵥ D.twistedKillingForm D.y₀ *ᵥ D.y₀ := fun y m => by
    obtain ⟨b, hb, rfl⟩ := translateWitt m
    rw [twistedKillingForm_action_invariant hb.1, (inv_mulVec_mulVec_cancel hb.1 _).1]
  have hy : ∀ k, ExpansionTermIndex s 0 (y k) := fun k => (norm_le_pi_norm y k).trans q
  have hDiagBound : ∀ r, ExpansionTermIndex s 12 (Pi.single r 1 ⬝ᵥ D.twistedKillingForm y *ᵥ Pi.single r 1) := fun r => by
    rw [mulVec_single_one, single_one_dotProduct]; exact (scale r r).up
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 (lo y' _ (e y').2 ?_), fun a h f p r => ⟨?_, ?_⟩⟩
  · rw [qq y' m', ← qq y m]
    exact ExpansionTermIndex.ofReal_dotProduct (fun k => (hy k).up) fun k => ExpansionTermIndex.ofReal_dotProduct (scale k) fun k => (hy k).up
  · have := lo (a *ᵥ Pi.single r 1) _ (e _).2 (by rw [← f, twistedKillingForm_action_invariant h, (inv_mulVec_mulVec_cancel h _).1]; exact hDiagBound r) p
    rwa [mulVec_single_one] at this
  · have := lo (a⁻¹ *ᵥ Pi.single r 1) _ (by rw [← twistedKillingForm_action_invariant h, f]; exact (e _).1) (hDiagBound r) p
    rwa [mulVec_single_one] at this
end

variable {M R a : ℕ} {y : V a → Vec2 D.n ℝ} {T : Fin a → IntGL D.n} {z : V a}
theorem equiv_diagonal_imaginary_of_norm_bound (g : ActionDatum D R) (p : PeriodicAnalyticData M y T) {t : ℝ} (hz : z ∈ shiftedUpperHalfSpace (3 / 4) a) (l : 4 * ‖z‖ ^ 2 ≤ t) :
    H.Eqv D ((8 * (t + 1)) ^ R) (y fun _ => t * I) (y z) := by
  have t0 : 0 ≤ t := le_trans (by positivity) l
  have t1 : 0 < t + 7 / 8 := by positivity
  have mt : Set.MapsTo (fun u : ℂ => (fun _ => t * I : V a) + u • (z - fun _ => t * I)) (ball 0 ((t + 1) / (t + 7 / 8))) (shiftedUpperHalfSpace 1 a) :=
    fun u hu j => by
      have h1 : ‖z j - t * I‖ ≤ t + 7 / 8 := abs_le_of_sq_le_sq' (by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) 2
        have h2 := hz j
        rw [Complex.sq_norm, normSq_apply] at this ⊢
        simp only [sub_re, sub_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero, sub_zero]
        nlinarith) t1.le |>.2
      have h2 := (abs_le.1 ((abs_im_le_norm (u * (z j - t * I))).trans ((norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg u))))).1
      rw [mem_ball_zero_iff, lt_div_iff₀ t1] at hu
      change -1 < ((t : ℂ) * I + u * (z j - t * I)).im
      rw [add_im, mul_I_im, ofReal_re]
      linarith
  have := g.exists_scalar_of_commute _ 0 _ (p.2.1.comp mt) (p.2.2.1.comp (fun u _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)) mt) 1 (by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ t1]; linarith)
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, norm_one] at this
  rwa [div_sub_one t1.ne', div_div_div_cancel_right₀ t1.ne', show (t + 1) / (t + 1 - (t + 7 / 8)) = 8 * (t + 1) by ring] at this
theorem three_quarters_half_space_subset_one : shiftedUpperHalfSpace (3 / 4) a ⊆ shiftedUpperHalfSpace 1 a := fun _ h j => lt_trans (by norm_num) (h j)
theorem zero_mem_three_quarter_domain : (0 : V a) ∈ shiftedUpperHalfSpace (3 / 4) a := fun _ => (by norm_num : -(3 / 4 : ℝ) < 0)
theorem metric_comparison_from_origin (g : ActionDatum D R) (p : PeriodicAnalyticData M y T) (hz : z ∈ shiftedUpperHalfSpace (3 / 4) a) : H.Eqv D (32 ^ (2 * R) * (1 + ‖z‖) ^ (4 * R)) (y 0) (y z) := by
  have := norm_nonneg z
  refine eqv_of_le (p.2.1 (three_quarters_half_space_subset_one zero_mem_three_quarter_domain)) (p.2.1 (three_quarters_half_space_subset_one hz)) ?_ (eqv_trans2 (by positivity) (by positivity)
    (eqv_symm2 (equiv_diagonal_imaginary_of_norm_bound g p zero_mem_three_quarter_domain (by rw [norm_zero]; nlinarith))) (equiv_diagonal_imaginary_of_norm_bound g p hz le_rfl))
  rw [← pow_add, ← two_mul R, show 4 * R = 2 * (2 * R) by ring, pow_mul (1 + ‖z‖), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem quadratic_limit_of_bounded_defect (p : PeriodicAnalyticData M y T) {γ : IntGL D.n} (l : γ ∈ D.level2 3) {m : V a} (r : ∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re)
    (e : ∀ z ∈ shiftedUpperHalfSpace 1 a, y (z + m) = act2 γ (y z)) : EntrywiseBigONinePow fun k => γ.1 ^ 3 ^ k := fun i j => by
  have mt : Set.MapsTo (fun u : ℂ => u • m) upperHalf (shiftedUpperHalfSpace 1 a) := fun u hu j => by
    change -1 < (u * m j).im
    rw [mul_im, (r j).1, mul_zero, zero_add]
    exact neg_one_lt_zero.trans_le (mul_nonneg (le_of_lt hu) (r j).2)
  obtain ⟨C, C0, h⟩ := har Siegel2.AnalyticUniformization.schwarz_pick_upper_half_plane_proof (β := fun u => y (u • m)) (p.2.1.comp mt) (p.2.2.1.differentiableOn.comp (by fun_prop) mt)
  obtain ⟨K, K0, hK⟩ := partitionEntropy D
  have hc : ∀ k : ℕ, I + k ∈ upperHalf := fun k => (by simp : 0 < (I + k).im)
  have f : ∀ k : ℕ, hgZero2 ℝ (γ ^ k) *ᵥ y ((I + (0 : ℕ)) • m) = y ((I + k) • m) := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact arithmeticAction_one_apply _
    | succ k ih => rw [Nat.cast_succ k, ← add_assoc, add_smul _ (1 : ℂ), one_smul, e ((I + k) • m) (mt (hc k)), ← ih, pow_succ']; exact arithmeticAction_mul_apply _ _ _
  refine .of_bound (K * ((1 + ‖D.y₀‖ + C * 9) * (1 + ‖y ((I + (0 : ℕ)) • m)‖))) (.of_forall fun k => ?_)
  have h1 := hK _ (isAutomorphism_of_mem_congruence (pow_mem l (3 ^ k))).1 (y ((I + (0 : ℕ)) • m)) (p.2.1 (mt (hc 0))) i j
  have hOneLeThreePow : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have hOneLeNinePow : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
  have h2 : Siegel2.AnalyticUniformization.ackermannBound2 (I + (3 ^ k : ℕ)) ≤ 9 * 9 ^ k := by
    have : ‖I + ((3 ^ k : ℕ) : ℂ) + I‖ ≤ _ := norm_add₃_le
    rw [norm_I, norm_natCast, show ((3 ^ k : ℕ) : ℝ) = 3 ^ k by simp] at this
    rw [Siegel2.AnalyticUniformization.ackermannBound2, add_im, I_im, natCast_im, add_zero, div_one, show (9 : ℝ) ^ k = 3 ^ k * 3 ^ k by rw [← mul_pow]; norm_num]
    exact (pow_le_pow_left₀ (norm_nonneg _) (this.trans (by linarith : _ ≤ (3 : ℝ) * 3 ^ k)) 2).trans_eq (by ring)
  have h3 : ‖y ((I + (3 ^ k : ℕ)) • m)‖ ≤ C * (9 * 9 ^ k) + ‖D.y₀‖ :=
    (norm_le_add_norm_add _ D.y₀).trans (add_le_add ((h _ (hc (3 ^ k))).trans (mul_le_mul_of_nonneg_left h2 C0)) le_rfl)
  rw [f] at h1
  rw [Real.norm_of_nonneg (zero_le_one.trans hOneLeNinePow), mul_assoc, mul_right_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    nlinarith [mul_le_mul_of_nonneg_left hOneLeNinePow (norm_nonneg D.y₀)]) (by positivity)) K0)

theorem signMatrix (j l : Fin a) : ((Pi.single j 1 : V a) l).im = 0 ∧ 0 ≤ ((Pi.single j 1 : V a) l).re := by
  rw [Pi.single_apply]; split_ifs <;> simp
theorem hLeU (p : PeriodicAnalyticData M y T) (hEstimate13 : ∀ j, T j ∈ D.level2 3) (i j k : Fin a) : ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0 := by
  have hWitness := fun j => (⟨T j, hEstimate13 j, rfl, _, signMatrix j, (p.2.2.2 j).2.2⟩ : ∃ γ ∈ D.level2 3, γ.1 = (T j).1 ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ shiftedUpperHalfSpace 1 a, y (z + m) = act2 γ (y z))
  have cm : ∀ i j, Commute (T i).1 (T j).1 := fun i j => ((p.2.2.2 i).2.1 j).units_val
  refine ResidueVector (P := fun A => ∃ γ ∈ D.level2 3, γ.1 = A ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ shiftedUpperHalfSpace 1 a, y (z + m) = act2 γ (y z)) ?_
    ⟨1, one_mem _, rfl, 0, fun _ => ⟨rfl, le_rfl⟩, fun z _ => by rw [add_zero, arithmeticAction_one_apply]⟩ ?_ (hWitness i) (hWitness j) (hWitness k) (cm i j) (cm i k) (cm j k)
  · rintro _ ⟨γ, l, rfl, m, r, e⟩
    exact ⟨(((L.canonical_heights_holds3 D 3).1 γ).1 l).2, quadratic_limit_of_bounded_defect p l r e⟩
  · rintro _ _ ⟨γ, l, rfl, m, r, e⟩ ⟨γ', l', rfl, m', r', e'⟩
    refine ⟨γ * γ', mul_mem l l', rfl, m' + m, fun j => ⟨by rw [Pi.add_apply, add_im, (r j).1, (r' j).1, add_zero],
      add_nonneg (r' j).2 (r j).2⟩, fun z h => ?_⟩
    rw [← add_assoc, e (z + m') fun j => by rw [Pi.add_apply, add_im, (r' j).1, add_zero]; exact h j, e' z h, arithmeticAction_mul_apply]
theorem exists_bounded_nilpotent_family (b : ScaleAtLeast65536 R) [levelPowerOperator (hFrame7 b) D.n 0] (hc : ∀ i, mulSpec (hFrame7 b) 0 (D.L.c i)) (haLeR : a ≤ R) (idealUnit : ∀ j, IsAut2 D.L D.y₀ (T j))
    (cm : ∀ i j, Commute (T i).1 (T j).1) (weightedTracePairing : ∀ j, mulSpec (hFrame7 b) 13 (T j).1)
    (h : ∀ i j k, ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0) :
    ∃ N, BoundedNilpotentFamily (A 1 R) N ∧ ∀ j, EntrywiseAnalyticAt.domainActionMatrix D (T j) = D.e2 (permutationTags (countable_algebraicClosure_rat (N j))) := by
  obtain ⟨U, hU⟩ : ∃ U : Fin a → SquareMatrix D.n ℚ, ∀ j, (Int.castRingHom ℚ).mapMatrix ((T j).1 - 1) = U j := ⟨_, fun _ => rfl⟩
  have hTripleZero : ∀ i j k, U k * (U j * U i) = 0 := fun i j k => by rw [← hU, ← hU, ← hU, ← map_mul, ← map_mul, h, map_zero]
  clear h
  have e1 : ∀ j, 1 + U j = hgZero2 ℚ (T j) := fun j => by rw [← hU, map_sub, map_one, add_sub_cancel]; rfl
  choose N hN using fun j => size2 D.mem (U := U j) (by rw [e1]; exact L.cast_matrix_intertwines_ad (idealUnit j)) (hTripleZero j j j)
  refine ⟨N, ⟨haLeR.trans (le_ack_six_of_scale_bound b R), fun j i => ?_, fun i j k => ⟨L.eq_zero_of_ad_eq_zero D.mem ?_, ?_⟩⟩, fun j => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = (T j).1 - 1 := ⟨_, rfl⟩
    have bu : mulSpec (hFrame7 b) 14 u := by rw [hu]; exact fun i k => (weightedTracePairing j i k).sub2 (mulSpec.one2 i k)
    have hIdempBound : mulSpec (hFrame7 b) 17 (u + u - u * u) := fun i k => ((bu i k).add (bu i k)).up.sub2 (bu.mul bu i k)
    have f1 : killingMatrix2 D.L ℚ *ᵥ (N j + N j) = Int.castRingHom ℚ ∘ fun i => (D.L.c i * (u + u - u * u)).trace := funext fun i => by
      rw [← single_one_dotProduct i (killingMatrix2 D.L ℚ *ᵥ (N j + N j)), L.killing_eq_trace_ad_mul, show ad D.L ℚ (Pi.single i 1) =
        (Int.castRingHom ℚ).mapMatrix (D.L.c i) by simp [ad, Pi.single_apply], show ad D.L ℚ (N j + N j) =
          (Int.castRingHom ℚ).mapMatrix (u + u - u * u) by rw [L.ad_add, ← hN, map_sub, map_add, map_mul, hu, hU]; module, ← map_mul]
      exact (Int.cast_sum Finset.univ fun k => (D.L.c i * (u + u - u * u)) k k).symm
    have f2 : (killingMatrix2 D.L ℤ).adjugate.map (Int.castRingHom ℚ) * killingMatrix2 D.L ℚ = ((killingMatrix2 D.L ℤ).det : ℚ) • (1 : SquareMatrix D.n ℚ) := by
      rw [show (killingMatrix2 D.L ℤ).adjugate.map (Int.castRingHom ℚ) = (killingMatrix2 D.L ℚ).adjugate from (Int.castRingHom ℚ).map_adjugate (killingMatrix2 D.L ℤ),
        adjugate_mul, show ((killingMatrix2 D.L ℤ).det : ℚ) = (killingMatrix2 D.L ℚ).det from Int.cast_det _]
    have hCombined3 := (Int.castRingHom ℚ).map_mulVec (killingMatrix2 D.L ℤ).adjugate (fun i => (D.L.c i * (u + u - u * u)).trace) i
    rw [← f1, mulVec_mulVec, f2, smul_mulVec, one_mulVec, eq_intCast, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hCombined3
    refine K.RealAlgebraicTransfer.bounded_root_of_linear_relation (add_self_eq_zero.not.2 (killing_det_ne_zero2 (D := D))) ((hCompat9 hc).det.add (hCompat9 hc).det).bound_of_expansion_term_index (ExpansionTermIndex.ofReal_dotProduct (j := 20)
      ((hCompat9 hc).adjoin_eq_ev.up (by omega) i) fun l => ExpansionTermIndex.sum2 fun k => (hc l).up.mul hIdempBound k k).neg2.bound_of_expansion_term_index ?_
    rw [Int.cast_neg, Int.cast_add, add_neg_eq_zero]
    exact Eq.trans (by rw [of_apply]; ring) hCombined3.symm
  · have c : Commute (U i) (U j) := by
      rw [← hU, ← hU]; exact (((cm i j).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)).map _
    have c1 := c.sub_right ((c.mul_right c).smul_right (2 : ℚ)⁻¹)
    rw [L.ad_bracket_eq_commutator, ← hN, ← hN]
    exact sub_eq_zero.2 (c1.sub_left ((c1.mul_left c1).smul_left _)).eq
  · rw [← hN, ← hN, ← hN]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, hTripleZero, mul_zero, smul_zero, sub_zero]
  · have f : hgZero2 ℚ (T j) + hgZero2 ℚ (T j) = 1 + 1 + (ad D.L ℚ (N j) + ad D.L ℚ (N j)) + ad D.L ℚ (N j) * ad D.L ℚ (N j) := by
      rw [← e1, ← hN]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, hTripleZero, mul_zero, smul_zero, sub_zero]
      module
    have := congrArg (Rat.castHom ℂ).mapMatrix f
    simp only [map_add, map_mul, map_one] at this
    rw [Datum2.e2, sq, show EntrywiseAnalyticAt.domainActionMatrix D (T j) = (Rat.castHom ℂ).mapMatrix (hgZero2 ℚ (T j)) from Matrix.ext fun i k =>
      (Rat.cast_intCast ((T j).1 i k)).symm,
      show ad D.L ℂ (permutationTags (countable_algebraicClosure_rat (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) from Matrix.ext fun i k => by
        simp [ad, permutationTags, countable_algebraicClosure_rat, Matrix.sum_apply]]
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this

theorem wittVariables : HyperbolicityFromHeightBounds := fun D M R a y T g haLeR p q => by
  have b := g.scaleChain.1
  have : levelPowerOperator (hFrame7 b) D.n 0 := ⟨g.scaleChain.2.1⟩
  have hc : ∀ i, mulSpec (hFrame7 b) 0 (D.L.c i) := g.scaleChain.2.2
  have lv : ∀ {M γ}, γ ∈ D.level2 M ↔ IsAut2 D.L D.y₀ γ ∧ sameValueAt M γ.1 1 := (L.canonical_heights_holds3 D _).1 _
  have hEstimate13 : ∀ j, T j ∈ D.level2 3 := fun j => lv.2 ((lv.1 (p.2.2.2 j).1).imp_right fun h i k => (Int.natCast_dvd_natCast.2 p.1).trans (h i k))
  have S := fun (z : V a) (hz : z ∈ shiftedUpperHalfSpace (3 / 4) a) => budget hc (p.2.1 (three_quarters_half_space_subset_one zero_mem_three_quarter_domain)) (p.2.1 (three_quarters_half_space_subset_one hz)) q (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))) (metric_comparison_from_origin g p hz)
  have weightedTracePairing : ∀ j i k, ExpansionTermIndex (hFrame7 b) 13 ((T j).1 i k) ∧ ExpansionTermIndex (hFrame7 b) 13 ((T j)⁻¹.1 i k) := fun j i k => by
    have := (S (Pi.single j 1) fun l => (zero_mem_three_quarter_domain l).trans_eq (signMatrix j l).1.symm).2 _ (isAutomorphism_of_mem_congruence (hEstimate13 j)).1
      (((p.2.2.2 j).2.2 0 (three_quarters_half_space_subset_one zero_mem_three_quarter_domain)).symm.trans (congrArg y (zero_add _))) i k
    rw [inv_eq_right_inv (L.cast_integral_matrix_inv_products (R := ℝ) (T j)).1, Pi.norm_single, norm_one, one_add_one_eq_two] at this
    change |((T j).1 i k : ℝ)| ≤ _ ∧ |((T j)⁻¹.1 i k : ℝ)| ≤ _ at this
    clear S
    exact ⟨.of_dist_le2 ((hFrame7 b).affineLineGrading 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.1),
      .of_dist_le2 ((hFrame7 b).affineLineGrading 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.2)⟩
  obtain ⟨N, h, h'⟩ := exists_bounded_nilpotent_family b hc haLeR (fun j => (lv.1 (hEstimate13 j)).1) (fun i j => ((p.2.2.2 i).2.1 j).units_val) (fun j i k => (weightedTracePairing j i k).1) (hLeU p hEstimate13)
  refine ⟨N, h, fun j => ⟨h' j, fun i k => ⟨(weightedTracePairing j i k).1.bound_of_expansion_term_index, (weightedTracePairing j i k).2.bound_of_expansion_term_index⟩⟩, fun z hz => (S z hz).1.trans ?_⟩
  clear S
  rw [← mul_assoc]
  exact mul_le_mul (by exact_mod_cast le_ack_six_of_scale_bound b ((hFrame7 b).affineLineGrading 12 * 32 ^ (2 * R))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z))
    (le_ack_six_of_scale_bound b (4 * R))) (by positivity) (Nat.cast_nonneg _)

end PureShimuraBounds2.HeightSizeComparisons.UniformResiduesBelowDepth
