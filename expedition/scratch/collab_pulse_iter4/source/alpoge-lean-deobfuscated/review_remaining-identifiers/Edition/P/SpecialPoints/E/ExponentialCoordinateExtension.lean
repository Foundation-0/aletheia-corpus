/- Reading edition
Extends a polynomially closed analytic system by adjoining exp(2πiz), its inverse and z,
and constructs a real parametrization of the fundamental domain with tame-function
complexity bounds for counting arguments.
-/

import P.SpecialPoints.A.AnalyticChartAndGrowthStatements
import P.AdditionalResults.C.ComplexDegreeBoundClosure

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates
open MvPolynomial Complex Matrix
open scoped Real
variable {a m m' n q R R' : ℕ} {S : Set (V a)}

section
variable {f : V a → V m} {g g' : V a → ℂ}
theorem poly_expr_reindex_mono {F : V a → V m'} (ρ : Fin m → Fin m') (e : ∀ x i, F x (ρ i) = f x i) (hR : R ≤ R') (h : Place2 R S f g) : Place2 R' S F g := by
  obtain ⟨P, h1, h2⟩ := h
  exact ⟨rename ρ P, ((totalDegree_rename_le ρ P).trans h1).trans hR, fun x hx => by
    rw [h2 x hx, eval_rename, show F x ∘ ρ = f x from funext (e x)]⟩
theorem poly_expr_congr (h : Place2 R S f g) (e : ∀ x ∈ S, g' x = g x) : Place2 R S f g' :=
  h.imp fun _ h => ⟨h.1, fun x hx => (e x hx).trans (h.2 x hx)⟩
theorem const_mem3 (c : ℂ) : Place2 R S f fun _ => c := ⟨C c, by simp, fun _ _ => (eval_C c).symm⟩
theorem poly_expr_const_mul_coord_mul (i : Fin m) (c : ℂ) (h : Place2 R S f g) : Place2 (R + 1) S f fun x => c * f x i * g x := by
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨C c * X i * P, (totalDegree_mul _ _).trans ?_, fun x hx => by simp [h2 x hx]⟩
  have := totalDegree_mul (C c : MvPolynomial (Fin m) ℂ) (X i)
  rw [totalDegree_C, totalDegree_X] at this
  omega

theorem closed_system_of_deriv_poly (h : ∀ i, AnalyticOnNhd ℂ (f · i) S ∧ ∀ j, Place2 R S f fun x => fderiv ℂ (f · i) x (Pi.single j 1)) : bigN R S f := by
  have hAnalytic2 : AnalyticOnNhd ℂ f S := fun x hx => AnalyticAt.pi fun i => (h i).1 x hx
  exact ⟨hAnalytic2, fun i j => poly_expr_congr ((h i).2 j) fun x hx => by rw [fderiv_apply (hAnalytic2 x hx).differentiableAt]; rfl⟩
end

theorem analytic_at_coord (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => z i) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt z
theorem analyticAt_exp_mul_coord (c : ℂ) (i : Fin a) (z : V a) : AnalyticAt ℂ (fun z : V a => exp (c * z i)) z :=
  (analyticAt_const.mul (analytic_at_coord i z)).cexp'
theorem fderiv_exp_mul_coord (c : ℂ) (i : Fin a) (z v : V a) : fderiv ℂ (fun z : V a => exp (c * z i)) z v = c * v i * exp (c * z i) * 1 := by
  rw [((hasFDerivAt_apply i z).const_mul c).cexp.fderiv]
  simp [mul_comm]
theorem analytic_at_exp_two_pi_I (z : V a) : AnalyticAt ℂ hIdem4 z := AnalyticAt.pi fun i => analyticAt_exp_mul_coord _ i z
theorem fderiv_expTwoPiI_single (z : V a) (j : Fin a) : fderiv ℂ hIdem4 z (Pi.single j 1) = (2 * π * I * hIdem4 z j) • Pi.single j 1 := funext fun i => by
  refine (DFunLike.congr_fun (fderiv_apply (analytic_at_exp_two_pi_I z).differentiableAt i) _).symm.trans ((fderiv_exp_mul_coord _ i z _).trans ?_)
  rcases eq_or_ne i j with rfl | h
  · simp [hIdem4]
  · simp [h]
theorem expTwoPiI_inv_eq (z : V a) (j : Fin a) : (hIdem4 z j)⁻¹ = exp (-(2 * π * I) * z j) := by rw [neg_mul, exp_neg, hIdem4]
theorem norm_exp_two_pi_mul_I (w : ℂ) : ‖exp (2 * π * I * w)‖ = Real.exp (-(2 * π) * w.im) := by rw [norm_exp]; simp
theorem exp_two_pi_mem {z : V a} (h : z ∈ shiftedUpperHalfSpace (3 / 4) a) : hIdem4 z ∈ isChartPlace 1000 a := fun j => ⟨exp_ne_zero _, by
  rw [hIdem4, norm_exp_two_pi_mul_I]
  have hExpSixEq : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem mem_shifted_half_plane_of_fundamental {z : V a} (h : z ∈ BoundedWittIndex a) : z ∈ shiftedUpperHalfSpace (3 / 4) a := fun j => by linarith [(h j).2]

def firstStageValue (f : V a → V m) (z : V a) : V (m + a + (a + a)) :=
  Fin.append (Fin.append (f (hIdem4 z)) (hIdem4 z)) (Fin.append (fun j => (hIdem4 z j)⁻¹) z)

section
variable {f : V a → V m}
theorem extended_coords_forall {P : (V a → ℂ) → Prop} (h1 : ∀ i, P fun z => f (hIdem4 z) i) (h2 : ∀ j, P (hIdem4 · j)) (h3 : ∀ j, P fun z => (hIdem4 z j)⁻¹)
    (h4 : ∀ j, P (· j)) (i : Fin (m + a + (a + a))) : P (firstStageValue f · i) := by
  refine Fin.addCases (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i <;>
    simp only [firstStageValue, Fin.append_left, Fin.append_right]
  exacts [h1 i, h2 i, h3 i, h4 i]
theorem extended_coords_apply_f (z : V a) (i : Fin m) : firstStageValue f z ((i.castAdd a).castAdd _) = f (hIdem4 z) i := by simp only [firstStageValue, Fin.append_left]
theorem extended_coords_apply_exp (z : V a) (j : Fin a) : firstStageValue f z ((j.natAdd m).castAdd _) = hIdem4 z j := by simp only [firstStageValue, Fin.append_left, Fin.append_right]
theorem extended_coords_apply_inv_exp (z : V a) (j : Fin a) : firstStageValue f z ((j.castAdd a).natAdd _) = (hIdem4 z j)⁻¹ := by simp only [firstStageValue, Fin.append_left, Fin.append_right]
theorem extended_coords_apply_id (z : V a) (j : Fin a) : firstStageValue f z ((j.natAdd a).natAdd _) = z j := by simp only [firstStageValue, Fin.append_right]

theorem extended_coords_closed_system (h : bigN R (isChartPlace 1000 a) f) : ∀ i, AnalyticOnNhd ℂ (firstStageValue f · i) (shiftedUpperHalfSpace (3 / 4) a) ∧
    ∀ j, Place2 (R + 1) (shiftedUpperHalfSpace (3 / 4) a) (firstStageValue f) fun x => fderiv ℂ (firstStageValue f · i) x (Pi.single j 1) := by
  refine (extended_coords_forall (P := fun g => AnalyticOnNhd ℂ g (shiftedUpperHalfSpace (3 / 4) a) ∧
    ∀ j, Place2 (R + 1) (shiftedUpperHalfSpace (3 / 4) a) (firstStageValue f) fun x => fderiv ℂ g x (Pi.single j 1)) (fun i => ⟨fun z hz => ?_, fun j => ?_⟩)
      (fun i => ⟨fun z _ => analyticAt_exp_mul_coord _ i z, fun j => ?_⟩) (fun i => ?_) fun i => ⟨fun z _ => analytic_at_coord i z, fun j => ?_⟩)
  · exact (analytic_at_coord i _).comp ((h.1 _ (exp_two_pi_mem hz)).comp (analytic_at_exp_two_pi_I z))
  · obtain ⟨P, h1, h2⟩ := h.2 i j
    refine poly_expr_congr (poly_expr_const_mul_coord_mul ((j.natAdd m).castAdd _) (2 * π * I) (poly_expr_reindex_mono (f := fun z => f (hIdem4 z)) _ extended_coords_apply_f le_rfl
      ⟨P, h1, fun z hz => h2 _ (exp_two_pi_mem hz)⟩)) fun z hz => ?_
    have d := (h.1 _ (exp_two_pi_mem hz)).differentiableAt
    have e := (analytic_at_exp_two_pi_I z).differentiableAt
    rw [fderiv_apply (d.fun_comp' z e), fderiv_fun_comp z d e, extended_coords_apply_exp]
    simp [fderiv_expTwoPiI_single]
  · exact poly_expr_congr (poly_expr_const_mul_coord_mul ((i.natAdd m).castAdd _) _ (const_mem3 1)) fun z _ => by rw [extended_coords_apply_exp]; exact fderiv_exp_mul_coord _ i z _
  · simp only [expTwoPiI_inv_eq]
    exact ⟨fun z _ => analyticAt_exp_mul_coord _ i z, fun j => poly_expr_congr (poly_expr_const_mul_coord_mul ((i.castAdd a).natAdd _) _ (const_mem3 1)) fun z _ => by
      rw [extended_coords_apply_inv_exp, expTwoPiI_inv_eq]; exact fderiv_exp_mul_coord _ i z _⟩
  · exact poly_expr_congr (const_mem3 ((Pi.single j 1 : V a) i)) fun z _ => by rw [(hasFDerivAt_apply i z).fderiv]; rfl

theorem comp_exp_analytic_deriv_poly (h : bigN R (isChartPlace 1000 a) f) (i : Fin m) : AnalyticOnNhd ℂ (fun z => f (hIdem4 z) i) (shiftedUpperHalfSpace (3 / 4) a) ∧
    ∀ j, Place2 (R + 1) (shiftedUpperHalfSpace (3 / 4) a) (firstStageValue f) fun x => fderiv ℂ (fun z => f (hIdem4 z) i) x (Pi.single j 1) := by
  simpa only [extended_coords_apply_f] using extended_coords_closed_system h ((i.castAdd a).castAdd _)

theorem coords_exp_inv_poly_in_extended (j : Fin a) : Place2 (R + 1) S (firstStageValue f) (· j) ∧ Place2 (R + 1) S (firstStageValue f) (hIdem4 · j) ∧ Place2 (R + 1) S (firstStageValue f) fun z => (hIdem4 z j)⁻¹ :=
  ⟨poly_expr_congr (poly_expr_const_mul_coord_mul ((j.natAdd a).natAdd _) 1 (const_mem3 1)) fun z _ => by rw [extended_coords_apply_id, one_mul, mul_one],
    poly_expr_congr (poly_expr_const_mul_coord_mul ((j.natAdd m).castAdd _) 1 (const_mem3 1)) fun z _ => by rw [extended_coords_apply_exp, one_mul, mul_one],
    poly_expr_congr (poly_expr_const_mul_coord_mul ((j.castAdd a).natAdd _) 1 (const_mem3 1)) fun z _ => by rw [extended_coords_apply_inv_exp, one_mul, mul_one]⟩

theorem system_lift_to_extended_coords {G : V a → scaleFactor7 n q} (h : Scheme2 R (fun z => Fin.append (f (hIdem4 z)) (hIdem4 z)) G) : Scheme2 (R + 1) (firstStageValue f) G := fun j =>
  (h j).imp fun _ h => ⟨fun i k => poly_expr_reindex_mono (Fin.castAdd _) (fun z i => by simp only [firstStageValue, Fin.append_left]) R.le_succ (h.1 i k), h.2⟩

theorem analyticOn_of_poly_expr {g : V a → ℂ} (hS : IsOpen S) (hf : AnalyticOnNhd ℂ f S) (h : Place2 R S f g) : AnalyticOnNhd ℂ g S := by
  obtain ⟨P, -, h2⟩ := h
  exact (AnalyticOnNhd.aeval_mvPolynomial (f := f) (fun i z hz => (analytic_at_coord i _).comp (hf z hz)) P).congr hS fun z hz => (h2 z hz).symm
end

theorem isOpen_shiftedUpperHalfPlanes (η : ℝ) : IsOpen (shiftedUpperHalfSpace η a) := by
  rw [shiftedUpperHalfSpace, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_im.comp (continuous_apply j))

theorem asymp_monotone_mono {G : V a → scaleFactor7 n q} {G' : V a → scaleFactor7 q n} {T : Fin a → weights5 n} (h : AsympMonotone R G G' T) (hR : R ≤ R') : AsympMonotone R' G G' T := by
  have r : (R : ℝ) ≤ R' := Nat.cast_le.2 hR
  refine ⟨⟨h.dim.1.trans hR, h.dim.2.1.trans hR, h.dim.2.2.trans hR⟩, h.hAnalytic2,
    fun j => ⟨(h.wittVariables j).1, (h.wittVariables j).2.1, fun i k => ((h.wittVariables j).2.2 i k).trans r⟩, h.remaining_condition, fun z hz hr i k => ?_⟩
  have s : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => by linarith [hz j]
  have : R * Real.exp (R * ∑ j, ((z j).im + 1)) ≤ R' * Real.exp (R' * ∑ j, ((z j).im + 1)) := by gcongr
  exact ⟨(h.inducedMap z hz hr i k).1.trans this, (h.inducedMap z hz hr i k).2.trans this⟩

theorem base_witness_of_siegel_input {P : MvPolynomial (Fin a) ℂ} (h : ∀ z ∈ BoundedWittIndex a, eval (hIdem4 z) P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (fun _ => (fun y : ℝ => exp (2 * π * I * (y * I))) '' Set.Ioi 0) (fun p => ?_) fun x hx => ?_
  · refine (Set.Ioi_infinite 0).image fun u _ v _ huv => ?_
    have := congrArg norm huv
    simp only [norm_exp_two_pi_mul_I, Real.exp_eq_exp] at this
    simpa using this
  · choose u hu hu' using fun p => hx p (Set.mem_univ p)
    rw [map_zero, ← h (fun j => u j * I) fun j => ⟨by simp, by simpa using lt_trans (by norm_num) (hu j)⟩]
    congr 2
    exact funext fun p => (hu' p).symm

theorem totalDegree_le_of_definable {s : ℕ} {ζ : V s} {κ : Type} {Q : MvPolynomial κ ℂ} (h : isDefinable ζ R Q) : Q.totalDegree ≤ R := by
  obtain ⟨P, h, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [show algebraMap ℤ (MvPolynomial κ ℂ) (P.coeff d) = C (P.coeff d : ℂ) by simp, totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_)
    ((le_totalDegree hd).trans h.1))
  rcases i with i | i <;> simp

theorem near_identity_det_bounds {c : weights5 n} (h : ∀ i k, ‖(c - 1 : weights5 n) i k‖ ≤ 1 / (2 * n)) :
    c.det ≠ 0 ∧ ∀ i k, ‖c i k‖ ≤ 2 ∧ ‖c⁻¹ i k‖ ≤ 2 := by
  have k : ∀ v, ‖v‖ ≤ 2 * ‖c *ᵥ v‖ := fun v => by
    have : ‖(c - 1) *ᵥ v‖ ≤ ‖v‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ =>
        norm_mul_le_of_le (h i k) (norm_le_pi_norm v k)).trans_eq ?_)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [sub_mulVec, one_mulVec] at this
    linarith [norm_sub_norm_le v (c *ᵥ v), norm_sub_rev v (c *ᵥ v)]
  have d : c.det ≠ 0 := fun d => by
    obtain ⟨v, v0, hMulVecZero⟩ := exists_mulVec_eq_zero_iff.2 d
    exact v0 (norm_le_zero_iff.1 (by simpa [hMulVecZero] using k v))
  refine ⟨d, fun i l => ⟨?_, ?_⟩⟩
  · have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 i.pos
    have : ‖(1 : weights5 n) i l‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
    have e : (1 : ℝ) / (2 * n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith [h i l, norm_sub_norm_le (c i l) ((1 : weights5 n) i l), show ‖(c - 1 : weights5 n) i l‖ = ‖c i l - (1 : weights5 n) i l‖ from rfl]
  · have := k (c⁻¹ *ᵥ Pi.single l 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, Pi.norm_single, norm_one, mul_one, mulVec_single_one] at this
    exact (norm_le_pi_norm (c⁻¹.col l) i).trans this

theorem matrix_recovery {G : scaleFactor7 n q} {B : scaleFactor7 q n} {κ : weights5 n} (hκ : κ.det ≠ 0) (h : (G * B).det ≠ 0) : (Bᵀ * (Gᵀ * κ * G) * B).det ≠ 0 ∧
    G * B * ((Bᵀ * (Gᵀ * κ * G) * B).det⁻¹ • (Bᵀ * (Gᵀ * κ * G) * B).adjugate * (Bᵀ * (Gᵀ * κ * G))) = G := by
  have e : Bᵀ * (Gᵀ * κ * G) = (G * B)ᵀ * κ * G := by simp only [transpose_mul, Matrix.mul_assoc]
  have d : ((G * B)ᵀ * κ).det ≠ 0 := by rw [det_mul, det_transpose]; exact mul_ne_zero h hκ
  rw [e, Matrix.mul_assoc _ G B]
  generalize G * B = c at *
  generalize cᵀ * κ = u at *
  refine ⟨det_mul u c ▸ mul_ne_zero d h, ?_⟩
  rw [← Ring.inverse_eq_inv', ← Matrix.inv_def, Matrix.mul_inv_rev, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ h.isUnit,
    nonsing_inv_mul_cancel_left _ _ d.isUnit]

theorem hMulLeftLe {x : ℕ} (h : x ^ 4 ≤ 2 ^ x) : x ^ 4 ≤ A 1 x := by
  have := ack_mono_left x (show 3 ≤ 6 by norm_num)
  simp only [ack_three, pow_add] at this
  have p := Nat.two_pow_pos x
  exact h.trans (le_trans (by omega) this)

end PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates

namespace PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates
open Complex Matrix Finset
open GrowthBounds (ComplexDegreeBound TowerZeroBound IsSmoothComplexFunction complexPartial ComplexFunction)
open GrowthBounds.GraphParametrization hiding hIdem4 base_witness_of_siegel_input
open PfaffianCounting (hasGraphSizeBound W HasBoundedPartials IsPfaffianChain)
open scoped Real ContDiff
variable {J : Type} [Fintype J] [DecidableEq J] {a m n q b B c : ℕ} {L : List (hasGraphSizeBound J)} {z : (J → ℝ) → V a}

structure ExpansionTermIndex (L : List (hasGraphSizeBound J)) (z : (J → ℝ) → V a) (d : ℕ) : Prop where
  bounded_partials : HasBoundedPartials d L
  hAnalytic2 : ContDiff ℝ ω z
  hFlatRep : Set.range z = BoundedWittIndex a
  w : ∀ j, ComplexDegreeBound L d (z · j) ∧ (ComplexDegreeBound L d fun t => hIdem4 (z t) j) ∧ (ComplexDegreeBound L d fun t => (hIdem4 (z t) j)⁻¹) ∧
    (fun t => Real.exp (-π * (z t j).im)) ∈ W L ^ d

theorem ExpansionTermIndex.mem_chart_domain (h : ExpansionTermIndex L z b) (t : J → ℝ) : z t ∈ BoundedWittIndex a := h.hFlatRep ▸ Set.mem_range_self t
theorem ExpansionTermIndex.up (h : ExpansionTermIndex L z b) {L' : List (hasGraphSizeBound J)} {d : ℕ} (hL : ∀ u ∈ L, u ∈ L') (hd : b ≤ d) (hn : HasBoundedPartials d L') : ExpansionTermIndex L' z d :=
  ⟨hn, h.hAnalytic2, h.hFlatRep, fun j => ⟨complexDegreeBound_mono_degree (complexDegreeBound_mono_list hL (h.w j).1) hd, complexDegreeBound_mono_degree (complexDegreeBound_mono_list hL (h.w j).2.1) hd, complexDegreeBound_mono_degree (complexDegreeBound_mono_list hL (h.w j).2.2.1) hd,
    PfaffianCounting.A.up hd (PfaffianCounting.A.sub2 hL (h.w j).2.2.2)⟩⟩

omit [DecidableEq J] in
theorem fderiv_comp_real_param (h : ContDiff ℝ ω z) {g : V a → ℂ} {t : J → ℝ} (hg : DifferentiableAt ℂ g (z t)) (ξ : J → ℝ) :
    fderiv ℝ (fun t => g (z t)) t ξ = ∑ k, fderiv ℝ (z · k) t ξ * fderiv ℂ g (z t) (Pi.single k 1) := by
  have d := h.differentiable (by simp) t
  rw [(fderiv_complex_comp_real hg d ξ).2, pi_eq_sum_univ' (fderiv ℝ z t ξ), map_sum]
  simp only [map_smul, smul_eq_mul, fderiv_apply d]
  rfl

theorem exp_neg_pi_mul_im_le_three {w : V a} (h : w ∈ BoundedWittIndex a) (k : Fin a) : Real.exp (-π * (w k).im) ≤ 3 :=
  (Real.exp_le_exp.2 (show _ ≤ (1 : ℝ) by nlinarith [(h k).2, Real.pi_le_four, Real.pi_pos])).trans (by linarith [Real.exp_one_lt_d9])

omit [DecidableEq J] in
theorem deriv_mul_exp_im_bound (h : ContDiff ℝ ω z) {t : J → ℝ} (hz : z t ∈ BoundedWittIndex a) (k : Fin a) (ξ : J → ℝ) :
    ‖fderiv ℝ (z · k) t ξ‖ * Real.exp (-π * (z t k).im) ≤
      3 * (|fderiv ℝ (fun t => (z t k).re) t ξ| + |fderiv ℝ (fun t => Real.exp (-π * (z t k).im)) t ξ|) := by
  have d : DifferentiableAt ℝ (z · k) t := differentiableAt_pi.1 (h.differentiable (by simp) t) k
  have d1 : DifferentiableAt ℝ (fun t => (z t k).re) t := reCLM.differentiableAt.comp t d
  have d2 : DifferentiableAt ℝ (fun t => (z t k).im) t := imCLM.differentiableAt.comp t d
  have e1 := norm_fderiv_complex_combine_le (ξ := ξ) d1 d2
  simp only [re_add_im] at e1
  have E := exp_neg_pi_mul_im_le_three hz k
  have hExpPos := Real.exp_pos (-π * (z t k).im)
  rw [fderiv_comp_real_function_apply d2 (h := fun s => Real.exp (-π * s)) ((hasDerivAt_id' _).const_mul (-π)).exp ξ, abs_mul, abs_mul, abs_of_pos hExpPos,
    mul_one, abs_neg, abs_of_pos Real.pi_pos]
  have hExpMulAbsNonneg := mul_nonneg hExpPos.le (abs_nonneg (fderiv ℝ (fun t => (z t k).im) t ξ))
  nlinarith [mul_le_mul_of_nonneg_right e1 hExpPos.le, mul_nonneg (abs_nonneg (fderiv ℝ (fun t => (z t k).re) t ξ)) (sub_nonneg.2 E),
    mul_nonneg hExpMulAbsNonneg (sub_nonneg.2 Real.two_le_pi)]

theorem complex_degree_bound_comp (degreeHyp : GrowthBounds.ComplexDegreeClosureRules) {S : Set (V a)} {F : V a → V m} {g : V a → ℂ} {R : ℕ} (h : ∀ t, z t ∈ S) (hR : R ≤ b)
    (hF : ∀ i, ComplexDegreeBound L b fun t => F (z t) i) (hg : Place2 R S F g) : ComplexDegreeBound L (b * b) fun t => g (z t) := by
  obtain ⟨P, h1, h2⟩ := hg
  simp only [h2 _ (h _)]
  exact (degreeHyp _ L b b 0 0).2.2.2.1 _ _ P hF (h1.trans hR)

theorem exists_tower_extension_first_stage (adj : GrowthBounds.AlgebraicExtensionZeroBound) (degreeHyp : GrowthBounds.ComplexDegreeClosureRules) (h : ExpansionTermIndex L z b) (hK : TowerZeroBound L c B) (hb : 16 ≤ b) (hB : b * b ≤ B) {R s : ℕ} {ζ : V s}
    {f : V a → V m} (hR : R + 1 ≤ b) (hm : m ≤ R) (hN : bigN R (isChartPlace 1000 a) f) (hA : ∀ i, IsRelated2 ζ R (isChartPlace 1000 a) (f · i)) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i, ComplexDegreeBound L' b fun t => firstStageValue f (z t) i) ∧ HasBoundedPartials (3 * (b * b)) L' ∧ TowerZeroBound L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, hMulLeftLe⟩ := (degreeHyp _ L (3 * (b * b)) 0 0 0).2.2.2.2 (Fin m) fun i t => f (hIdem4 (z t)) i
  have tb := fun t => mem_shifted_half_plane_of_fundamental (h.mem_chart_domain t)
  have hAnalytic2 : ∀ i, ContDiff ℝ ω fun t => f (hIdem4 (z t)) i := fun i => contDiff_analytic_comp (fun t => (comp_exp_analytic_deriv_poly hN i).1 _ (tb t)) h.hAnalytic2
  have b1 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have Q := fun i => show ∃ Q : ℕ → ComplexFunction J, (∀ k, ComplexDegreeBound L B (Q k) ∧ ContDiff ℝ ω (Q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), Q k t * f (hIdem4 (z t)) i ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * Q (k + 1) t * f (hIdem4 (z t)) i ^ k ≠ 0 by
    obtain ⟨P, p1, p0, p2⟩ := hA i
    obtain ⟨r, r1, r2, ⟨k, hCubeLe12⟩, hrSpec⟩ := exists_nonzero_coeffs_option_eval p0 ((totalDegree_le_of_definable p1).trans (show R ≤ b by omega)) (show b ≤ B by omega)
    refine sector_and_auxiliary_inputs (P := fun g => ComplexDegreeBound L B g ∧ ContDiff ℝ ω g) (fun c _ h => ⟨complexDegreeBound_const_mul c h.1, contDiff_const.mul h.2⟩) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (hIdem4 (z t)) (r k))
      (fun k => ⟨complexDegreeBound_mono_degree ((degreeHyp _ L b b 0 0).2.2.2.1 _ _ (r k) (fun j => (h.w j).2.1) (r1 k)) hB,
        contDiff_analytic_comp (f := fun w => MvPolynomial.eval (hIdem4 w) (r k)) (fun t => analyticOn_of_poly_expr isOpen_univ (fun w _ => analytic_at_exp_two_pi_I w) ⟨r k, r1 k, fun _ _ => rfl⟩ _ trivial) h.hAnalytic2⟩)
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => hCubeLe12 (base_witness_of_siegel_input ?_)⟩
    · rw [hrSpec]
      exact p2 _ (exp_two_pi_mem (tb t))
    · rw [← h.hFlatRep]
      rintro _ ⟨t, rfl⟩
      exact e t
  choose Q cartanForm_map_one complement_mul_add hDeltaLe4 using Q
  have ThetaArithmetic : ∀ i, ComplexDegreeBound L' b fun t => firstStageValue f (z t) i := extended_coords_forall (P := fun g => ComplexDegreeBound L' b fun t => g (z t)) (fun i => complexDegreeBound_mono_degree (a3 i) (by omega))
    (fun j => complexDegreeBound_mono_list a2 (h.w j).2.1) (fun j => complexDegreeBound_mono_list a2 (h.w j).2.2.1) fun j => complexDegreeBound_mono_list a2 (h.w j).1
  refine ⟨L', a2, ThetaArithmetic, hMulLeftLe (hasBoundedPartials_mono h.bounded_partials (by omega)) fun i => ⟨fun _ => (hAnalytic2 i).of_le le_top, fun j => ?_⟩,
    adj _ L L' c B _ _ Q (by omega) hK (fun u hu => (h.bounded_partials u hu).1) (by rw [Fintype.card_fin]; omega)
      (fun i _ => (hAnalytic2 i).of_le le_top) (fun i k => (cartanForm_map_one i k).1) complement_mul_add (fun i => dense_ne_zero_of_analytic (ContDiff.sum fun k _ =>
        (contDiff_const.mul (cartanForm_map_one i _).2).mul ((hAnalytic2 i).pow k)) (hDeltaLe4 i)) a1⟩
  rw [show complexPartial j (fun t => f (hIdem4 (z t)) i) = _ from funext fun t => fderiv_comp_real_param h.hAnalytic2 ((comp_exp_analytic_deriv_poly hN i).1 _ (tb t)).differentiableAt _]
  exact complexDegreeBound_sum _ fun k => complexDegreeBound_mono_degree (complexDegreeBound_mul (complexDegreeBound_mono_list a2 ((smooth_and_partial_bound degreeHyp (h.w k).1 h.bounded_partials).2 j))
    (complex_degree_bound_comp degreeHyp tb hR ThetaArithmetic ((comp_exp_analytic_deriv_poly hN i).2 k))) (by omega)

theorem exists_tower_extension_matrix_entries (adj : GrowthBounds.AlgebraicExtensionZeroBound) (lin : GrowthBounds.GaloisAnnihilatorHeightBound) (degreeHyp : GrowthBounds.ComplexDegreeClosureRules) {L₀ : List (hasGraphSizeBound J)} (h : ExpansionTermIndex L₀ z b) (hb : 16 ≤ b)
    (hB : 16 * (b * (b * b)) ≤ B) (ha : a ≤ b) (hn : n ≤ b) {F : V a → V m} {G : V a → scaleFactor7 n q} {β : V a → scaleFactor7 q n} {κ : weights5 n} {R : ℕ}
    (hR : R ≤ b) (QuasiperiodicLift : AnalyticOnNhd ℂ F (shiftedUpperHalfSpace (3 / 4) a)) (hAnalytic27 : ∀ i k, AnalyticOnNhd ℂ (G · i k) (shiftedUpperHalfSpace (3 / 4) a)) (hS : Scheme2 R F G)
    (hκ : κ.det ≠ 0) (hΓ : ∀ i k, Place2 R (shiftedUpperHalfSpace (3 / 4) a) F fun z => ((G z)ᵀ * κ * G z : weights5 q) i k)
    (hβ : ∀ i k, Place2 b (shiftedUpperHalfSpace (3 / 4) a) F (β · i k)) (rowSchedule : ∀ z ∈ BoundedWittIndex a, ∀ i k, ‖(G z * β z - 1 : weights5 n) i k‖ ≤ 1 / (2 * n) ∧
      ∀ j, ‖fderiv ℂ (fun w => (G w * β w : weights5 n) i k) z (Pi.single j 1)‖ ≤ b * Real.exp (-π * (z j).im))
    (l1 : ∀ u ∈ L₀, u ∈ L) (routing_lower_bound : ∀ i, ComplexDegreeBound L b fun t => F (z t) i) (hBound43 : HasBoundedPartials (3 * (b * b)) L) (locUnif : TowerZeroBound L (c + 1) B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ i k, ComplexDegreeBound L' B fun t => G (z t) i k) ∧ HasBoundedPartials B L' ∧ TowerZeroBound L' (c + 6) B := by
  have tb := fun t => mem_shifted_half_plane_of_fundamental (h.mem_chart_domain t)
  have b1 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have b2 : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have hCardMulLe : Fintype.card (Fin n) * (b * b + b * b + b * b) ≤ 3 * (b * (b * b)) := by
    rw [Fintype.card_fin]; exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  have n1 := fun t => near_identity_det_bounds fun i k => (rowSchedule _ (h.mem_chart_domain t) i k).1
  have hPointwiseSpec := fun t => matrix_recovery hκ (n1 t).1
  have hBeta9 : ∀ i k, ComplexDegreeBound L (b * b) fun t => β (z t) i k := fun i k => complex_degree_bound_comp degreeHyp tb le_rfl routing_lower_bound (hβ i k)
  have mem_W_pow_one_of_mem := complexDegreeBound_matrix_mul (P := fun t => (β (z t))ᵀ) (fun i k => hBeta9 k i) fun i k => complex_degree_bound_comp degreeHyp tb hR routing_lower_bound (hΓ i k)
  have hCombinedDegree := complexDegreeBound_matrix_mul mem_W_pow_one_of_mem hBeta9
  obtain ⟨L₂, s1, s2, hLayerBound, hLayerSpec⟩ := exists_extension_with_inverse adj degreeHyp (by omega) (by omega) (complexDegreeBound_mono_degree (complexDegreeBound_det hCombinedDegree) hCardMulLe) (fun t => (hPointwiseSpec t).1)
    (hasBoundedPartials_mono hBound43 (by omega)) locUnif
  obtain ⟨X, hXDegree, hXSpec⟩ : ∃ X : (J → ℝ) → scaleFactor7 n q, (∀ i k, ComplexDegreeBound L₂ (5 * (b * (b * b))) fun t => X t i k) ∧
      ∀ t, G (z t) * β (z t) * X t = G (z t) :=
    ⟨_, fun i k => complexDegreeBound_mono_degree (complexDegreeBound_matrix_mul (fun i k => complexDegreeBound_mul s2 (complexDegreeBound_mono_list s1 (complexDegreeBound_mono_degree (complexDegreeBound_adjugate hCombinedDegree i k) hCardMulLe))) (fun i k => complexDegreeBound_mono_list s1 (mem_W_pow_one_of_mem i k)) i k)
      (by omega), fun t => (hPointwiseSpec t).2⟩
  have hProductAnalytic : ∀ t i k, AnalyticAt ℂ (fun w => (G w * β w : weights5 n) i k) (z t) := fun t i k => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun l _ => (hAnalytic27 i l _ (tb t)).mul (analyticOn_of_poly_expr (isOpen_shiftedUpperHalfPlanes _) QuasiperiodicLift (hβ l k) _ (tb t))
  have hAnalytic2 : ∀ i k, IsSmoothComplexFunction fun t => (G (z t) * β (z t) : weights5 n) i k := fun i k _ => (contDiff_analytic_comp (fun t => hProductAnalytic t i k) h.hAnalytic2).of_le le_top
  choose Ω hOmega11 three_le_two_pow_I_one using hS
  obtain ⟨O, hO⟩ : ∃ O : J → (J → ℝ) → weights5 n, O = fun j t => X t *
    ((∑ k, complexPartial j (z · k) t • Ω k (z t)) * β (z t) + of fun i k => complexPartial j (fun t => β (z t) i k) t) := ⟨_, rfl⟩
  have hODegree : ∀ j i k, ComplexDegreeBound L₂ (6 * (b * (b * b))) fun t => O j t i k := fun j i k => by
    rw [hO]
    refine complexDegreeBound_mono_degree (complexDegreeBound_matrix_mul hXDegree (D' := b * b + 3 * (b * b)) (fun i k => complexDegreeBound_mono_list s1 ?_) i k) (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine complexDegreeBound_add (complexDegreeBound_mono_degree (complexDegreeBound_matrix_mul (D := b + b + b * b) (fun i k => ?_) hBeta9 i k) (by omega)) ((smooth_and_partial_bound degreeHyp (hBeta9 i k) hBound43).2 j)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact complexDegreeBound_sum _ fun l => complexDegreeBound_mul (complexDegreeBound_mono_list l1 ((smooth_and_partial_bound degreeHyp (h.w l).1 h.bounded_partials).2 j)) (complex_degree_bound_comp degreeHyp tb hR routing_lower_bound (hOmega11 l i k))
  have hProductDerivativeEq : ∀ j t i k, complexPartial j (fun t => (G (z t) * β (z t) : weights5 n) i k) t = (G (z t) * β (z t) * O j t : weights5 n) i k := fun j t i k => by
    have e : (of fun i k => fderiv ℝ (fun t => G (z t) i k) t (Pi.single j 1)) =
        G (z t) * ∑ k, complexPartial j (z · k) t • Ω k (z t) := Matrix.ext fun i k => by
      refine (fderiv_comp_real_param h.hAnalytic2 (hAnalytic27 i k _ (tb t)).differentiableAt _).trans ?_
      simp only [three_le_two_pow_I_one _ _ (tb t), Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, complexPartial]
    rw [hO, ← Matrix.mul_assoc, hXSpec, Matrix.mul_add, ← Matrix.mul_assoc, ← e]
    exact fderiv_matrix_mul_apply (fun i k => (fderiv_complex_comp_real (hAnalytic27 i k _ (tb t)).differentiableAt (h.hAnalytic2.differentiable (by simp) t) 0).1)
      (fun i k => ((smooth_and_partial_bound degreeHyp (hBeta9 i k) hBound43).1 1).differentiable one_ne_zero t) i k
  obtain ⟨L', a1, a2, a3, hMulLeftLe⟩ := (degreeHyp _ L₂ B 0 0 0).2.2.2.2 _ fun (p : Fin n × Fin n) t => (G (z t) * β (z t) : weights5 n) p.1 p.2
  have hLayerBoundB : HasBoundedPartials B L₂ := hasBoundedPartials_mono hLayerBound (by omega)
  have hThreeMulBLe : 3 * (b : ℝ) ≤ B := by exact_mod_cast (show 3 * b ≤ B by omega)
  have hOneLeB : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have h2 := h.up (fun u hu => s1 u (l1 u hu)) (show b ≤ B by omega) hLayerBoundB
  refine ⟨L', fun u hu => a2 u (s1 u hu), fun i k => ?_, hMulLeftLe hLayerBoundB fun p => ⟨hAnalytic2 _ _, fun j => ?_⟩,
    lin _ L₂ L' _ B (Fin n) (Fin a ⊕ Fin a) (fun t => G (z t) * β (z t)) (fun t => (G (z t) * β (z t))⁻¹) O
      (Sum.elim (fun j t => (z t j).re) fun j t => Real.exp (-π * (z t j).im)) (by omega) (by omega) hLayerSpec hLayerBoundB
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_sum, Fintype.card_fin]; omega) hAnalytic2 (fun j i k => complexDegreeBound_mono_degree (hODegree j i k) (by omega)) hProductDerivativeEq
      (fun t => ⟨mul_nonsing_inv _ (n1 t).1.isUnit, fun i k => ⟨by linarith [((n1 t).2 i k).1], by linarith [((n1 t).2 i k).2]⟩⟩)
      (fun l => ?_) (fun t ξ i k => ?_) a1⟩
  · rw [show (fun t => G (z t) i k) = _ from funext fun t => (congrFun₂ (hXSpec t) i k).symm]
    exact complexDegreeBound_mono_degree (complexDegreeBound_matrix_mul (fun i k => a3 (i, k)) (fun i k => complexDegreeBound_mono_list a2 (hXDegree i k)) i k) (by omega)
  · rw [show complexPartial j (fun t => (G (z t) * β (z t) : weights5 n) p.1 p.2) = _ from funext fun t => hProductDerivativeEq j t _ _]
    exact complexDegreeBound_mono_degree (complexDegreeBound_matrix_mul (fun i k => a3 (i, k)) (fun i k => complexDegreeBound_mono_list a2 (hODegree j i k)) _ _) (by omega)
  · rcases l with l | l
    · exact ⟨(h2.w l).1.1, fun t => (h.mem_chart_domain t l).1.le.trans (by linarith)⟩
    · exact ⟨(h2.w l).2.2.2, fun t => (abs_of_pos (Real.exp_pos _)).trans_le ((exp_neg_pi_mul_im_le_three (h.mem_chart_domain t) l).trans (by linarith))⟩
  · rw [fderiv_comp_real_param h.hAnalytic2 (hProductAnalytic t i k).differentiableAt, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => (norm_mul_le_of_le le_rfl ((rowSchedule _ (h.mem_chart_domain t) i k).2 l)).trans ?_)
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (deriv_mul_exp_im_bound h.hAnalytic2 (h.mem_chart_domain t) l ξ) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem exists_tower_extension_with_degree_bounds (adj : GrowthBounds.AlgebraicExtensionZeroBound) (lin : GrowthBounds.GaloisAnnihilatorHeightBound) (degreeHyp : GrowthBounds.ComplexDegreeClosureRules) (pow_bound_le_counting_bound : BoundedPolynomialForIntegrality) {R s : ℕ} {ζ : V s} (h : ExpansionTermIndex L z R) (hK : TowerZeroBound L c B)
    (hB : A 3 R ≤ B) {f : V a → V m} {G : V a → scaleFactor7 n q} {G' : V a → scaleFactor7 q n} {T : Fin a → weights5 n} {κ : weights5 n} (hR : ScaleAtLeast65536 R) (hm : m ≤ R)
    (hN : bigN R (isChartPlace 1000 a) f) (hA : ∀ i, IsRelated2 ζ R (isChartPlace 1000 a) (f · i)) (hM : AsympMonotone R G G' T)
    (hS : Scheme2 R (fun z => Fin.append (f (hIdem4 z)) (hIdem4 z)) G) (hκ : κ.det ≠ 0)
    (hΓ : ∀ i k, Place2 R (shiftedUpperHalfSpace (3 / 4) a) (fun z => f (hIdem4 z)) fun z => ((G z)ᵀ * κ * G z : weights5 q) i k) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ HasBoundedPartials B L' ∧ TowerZeroBound L' (c + 6) B ∧ (∀ i, ComplexDegreeBound L' B fun t => f (hIdem4 (z t)) i) ∧
      ∀ i k, ComplexDegreeBound L' B fun t => G (z t) i k := by
  have hNConsequence := closed_system_of_deriv_poly (extended_coords_closed_system hN)
  obtain ⟨β, hBetaBound, hBetaSpec⟩ := pow_bound_le_counting_bound (R + 1) a n q _ (firstStageValue f) G G' T (hR.trans R.le_succ) (asymp_monotone_mono hM R.le_succ) hNConsequence (system_lift_to_extended_coords hS) coords_exp_inv_poly_in_extended
  have r1 : R + 1 ≤ A 1 (R + 1) := (lt_ack_right 6 _).le
  have r2 : A 1 (A 1 (R + 1)) ≤ B := le_trans (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R))) hB
  generalize A 1 (R + 1) = b at *
  have hb : 16 ≤ b := by unfold ScaleAtLeast65536 at hR; omega
  have hCubeLe12 : 16 * (b * (b * b)) ≤ B := ((Nat.mul_le_mul_right _ hb).trans_eq (by ring)).trans
    ((hMulLeftLe ((PfaffianCounting.A.function_span_algebra.2.2 0 0 b 0).2.2 hb)).trans r2)
  have b1 : 16 * b ≤ b * b := Nat.mul_le_mul_right b hb
  have b2 : 16 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
  have h' : ExpansionTermIndex L z b := h.up (fun _ => id) (by omega) (hasBoundedPartials_mono h.bounded_partials (by omega))
  have hDim := hM.dim
  obtain ⟨L₁, l1, routing_lower_bound, hBound43, locUnif⟩ := exists_tower_extension_first_stage adj degreeHyp h' hK hb (by omega) r1 hm hN hA
  obtain ⟨L', hLayerInput, hLayerEstimate, hLayerDegree, hLSpec⟩ := exists_tower_extension_matrix_entries adj lin degreeHyp h' hb hCubeLe12 (by omega) (by omega) r1 hNConsequence.1 (fun i k => (hM.hAnalytic2 i k).1) (system_lift_to_extended_coords hS) hκ
    (fun i k => poly_expr_reindex_mono _ extended_coords_apply_f R.le_succ (hΓ i k)) hBetaBound hBetaSpec l1 routing_lower_bound hBound43 locUnif
  exact ⟨L', fun u hu => hLayerInput u (l1 u hu), hLayerDegree, hLSpec, fun i => by
    simpa only [extended_coords_apply_f] using complexDegreeBound_mono_degree (complexDegreeBound_mono_list hLayerInput (routing_lower_bound ((i.castAdd a).castAdd _))) (show b ≤ B by omega), hLayerEstimate⟩

section
variable (e : Fin a ⊕ Fin a → J)
def expSubQuarter (j : Fin a) : hasGraphSizeBound J := fun t => Real.exp (t (e (.inr j))) - 1 / 4
def complexChartCoords (t : J → ℝ) : V a := fun j => exceptionRateNNReal (t (e (.inl j))) + expSubQuarter e j t * I
def piMultiples : Fin 3 → ℝ := ![-(2 * π), 2 * π, -π]
def reciprocalQuadraticList (J : Type) [Fintype J] : List (hasGraphSizeBound J) := (univ.toList.map fun l t => (1 + t l * t l)⁻¹) ++ []
def arctanAndReciprocalList (J : Type) [Fintype J] : List (hasGraphSizeBound J) := (univ.toList.map fun l t => Real.arctan (t l)) ++ reciprocalQuadraticList J
def hCubeMul (J : Type) [Fintype J] : List (hasGraphSizeBound J) := (univ.toList.map fun l t => Real.exp (t l)) ++ arctanAndReciprocalList J
def hwLe : List (hasGraphSizeBound J) := (univ.toList.map fun (p : Fin 3 × Fin a) t => Real.exp (piMultiples p.1 * expSubQuarter e p.2 t)) ++ hCubeMul J

omit [Fintype J] [DecidableEq J] in
theorem coord_mem_pow_one (l : J) : (fun t => t l) ∈ W L ^ 1 := (pow_one (W L)).ge (PfaffianCounting.A.coord_mem_span2 l)
omit [DecidableEq J] in
theorem shifted_exp_coord_mem_span (j : Fin a) : expSubQuarter e j ∈ W (hCubeMul J) ^ 1 :=
  sub_mem (mem_W_pow_one_of_mem (mem_append_map_univ (fun l (t : J → ℝ) => Real.exp (t l)) (e (.inr j)))) (PfaffianCounting.A.const_mem_pow (1 / 4))
omit [DecidableEq J] in
theorem extended_family_length : (hwLe e).length = 3 * a + 3 * Fintype.card J := by simp [hwLe, hCubeMul, arctanAndReciprocalList, reciprocalQuadraticList]; ring

theorem extended_family_chain_contDiff : IsPfaffianChain 13 (hwLe e) ∧ ∀ f ∈ hwLe e, ContDiff ℝ ω f := by
  have c1 := chain_append_comp_of_hasDerivAt (L := []) (α := 0) (D := 2) (u := fun l (t : J → ℝ) => 1 + t l * t l) (h := fun s => s⁻¹)
    ⟨trivial, by simp⟩ (fun l => add_mem (PfaffianCounting.A.const_mem_pow 1) (PfaffianCounting.A.mul_mem_pow_add3 (coord_mem_pow_one l) (coord_mem_pow_one l)))
    (fun l t => hasDerivAt_inv_and_analytic (by nlinarith [mul_self_nonneg (t l)])) (fun _ => neg_sq_mem_pow_two) univ.toList
  have c2 := chain_append_comp_of_hasDerivAt (L := reciprocalQuadraticList J) (q := fun l t => (1 + t l * t l)⁻¹) (h := Real.arctan) c1 coord_mem_pow_one
    (fun l t => ⟨sq (t l) ▸ Real.hasDerivAt_arctan' _, Real.contDiff_arctan.contDiffAt⟩)
    (fun l => PfaffianCounting.A.up one_le_two (mem_W_pow_one_of_mem (List.mem_cons_of_mem _ (mem_append_map_univ (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l))))
    univ.toList
  have hExp := chain_append_comp_of_hasDerivAt (L := arctanAndReciprocalList J) (h := Real.exp) c2 coord_mem_pow_one (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => PfaffianCounting.A.up one_le_two (mem_W_pow_one_of_mem List.mem_cons_self)) univ.toList
  exact chain_append_comp_of_hasDerivAt (L := hCubeMul J) (u := fun (p : Fin 3 × Fin a) t => piMultiples p.1 * expSubQuarter e p.2 t) (h := Real.exp) hExp
    (fun p => Submodule.smul_mem _ (piMultiples p.1) (shifted_exp_coord_mem_span e _)) (fun _ _ => ⟨Real.hasDerivAt_exp _, Real.contDiff_exp.contDiffAt⟩)
    (fun _ => PfaffianCounting.A.up one_le_two (mem_W_pow_one_of_mem List.mem_cons_self)) univ.toList

omit [Fintype J] [DecidableEq J] in
theorem complex_degree_exp_two_pi_chart {u y : hasGraphSizeBound J} (hu : u ∈ W L ^ 1) (hw : (fun t => (1 + u t * u t)⁻¹) ∈ L) (he : (fun t => Real.exp (-(2 * π) * y t)) ∈ L) :
    ComplexDegreeBound L 7 fun t => exp (2 * π * I * (exceptionRateNNReal (u t) + y t * I)) := by
  simp only [cexp_period_coordinate_eq]
  have s : ComplexDegreeBound L 1 fun t => 1 + I * (u t : ℝ) := complexDegreeBound_add (complexDegreeBound_const 1 1) (complexDegreeBound_const_mul _ (complexDegreeBound_ofReal hu))
  have r := complexDegreeBound_mul (complexDegreeBound_mul s s) (complexDegreeBound_ofReal (mem_W_pow_one_of_mem hw))
  exact complexDegreeBound_mul (complexDegreeBound_mul r r) (complexDegreeBound_ofReal (mem_W_pow_one_of_mem he))

omit [Fintype J] [DecidableEq J] in
theorem param_re_im (t : J → ℝ) (j : Fin a) : (complexChartCoords e t j).re = exceptionRateNNReal (t (e (.inl j))) ∧ (complexChartCoords e t j).im = expSubQuarter e j t := by simp [complexChartCoords]

theorem param_satisfies_tower_data (he : Function.Injective e) : ExpansionTermIndex (hwLe e) (complexChartCoords e) 13 := by
  have hExpMem := fun p => show _ ∈ hwLe e from mem_append_map_univ (fun (p : Fin 3 × Fin a) t => Real.exp (piMultiples p.1 * expSubQuarter e p.2 t)) p
  have m1 := fun l => show _ ∈ hwLe e from List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (mem_append_map_univ (fun l (t : J → ℝ) => (1 + t l * t l)⁻¹) l)))
  have hCoordProp : ∀ j, ComplexDegreeBound (hwLe e) 1 (complexChartCoords e · j) := fun j => complexDegreeBound_add (complexDegreeBound_ofReal (Submodule.smul_mem _ (2 / π) (mem_W_pow_one_of_mem (List.mem_append_right _
    (List.mem_append_right _ (mem_append_map_univ (fun l (t : J → ℝ) => Real.arctan (t l)) (e (.inl j))))))))
      (complexDegreeBound_mul (complexDegreeBound_ofReal (PfaffianCounting.A.sub2 (List.subset_append_right _ (hCubeMul J)) (shifted_exp_coord_mem_span e j))) (complexDegreeBound_const 0 _))
  refine ⟨((PfaffianCounting.A.function_span_algebra.1 _ _ _ 0).2.2.2.2.2.2.1 (extended_family_chain_contDiff e).1).1, contDiff_pi.2 fun j => contDiff_of_complexDegreeBound (extended_family_chain_contDiff e).2 (hCoordProp j),
    Set.ext fun w => ⟨?_, fun h => ?_⟩, fun j => ⟨complexDegreeBound_mono_degree (hCoordProp j) (by norm_num), complexDegreeBound_mono_degree (complex_degree_exp_two_pi_chart (coord_mem_pow_one _) (m1 _) (hExpMem (0, j))) (by norm_num),
      complexDegreeBound_mono_degree ?_ (show 7 ≤ 13 by norm_num), ?_⟩⟩
  · rintro ⟨t, rfl⟩ j
    rw [(param_re_im e t j).1, (param_re_im e t j).2, expSubQuarter]
    exact ⟨abs_scaledArctan_lt_one _, by linarith [Real.exp_pos (t (e (.inr j)))]⟩
  · obtain ⟨t, ht⟩ := he.surjective_comp_right
      (Sum.elim (fun j => Real.tan (π / 2 * (w j).re)) fun j => Real.log ((w j).im + 1 / 4))
    refine ⟨t, funext fun j => Complex.ext ((param_re_im e t j).1.trans ?_) ((param_re_im e t j).2.trans ?_)⟩
    · rw [show t (e (.inl j)) = _ from congrFun ht (.inl j)]
      exact scaledArctan_tan (h j).1
    · rw [expSubQuarter, show t (e (.inr j)) = _ from congrFun ht (.inr j), Sum.elim_inr, Real.exp_log (by linarith [(h j).2]), add_sub_cancel_right]
  · have := complex_degree_exp_two_pi_chart (L := hwLe e) (u := fun t => -t (e (.inl j))) (y := fun t => -expSubQuarter e j t) (neg_mem (coord_mem_pow_one _))
      (by simpa only [neg_mul_neg] using m1 _) (by simp only [neg_mul_neg]; exact hExpMem (1, j))
    convert this using 2 with t
    rw [expTwoPiI_inv_eq, complexChartCoords, exceptionRateNNReal, exceptionRateNNReal, Real.arctan_neg]
    congr 1
    generalize Real.arctan _ = s
    push_cast
    ring
  · simp only [(param_re_im e _ j).2]
    exact PfaffianCounting.A.up (by norm_num) (mem_W_pow_one_of_mem (hExpMem (2, j)))
end

theorem param_injective : Function.Injective (complexChartCoords (a := a) id) := fun t t' h => funext fun l => by
  rcases l with j | j
  · exact scaledArctan_injective ((param_re_im id t j).1.symm.trans (h ▸ (param_re_im id t' j).1))
  · exact Real.exp_injective (sub_left_injective ((param_re_im id t j).2.symm.trans (h ▸ (param_re_im id t' j).2)))

theorem tower_zero_bound_mono {c' : ℕ} (h : TowerZeroBound L c B) (hc : c ≤ c') : TowerZeroBound L c' B := fun κ _ _ n e S H P h1 h2 h3 h4 h5 =>
  (h κ n e S H P h1 h2 h3 h4 h5).trans ((PfaffianCounting.A.function_span_algebra.2.2 c c' S S).2.1 hc le_rfl)

end PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates
