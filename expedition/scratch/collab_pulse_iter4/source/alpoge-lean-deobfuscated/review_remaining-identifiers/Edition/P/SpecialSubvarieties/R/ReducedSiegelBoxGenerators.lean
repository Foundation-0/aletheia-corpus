/- Reading edition
Defines bounds on auxiliary coordinates, proves that a scaled and shifted matrix extension
remains reduced, and constructs generators controlling theta values and exponentials.
-/

import P.SpecialSubvarieties.M.MixedThetaParametrizationConstruction

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Proof3
open ZilberPink3 ZilberPink3.C Siegel2 GrowthBounds GrowthBounds.P GrowthBounds.GraphParametrization Matrix Complex Filter Topology Finset
open ZilberPink3.C.EffectiveThetaRepresentationBound hiding isReducedSiegelMatrix_rescale composed_coordinate_bound_le_ack
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
open PfaffianCounting (hasGraphSizeBound Condition HasBoundedPartials)
variable {g : ℕ}

def Box (τ : CoordinateFamily g) (z : sameValueAt g) (w : ℂ) : Prop := ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
  (fun i => (z i).im) = τ.map im *ᵥ α ∧ (∀ i, |(z i).re| ≤ 2 * (g + 2) ^ 2) ∧ |w.re| ≤ 2 * (2 * (g + 2) ^ 2)

theorem isReducedSiegelMatrix_rescale (exists_int_lift_of_reduction : BoundedResidueBasisDegree) {τ : CoordinateFamily g} (h : IsReducedSiegelMatrix τ) {z : sameValueAt g} {w : ℂ} (hBox7 : Box τ z w) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(τ i j).im| + 1 - w.im / K ^ 2 ≤ l) : IsReducedSiegelMatrix (sym (ignoreExtra (upperTriangularCoords τ) ((K : ℂ)⁻¹ • z) (w / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, hASpec⟩ := hBox7
  have hSymEq : sym (upperTriangularCoords τ) = τ := sym_of_transpose_eq h.1
  have hGNonneg : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (exists_int_lift_of_reduction g _ _ _ (K⁻¹ • α)).2 (hSymEq.symm ▸ h) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [hSymEq, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [coordFunction, hSymEq]
    linarith

theorem composed_coordinate_bound_le_ack {M R b : ℕ} (hRelation3 : GrowthBounds.Good (g + 1) M b) (hb : b ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ R * R + 1) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      o * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + o ≤ E 4 R := by
  have hR : ScaleAtLeast65536 R := hRelation3.hundred_le_lam.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ slotDegree 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (tower_mono_height (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans hRelation3.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hRelation3.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.pairSub le_rfl
  have g1 : Le 0 R (g + 1) := Le.pairSub (hRelation3.le_bound.trans hb)
  have hLeTwo : Le 2 R o := (Le.add ((a 0).mul (a 0)) Le.discriminant_estimates_le_bound : Le 2 R (R * R + 1)).of_le2 ho
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.pairSub (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.discriminant_estimates_le_bound) (Le.pairSub m)) Le.discriminant_estimates_le_bound : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).of_le2 hn
  exact ⟨by omega, up (le_E_one_of_Le hR (Le.mul Le.discriminant_estimates_le_bound ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (le_E_one_of_Le hR (((hLeTwo.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (hLeTwo.mono (k := 6))).mono)⟩

theorem gen (profileMoment : ThetaAnalyticFoundations) (thetaDecomposition_holds : ThetaDecomposition2) (auxInput5 : NormalizedThetaEstimates) (adj : AlgebraicExtensionZeroBound) (degreeHyp : ComplexDegreeClosureRules) (reduced_siegel_parametrization : ReducedSiegelParametrization) (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (nz : arithmeticSubgroup) (thetaDifferentialClosure_proof : ThetaDifferentialClosure) (auxiliary_bound_of_function_estimate : LocalIntegrality2)
    (lim : TaggedLimitProperty) {M b R : ℕ} (hRelation3 : GrowthBounds.Good (g + 1) M b) (hb : b ≤ R) {I N : Type} [Fintype I] [DecidableEq I] [Fintype N]
    (hCardI : Fintype.card I ≤ 9 * (R * R)) (cN : Fintype.card N ≤ R * R + 1) (y2 : HasBoundedPartials 4 (inverseSqrtGenerators I)) {τ : (I → ℝ) → CoordinateFamily g}
    {Z : N × Bool → (I → ℝ) → sameValueAt g} {U : N × Bool → ComplexFunction I} (hTauDeg : ∀ i j, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => τ x i j)
    (hZDeg2 : ∀ k i, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => Z k x i) (cube_apply_eq_zero : ∀ k, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => U k x) (hReduced20 : ∀ x, IsReducedSiegelMatrix (τ x))
    (hBox7 : ∀ k x, Box (τ x) (Z k x) (U k x)) (z0 : ∀ o x, Z (o, false) x = 0) (hGridMem : ∀ o x, U (o, true) x = 0) (p0 : N)
    (u0 : ∀ x, U (p0, false) x = 0) : ∃ L₂, (∀ u ∈ inverseSqrtGenerators I, u ∈ L₂) ∧ HasBoundedPartials (E 4 R) L₂ ∧ TowerZeroBound L₂ 14 (E 4 R) ∧ (∀ x, upperTriangularCoords (τ x) ∈ LevelFunction g) ∧
      (∀ o a, ComplexDegreeBound L₂ 1 fun x => normExponent M a (upperTriangularCoords (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x)) ∧
        ∀ o, ComplexDegreeBound L₂ 1 fun x => ex (U (o, false) x / 2) := by
  classical
  have hM1 : BoxInputIndex (g + 1) M := ⟨hRelation3.low, dvd_trans ⟨16, rfl⟩ hRelation3.dvd⟩
  have hM : BoxInputIndex g M := ⟨(tower_mono_base 3 (by omega)).trans hRelation3.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, hAdSumZero, hZilberPink, hAllStatements, hBothFinite, hIntegralityData⟩ := reduced_siegel_parametrization.2 _ M b hRelation3
  obtain ⟨ν, _, den, hFirstCond, hSum, hDenSpec⟩ := thetaDifferentialClosure_proof g M hM
  have cs : ∀ n, Fintype.card (archimedeanSum n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, hN1Bound, hN1Spec⟩ := composed_coordinate_bound_le_ack hRelation3 hb hFirstCond cN
  have h65536LeR : 65536 ≤ R := hRelation3.hundred_le_lam.mono hb
  have hGSuccLeR : g + 1 ≤ R := hRelation3.le_bound.trans hb
  have hMLeR : M ≤ R := hRelation3.le.1.trans hb
  have h65536MulLe : 65536 * R ≤ R * R := Nat.mul_le_mul_right R h65536LeR
  have hE3LeE4 : E 3 b ≤ E 4 R := up (E_mono 3 hb)
  have hE4Mono : E 4 b ≤ E 4 R := E_mono 4 hb
  generalize E 4 R = B at hN1Bound hN1Spec hE3LeE4 hE4Mono ⊢
  choose Φ cf hΦ using auxiliary_bound_of_function_estimate g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have hSymEq : ∀ x, sym (upperTriangularCoords (τ x)) = τ x := fun x => sym_of_transpose_eq (hReduced20 x).1
  have hChartMem : ∀ x, upperTriangularCoords (τ x) ∈ LevelFunction g := fun x => reduced_siegel_parametrization.1 _ _ ((hSymEq x).symm ▸ hReduced20 x)
  have hPairMem : ∀ k x, (upperTriangularCoords (τ x), (2 * Real.pi * Complex.I) • Z k x) ∈ thetaNonvanishingDomain g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := hBox7 k x; ⟨hChartMem x, nz g M hM _ (hChartMem x) _ α a1 ((hSymEq x).symm ▸ a2)⟩
  have hChartDegree : ∀ p, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => upperTriangularCoords (τ x) p := fun p => hTauDeg _ _
  have hScaledDegree : ∀ (z : ℂ) k i, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => (z • Z k x) i := fun z k i => complexDegreeBound_const_mul z (hZDeg2 k i)
  have hUDegree : ∀ k, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => U k x / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using complexDegreeBound_const_mul ((K : ℂ) ^ 2)⁻¹ (cube_apply_eq_zero k)
  have pc := fun k a => smooth_partial_analytic_comp (fun p => (smooth_and_partial_bound degreeHyp (hChartDegree p) y2).1) (fun i => (smooth_and_partial_bound degreeHyp (hScaledDegree _ k i) y2).1)
    fun x => (hDenSpec a).1 _ (hPairMem k x)
  have hSupplementSpec := fun k => smooth_partial_ex_half (smooth_and_partial_bound degreeHyp (cube_apply_eq_zero k) y2).1
  have hs := fun x k l h => mem_analytic_domain_of_mem_level_set profileMoment (reduced_siegel_parametrization.1 _ _ (isReducedSiegelMatrix_rescale exists_int_lift_of_reduction (hReduced20 x) (hBox7 k x) (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (degreeHyp I (inverseSqrtGenerators I) 0 0 0 0).2.2.2.2 _ fun (a : (N × Bool) × ThetaMomentIndex g M) x =>
    ex (U a.1 x / 2) * normExponent M a.2 (upperTriangularCoords (τ x), (2 * Real.pi * Complex.I) • Z a.1 x)
  have s1 : ∀ a : (N × Bool) × ThetaMomentIndex g M, IsSmoothComplexFunction fun x =>
      ex (U a.1 x / 2) * normExponent M a.2 (upperTriangularCoords (τ x), (2 * Real.pi * Complex.I) • Z a.1 x) :=
    fun a k => ((hSupplementSpec a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have hLimit := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => ignoreExtra (upperTriangularCoords (τ x)) ((K : ℂ)⁻¹ • Z k x) (U k x / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * normExponent M d (v, 0)) _
    (fun a p => Φ a.2 (ignoreExtra (upperTriangularCoords (τ p.1)) ((K : ℂ)⁻¹ • Z a.1 p.1) (U a.1 p.1 / K ^ 2), p.2))
    (by omega) (tower_zero_bound_mono t2 hE3LeE4) hAdSumZero (by omega) (by
      simp only [Fintype.card_prod, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul hGSuccLeR hGSuccLeR); omega) t1 (fun p => complexDegreeBound_mono_degree (hBothFinite p) hE3LeE4) (fun t => (hZilberPink t).2)
    (fun q k p => complexDegreeBound_mono_degree (block_entry_property exists_int_lift_of_reduction hChartDegree (hScaledDegree _ k) (complexDegreeBound_add (hUDegree k) (complexDegreeBound_const _ _)) p) (by omega))
    (fun q a => ⟨complexDegreeBound_const_mul _ (complexDegreeBound_sum _ fun d => complexDegreeBound_const_mul _ (complexDegreeBound_mono_degree (hIntegralityData d) hE4Mono)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (differentiableAt_theta_moment_zero profileMoment auxInput5 hM1 d (hZilberPink t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, hPhiSpec⟩ := (hΦ a.2 _ _ _).1 (hChartMem x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (smooth_and_partial_bound degreeHyp (block_entry_property exists_int_lift_of_reduction hChartDegree (hScaledDegree _ a.1) (hUDegree a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, hPhiSpec.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(τ x i j).im| + 1 - (U k x).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((smooth_and_partial_bound degreeHyp (hTauDeg _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((smooth_and_partial_bound degreeHyp (cube_apply_eq_zero k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨hAllStatements _ (isReducedSiegelMatrix_rescale exists_int_lift_of_reduction (hReduced20 _) (hBox7 k _) hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, hFiniteness, slotLabels⟩ := (degreeHyp I (inverseSqrtGenerators I) B 0 0 0).2.2.2.2 (N × ((ThetaMomentIndex g M ⊕ ThetaMomentIndex g M) ⊕ ν) ⊕ N)
    (Sum.elim (fun a x => Sum.elim (thetaMomentWithZeroSlice M) (fun a p => (den a p)⁻¹) a.2
      (upperTriangularCoords (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x)) fun o x => ex (U (o, false) x / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, ComplexDegreeBound L₁ 1 fun x => thetaMomentWithZeroSlice M a (upperTriangularCoords (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x) := by
    rintro o (a | a)
    · simpa only [z0, u0, smul_zero, x0, one_mul, thetaMomentWithZeroSlice,
        Sum.elim_inl] using a3 ((p0, false), a)
    · simpa only [hGridMem, x0, one_mul, thetaMomentWithZeroSlice, Sum.elim_inr] using a3 ((o, true), a)
  have hAdjacent := tower_zero_bound_of_quotients adj (by omega) hLimit (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using hN1Spec)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (hSupplementSpec _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, complexDegreeBound_mono_degree (m1 o a) (by omega), complexDegreeBound_const _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, hPolySpec⟩ := hSum a
        exact ⟨_, _, complexDegreeBound_const _ 1, complexDegreeBound_mono_degree ((degreeHyp I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (hPairMem _ x)]; exact ⟨hPolySpec _ (hPairMem _ x), mul_inv_cancel₀ (hPolySpec _ (hPairMem _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := thetaDecomposition_holds g M 0 0 hM.scaled_adjoint_product_nonneg hM.abs_weighted_sum_le2
        refine ⟨_, _, complexDegreeBound_mono_degree (complexDegreeBound_sum univ fun d => complexDegreeBound_const_mul (z d) (a3 ((o, false), d, none, none))) (by omega), complexDegreeBound_const _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : sameValueAt g => optionalCoordinate none u * optionalCoordinate none u * expDot 0 u) = 1 := funext fun u => by simp [optionalCoordinate, expDot]
        simp only [z0, smul_zero, normExponent, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (exp_growth_one profileMoment) _ (mem_analytic_domain_of_mem_level_set profileMoment (hChartMem x)), Sum.elim_inr]
        rw [mul_comm, P.zeroCharTheta, div_self (theta_char_ne_zero auxInput5 hM (hChartMem x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  exact ⟨L₂, c2, (slotLabels (hasBoundedPartials_mono y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show ComplexDegreeBound L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (thetaMomentWithZeroSlice M) (fun a p => (den a p)⁻¹) a.2)
          (upperTriangularCoords (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x) ξ by
        obtain ⟨P, p1, p2⟩ := (hDenSpec a.2).2 ξ
        rw [funext fun x => p2 _ (hPairMem (a.1, true) x)]
        exact (degreeHyp I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => hFiniteness (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact complexDegreeBound_mono_degree (complexDegreeBound_add (complexDegreeBound_sum _ fun p => complexDegreeBound_mul (complexDegreeBound_mono_list c2 ((smooth_and_partial_bound degreeHyp (hChartDegree p) y2).2 j)) (d _))
        (complexDegreeBound_sum _ fun i => complexDegreeBound_mul (complexDegreeBound_mono_list c2 ((smooth_and_partial_bound degreeHyp (hScaledDegree _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(hSupplementSpec _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (hSupplementSpec (o, false)).2 j]
      exact complexDegreeBound_mono_degree (complexDegreeBound_const_mul _ (complexDegreeBound_mul (hFiniteness (.inr o)) (complexDegreeBound_mono_list c2 ((smooth_and_partial_bound degreeHyp (cube_apply_eq_zero _) y2).2 j)))) (by omega))), hAdjacent, hChartMem,
    fun o a => hFiniteness (.inl (o, .inl (.inr a))), fun o => hFiniteness (.inr o)⟩

end ShimuraComponentBounds.Proof3
