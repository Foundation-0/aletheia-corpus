/- Reading edition
Combines block matrix estimates, differentiation formulas, and zero bounds for adjoining
quotients to construct a mixed theta parametrization from analytic and limiting
hypotheses.
-/

import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs
import P.AdditionalResults.P.PeriodPointCoordinateEstimates
import P.AdditionalResults.C.ComplexDegreeBoundClosure
import P.AdditionalResults.D.DerivativeRankDistance

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.C.EffectiveThetaRepresentationBound
open Siegel2 GrowthBounds GrowthBounds.P GrowthBounds.GraphParametrization Matrix Complex Filter Topology Finset
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
open MixedShimura2 (siegelBlockMatrices tau2 traceOrthogonalCenter PreservesUpper)
open PfaffianCounting (hasGraphSizeBound Condition HasBoundedPartials)
variable {g r : ℕ}

def realPairIndicator (o : Option (archimedeanSum r)) (j : Fin r) : ℝ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def pairLinearTerm (k : Option (archimedeanSum r) × Bool) (T : CoordinateFamily (g + r)) : sameValueAt g := cond k.2 (traceOrthogonalCenter T *ᵥ pairIndicator2 k.1) 0
def pairQuadraticTerm (k : Option (archimedeanSum r) × Bool) (T : CoordinateFamily (g + r)) : ℂ := cond k.2 0 (pairIndicator2 k.1 ⬝ᵥ lowerRightBlock T *ᵥ pairIndicator2 k.1)

theorem pair_indicator_eq_real_cast (o : Option (archimedeanSum r)) (j : Fin r) : pairIndicator2 o j = realPairIndicator o j := by
  cases o
  · rfl
  · simp only [pairIndicator2, realPairIndicator, Option.elim]; split_ifs <;> rfl

theorem abs_weighted_sum_le2 (o : Option (archimedeanSum r)) {a : Fin r → ℝ} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ j, |a j| ≤ C) : |∑ j, a j * realPairIndicator o j| ≤ 2 * C := by
  rcases o with _ | p
  · simpa [realPairIndicator] using h0
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun j => (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0)
    fun j _ => ?_).trans (by simp [sum_add_distrib, two_mul]))
  have := h j
  show |a j * (if j = p.1.1 ∨ j = p.1.2 then 1 else 0)| ≤ (if j = p.1.1 then C else 0) + if j = p.1.2 then C else 0
  split_ifs <;> first | (rw [mul_one]; linarith) | (rw [mul_zero, abs_zero]; linarith) | tauto

theorem box {T : CoordinateFamily (g + r)} (h : BoundedWittIndex T) (k : Option (archimedeanSum r) × Bool) : ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
    (fun i => (pairLinearTerm k T i).im) = (tau2 T).map im *ᵥ α ∧ (∀ i, |(pairLinearTerm k T i).re| ≤ 2 * (g + 2) ^ 2) ∧
    |(pairQuadraticTerm k T).re| ≤ 2 * (2 * (g + 2) ^ 2) := by
  obtain ⟨-, -, h1, α, h2, h3⟩ := h
  obtain ⟨o, _ | _⟩ := k
  · refine ⟨0, by simp, by simp [pairLinearTerm, funext_iff], fun i => by simp [pairLinearTerm, sq_nonneg], ?_⟩
    have := abs_weighted_sum_le2 o (a := fun i => ∑ j, (lowerRightBlock T i j).re * realPairIndicator o j) (by positivity) fun i => abs_weighted_sum_le2 o (by positivity) fun j => h1 _ _
    simpa [pairQuadraticTerm, dotProduct, mulVec, pair_indicator_eq_real_cast, mul_comm (realPairIndicator o _)] using this
  · refine ⟨α *ᵥ realPairIndicator o, fun j => (abs_weighted_sum_le2 o (by norm_num) (h2 j)).trans (by norm_num), funext fun i => ?_, fun i => ?_,
      by simp [pairQuadraticTerm, sq_nonneg]⟩
    · rw [mulVec_mulVec, ← h3]
      simp [pairLinearTerm, dotProduct, mulVec, pair_indicator_eq_real_cast]
    · simpa [pairLinearTerm, dotProduct, mulVec, pair_indicator_eq_real_cast] using abs_weighted_sum_le2 o (a := fun j => (traceOrthogonalCenter T i j).re) (by positivity) fun j => h1 _ _

theorem isReducedSiegelMatrix_rescale (exists_int_lift_of_reduction : BoundedResidueBasisDegree) {T : CoordinateFamily (g + r)} (h : BoundedWittIndex T) (k : Option (archimedeanSum r) × Bool) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(tau2 T i j).im| + 1 - (pairQuadraticTerm k T).im / K ^ 2 ≤ l) :
    IsReducedSiegelMatrix (sym (ignoreExtra (upperTriangularCoords (tau2 T)) ((K : ℂ)⁻¹ • pairLinearTerm k T) (pairQuadraticTerm k T / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, hBoxAux⟩ := box h k
  have hSymEq : sym (upperTriangularCoords (tau2 T)) = tau2 T := sym_of_transpose_eq h.2.1.1
  have hGNonneg : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (exists_int_lift_of_reduction g _ _ _ (K⁻¹ • α)).2 (hSymEq.symm ▸ h.2.1) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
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

theorem block_entry_property (exists_int_lift_of_reduction : BoundedResidueBasisDegree) {X : Type} {P : (X → ℂ) → Prop} {τ : X → Point3 g} {z : X → sameValueAt g} {w : X → ℂ}
    (h1 : ∀ p, P fun x => τ x p) (h2 : ∀ i, P fun x => z x i) (h3 : P w) (p : archimedeanSum (g + 1)) :
    P fun x => ignoreExtra (τ x) (z x) (w x) p := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only [← sym_norm_le _ h]
  have k := fun x => (exists_int_lift_of_reduction g (τ x) (z x) (w x) 0).1
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [(k _).1]; exact h3
  · simp only [((k _).2 _).2.1]; exact h2 _
  · simp only [((k _).2 _).1]; exact h2 _
  · rename_i i j
    obtain ⟨p, hp⟩ := exists_coord_of_sym (g := g) i j
    simp only [((k _).2 _).2.2, hp]; exact h1 p

variable {I : Type} [Fintype I] [DecidableEq I] {L L' : List (hasGraphSizeBound I)} {c b : ℕ}

theorem tower_zero_bound_mono {b' : ℕ} (h : TowerZeroBound L c b) (hb : b ≤ b') : TowerZeroBound L c b' := fun κ _ _ n e S H P h1 => h κ n e S H P (hb.trans h1)

theorem tower_zero_bound_of_quotients (adj : AlgebraicExtensionZeroBound) (hb : 16 ≤ b) (h : TowerZeroBound L c b) (hL : ∀ f ∈ L, Condition f) {ν : Type} [Fintype ν] (hν : Fintype.card ν ≤ b)
    {ψ : ν → ComplexFunction I} (hψ : ∀ a, IsSmoothComplexFunction (ψ a)) (hq : ∀ a, ∃ q q', ComplexDegreeBound L b q ∧ ComplexDegreeBound L b q' ∧ ∀ x, q' x ≠ 0 ∧ q' x * ψ a x = q x)
    (hE : Ext L ψ L') : TowerZeroBound L' (c + 1) b := by
  choose q q' hMulLe58 hMulLeSq2 hProdLe22 using hq
  refine adj I L L' c b ν ψ (fun a k x => (if k = 1 then 1 else 0) * q' a x + (if k = 0 then -1 else 0) * q a x) hb h hL hν hψ
    (fun a k => complexDegreeBound_add (complexDegreeBound_const_mul _ (hMulLeSq2 a)) (complexDegreeBound_const_mul _ (hMulLe58 a))) (fun a x => ?_) (fun a => dense_univ.mono fun x _ => ?_) hE
  · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range, if_pos (show 1 < b + 1 by omega),
      if_pos (show 0 < b + 1 by omega), pow_one, pow_zero, mul_one, (hProdLe22 a x).2, neg_mul, add_neg_cancel]
  · rw [Set.mem_setOf_eq, sum_eq_single 0 (fun k _ hk => by simp [hk]) fun hk => absurd (mem_range.2 (by omega)) hk]
    simpa using (hProdLe22 a x).1

theorem smooth_partial_analytic_comp {τ : (I → ℝ) → Point3 g} {s : (I → ℝ) → sameValueAt g} (h1 : ∀ p, IsSmoothComplexFunction fun x => τ x p) (h2 : ∀ k, IsSmoothComplexFunction fun x => s x k)
    {f : Point3 g × sameValueAt g → ℂ} (hf : ∀ x, AnalyticAt ℂ f (τ x, s x)) : (IsSmoothComplexFunction fun x => f (τ x, s x)) ∧ ∀ j,
      (complexPartial j fun x => f (τ x, s x)) = fun x => ∑ p, complexPartial j (fun x => τ x p) x * fderiv ℂ f (τ x, s x) (Pi.single p 1, 0) +
        ∑ k, complexPartial j (fun x => s x k) x * fderiv ℂ f (τ x, s x) (0, Pi.single k 1) := by
  have d1 := fun (k : ℕ) => contDiff_pi.2 fun p => h1 p k
  have d2 := fun (k : ℕ) => contDiff_pi.2 fun p => h2 p k
  refine ⟨fun k => contDiff_iff_contDiffAt.2 fun x => (((hf x).contDiffAt (n := k)).restrict_scalars ℝ).comp x
    ((d1 k).prodMk (d2 k)).contDiffAt, fun j => funext fun x => ?_⟩
  have e1 := (d1 1).differentiable (by simp) x
  have e2 := (d2 1).differentiable (by simp) x
  rw [complexPartial, (fderiv_complex_comp_real (T := fun x => (τ x, s x)) (hf x).differentiableAt (e1.prodMk e2) _).2, e1.fderiv_prodMk e2,
    fderiv_pi (differentiableAt_pi.1 e1), fderiv_pi (differentiableAt_pi.1 e2)]
  simp only [← smul_eq_mul, ← map_smul, ← map_sum, ← map_add]
  refine congrArg _ (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
    simp [complexPartial, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem smooth_partial_ex_half {w : ComplexFunction I} (h : IsSmoothComplexFunction w) : (IsSmoothComplexFunction fun x => ex (w x / 2)) ∧ ∀ j,
    (complexPartial j fun x => ex (w x / 2)) = fun x => Real.pi * Complex.I * (ex (w x / 2) * complexPartial j w x) := by
  refine ⟨fun k => (contDiff_const.mul ((h k).div_const 2)).cexp, fun j => funext fun x => ?_⟩
  have d := (((hasDerivAt_id' (w x)).div_const 2).const_mul (2 * Real.pi * Complex.I)).cexp
  rw [complexPartial, (fderiv_complex_comp_real (f := fun u => ex (u / 2)) d.differentiableAt ((h 1).differentiable (by simp) x) _).2,
    HasFDerivAt.fderiv (f := fun u => ex (u / 2)) d.hasFDerivAt]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, complexPartial, ex]
  ring

theorem composed_coordinate_bound_le_ack {M R : ℕ} (hRelation3 : GrowthBounds.Good (g + 1) M b) (hb : b ≤ R) (hr : g + r ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ r * r) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      (o + 1) * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + (o + 1) ≤ E 4 R := by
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
  have r1 : Le 0 R r := Le.pairSub (by omega)
  have hLeTwo : Le 2 R (o + 1) := Le.add ((r1.mul r1).of_le2 ho) Le.discriminant_estimates_le_bound
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.pairSub (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.discriminant_estimates_le_bound) (Le.pairSub m)) Le.discriminant_estimates_le_bound : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).of_le2 hn
  exact ⟨by omega, up (le_E_one_of_Le hR (Le.mul Le.discriminant_estimates_le_bound ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (le_E_one_of_Le hR (((hLeTwo.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (hLeTwo.mono (k := 6))).mono)⟩

theorem differentiableAt_theta_moment_zero (profileMoment : ThetaAnalyticFoundations) (auxInput5 : NormalizedThetaEstimates) {M : ℕ} (hM : BoxInputIndex g M) (d : ThetaMomentIndex g M) {v : Point3 g} (hWitness : v ∈ LevelFunction g) :
    DifferentiableAt ℝ (fun v => normExponent M d (v, 0)) v := by
  have t : ∀ i : Option (Fin g), HasExpGrowthOnReals (optionalCoordinate i) := fun i => by cases i; exacts [exp_growth_one profileMoment, exp_growth_coord profileMoment _]
  exact (((theta_moment_properties profileMoment M d.1).hAnalytic2 _ (exp_growth_mul profileMoment (exp_growth_mul profileMoment (t d.2.1) (t d.2.2)) (exp_growth_associated_function profileMoment 0)) _ (mem_analytic_domain_of_mem_level_set profileMoment hWitness)).fun_div
    ((indexed_moment_properties profileMoment hM 0 0).hAnalytic2 1 (exp_growth_one profileMoment) _ (mem_analytic_domain_of_mem_level_set profileMoment hWitness)) (theta_char_ne_zero auxInput5 hM hWitness 0)).differentiableAt.restrictScalars ℝ

theorem mixed_parametrization_from_inputs (profileMoment : ThetaAnalyticFoundations) (thetaDecomposition_holds : ThetaDecomposition2) (auxInput5 : NormalizedThetaEstimates) (adj : AlgebraicExtensionZeroBound) (cls : SchemeClassFromZeroBound) (degreeHyp : ComplexDegreeClosureRules) : MixedParametrizationFromInputs := by
  intro reduced_siegel_parametrization ch exists_int_lift_of_reduction nz coe thetaDifferentialClosure_proof hCompat lim g r M b R hRelation3 hb hr
  classical
  have hM1 : BoxInputIndex (g + 1) M := ⟨hRelation3.low, dvd_trans ⟨16, rfl⟩ hRelation3.dvd⟩
  have hM : BoxInputIndex g M := ⟨(tower_mono_base 3 (by omega)).trans hRelation3.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, hAdSumZero, hZilberPink, hAllStatements, hBothFinite, hIntegralityData⟩ := reduced_siegel_parametrization.2 _ M b hRelation3
  obtain ⟨I, _, _, Y, hOneLeY, y2, hCubeAux, hDeltaFourthPow, hAuxiliary, hAddBound⟩ := ch g r
  obtain ⟨ν, _, den, hFirstCond, hSum, hDenSpec⟩ := thetaDifferentialClosure_proof g M hM
  have cs : ∀ n, Fintype.card (archimedeanSum n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, hn1Prop, hn1Bound⟩ := composed_coordinate_bound_le_ack hRelation3 hb hr hFirstCond (cs r)
  have h65536LeR : 65536 ≤ R := hRelation3.hundred_le_lam.mono hb
  have hGSuccLeR : g + 1 ≤ R := hRelation3.le_bound.trans hb
  have hMLeR : M ≤ R := hRelation3.le.1.trans hb
  have h65536MulLe : 65536 * R ≤ R * R := Nat.mul_le_mul_right R h65536LeR
  have hE3LeE4 : E 3 b ≤ E 4 R := up (E_mono 3 hb)
  have hE4Mono : E 4 b ≤ E 4 R := E_mono 4 hb
  have hE4LeE8 : E 4 R ≤ E 8 R := E_mono_index (by norm_num) R
  have hCardLe : Fintype.card I ≤ 2 * (R * R) := hOneLeY.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left hr 2))
  generalize E 8 R = B' at hE4LeE8 ⊢
  generalize E 4 R = B at hn1Prop hn1Bound hE3LeE4 hE4Mono hE4LeE8
  choose Φ cf hΦ using hCompat g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have hSymEq : ∀ x, sym (upperTriangularCoords (tau2 (Y x))) = tau2 (Y x) := fun x => sym_of_transpose_eq (hAuxiliary x).2.1.1
  have hThetaMem : ∀ x, upperTriangularCoords (tau2 (Y x)) ∈ LevelFunction g := fun x => reduced_siegel_parametrization.1 _ _ ((hSymEq x).symm ▸ (hAuxiliary x).2.1)
  have hPairMem : ∀ k x, (upperTriangularCoords (tau2 (Y x)), (2 * Real.pi * Complex.I) • pairLinearTerm k (Y x)) ∈ thetaNonvanishingDomain g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := box (hAuxiliary x) k; ⟨hThetaMem x, nz g M hM _ (hThetaMem x) _ α a1 ((hSymEq x).symm ▸ a2)⟩
  have hThetaDegBound : ∀ p, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => upperTriangularCoords (tau2 (Y x)) p := fun p => hDeltaFourthPow _ _
  have hScaledDegBound : ∀ (z : ℂ) k i, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => (z • pairLinearTerm k (Y x)) i := fun z k i => complexDegreeBound_const_mul z (by
    obtain ⟨o, _ | _⟩ := k
    exacts [complexDegreeBound_const _ 0, complexDegreeBound_sum univ fun j => complexDegreeBound_mul (hDeltaFourthPow _ _) (complexDegreeBound_const 0 (pairIndicator2 o j))])
  have hTransportDegBound : ∀ k, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => pairQuadraticTerm k (Y x) := fun k => by
    obtain ⟨o, _ | _⟩ := k
    exacts [complexDegreeBound_sum univ fun i => complexDegreeBound_const_mul (pairIndicator2 o i) (complexDegreeBound_sum univ fun j => complexDegreeBound_mul (hDeltaFourthPow _ _) (complexDegreeBound_const 0 (pairIndicator2 o j))), complexDegreeBound_const _ 0]
  have hScaledTransportBound : ∀ k, ComplexDegreeBound (inverseSqrtGenerators I) (3 * g + 9) fun x => pairQuadraticTerm k (Y x) / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using complexDegreeBound_const_mul ((K : ℂ) ^ 2)⁻¹ (hTransportDegBound k)
  have pc := fun k a => smooth_partial_analytic_comp (fun p => (smooth_and_partial_bound degreeHyp (hThetaDegBound p) y2).1) (fun i => (smooth_and_partial_bound degreeHyp (hScaledDegBound _ k i) y2).1)
    fun x => (hDenSpec a).1 _ (hPairMem k x)
  have hSupplementSpec := fun k => smooth_partial_ex_half (smooth_and_partial_bound degreeHyp (hTransportDegBound k) y2).1
  have hs := fun x k l h => mem_analytic_domain_of_mem_level_set profileMoment (reduced_siegel_parametrization.1 _ _ (isReducedSiegelMatrix_rescale exists_int_lift_of_reduction (hAuxiliary x) k (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (degreeHyp I (inverseSqrtGenerators I) 0 0 0 0).2.2.2.2 _ fun (a : (Option (archimedeanSum r) × Bool) × ThetaMomentIndex g M) x =>
    ex (pairQuadraticTerm a.1 (Y x) / 2) * normExponent M a.2 (upperTriangularCoords (tau2 (Y x)), (2 * Real.pi * Complex.I) • pairLinearTerm a.1 (Y x))
  have s1 : ∀ a : (Option (archimedeanSum r) × Bool) × ThetaMomentIndex g M, IsSmoothComplexFunction fun x =>
      ex (pairQuadraticTerm a.1 (Y x) / 2) * normExponent M a.2 (upperTriangularCoords (tau2 (Y x)), (2 * Real.pi * Complex.I) • pairLinearTerm a.1 (Y x)) :=
    fun a k => ((hSupplementSpec a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have hLimApplied := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => ignoreExtra (upperTriangularCoords (tau2 (Y x))) ((K : ℂ)⁻¹ • pairLinearTerm k (Y x)) (pairQuadraticTerm k (Y x) / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * normExponent M d (v, 0)) _
    (fun a p => Φ a.2 (ignoreExtra (upperTriangularCoords (tau2 (Y p.1))) ((K : ℂ)⁻¹ • pairLinearTerm a.1 (Y p.1)) (pairQuadraticTerm a.1 (Y p.1) / K ^ 2), p.2))
    (by omega) (tower_zero_bound_mono t2 hE3LeE4) hAdSumZero (by omega) (by
      have := (cs r).trans (Nat.mul_le_mul (show r ≤ R by omega) (show r ≤ R by omega))
      simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul hGSuccLeR hGSuccLeR); omega) t1 (fun p => complexDegreeBound_mono_degree (hBothFinite p) hE3LeE4) (fun t => (hZilberPink t).2)
    (fun q k p => complexDegreeBound_mono_degree (block_entry_property exists_int_lift_of_reduction hThetaDegBound (hScaledDegBound _ k) (complexDegreeBound_add (hScaledTransportBound k) (complexDegreeBound_const _ _)) p) (by omega))
    (fun q a => ⟨complexDegreeBound_const_mul _ (complexDegreeBound_sum _ fun d => complexDegreeBound_const_mul _ (complexDegreeBound_mono_degree (hIntegralityData d) hE4Mono)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (differentiableAt_theta_moment_zero profileMoment auxInput5 hM1 d (hZilberPink t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, hPhiSpec⟩ := (hΦ a.2 _ _ _).1 (hThetaMem x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (smooth_and_partial_bound degreeHyp (block_entry_property exists_int_lift_of_reduction hThetaDegBound (hScaledDegBound _ a.1) (hScaledTransportBound a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, hPhiSpec.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(tau2 (Y x) i j).im| + 1 - (pairQuadraticTerm k (Y x)).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((smooth_and_partial_bound degreeHyp (hDeltaFourthPow _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((smooth_and_partial_bound degreeHyp (hTransportDegBound k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨hAllStatements _ (isReducedSiegelMatrix_rescale exists_int_lift_of_reduction (hAuxiliary _) k hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, hL2Prop, hL2Bound⟩ := (degreeHyp I (inverseSqrtGenerators I) B 0 0 0).2.2.2.2 (Option (archimedeanSum r) × ((ThetaMomentIndex g M ⊕ ThetaMomentIndex g M) ⊕ ν) ⊕ Option (archimedeanSum r))
    (Sum.elim (fun a x => Sum.elim (thetaMomentWithZeroSlice M) (fun a p => (den a p)⁻¹) a.2
      (upperTriangularCoords (tau2 (Y x)), (2 * Real.pi * Complex.I) • pairLinearTerm (a.1, true) (Y x))) fun o x => ex (pairQuadraticTerm (o, false) (Y x) / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, ComplexDegreeBound L₁ 1 fun x => thetaMomentWithZeroSlice M a (upperTriangularCoords (tau2 (Y x)), (2 * Real.pi * Complex.I) • pairLinearTerm (o, true) (Y x)) := by
    rintro o (a | a)
    · simpa only [pairLinearTerm, pairQuadraticTerm, cond, smul_zero, show pairIndicator2 (r := r) none = 0 from rfl, zero_dotProduct, x0, one_mul, thetaMomentWithZeroSlice,
        Sum.elim_inl] using a3 ((none, false), a)
    · simpa only [pairQuadraticTerm, cond, x0, one_mul, thetaMomentWithZeroSlice, Sum.elim_inr] using a3 ((o, true), a)
  have hAdjacent := tower_zero_bound_of_quotients adj (by omega) hLimApplied (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using hn1Bound)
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
        simp only [pairLinearTerm, cond, smul_zero, normExponent, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (exp_growth_one profileMoment) _ (mem_analytic_domain_of_mem_level_set profileMoment (hThetaMem x)), Sum.elim_inr]
        rw [mul_comm, P.zeroCharTheta, div_self (theta_char_ne_zero auxInput5 hM (hThetaMem x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  obtain ⟨hKBound, hKc⟩ := cls I L₂ 14 B' (by omega) (by omega) (hasBoundedPartials_mono (hL2Bound (hasBoundedPartials_mono y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show ComplexDegreeBound L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (thetaMomentWithZeroSlice M) (fun a p => (den a p)⁻¹) a.2)
          (upperTriangularCoords (tau2 (Y x)), (2 * Real.pi * Complex.I) • pairLinearTerm (a.1, true) (Y x)) ξ by
        obtain ⟨P, p1, p2⟩ := (hDenSpec a.2).2 ξ
        rw [funext fun x => p2 _ (hPairMem (a.1, true) x)]
        exact (degreeHyp I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => hL2Prop (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact complexDegreeBound_mono_degree (complexDegreeBound_add (complexDegreeBound_sum _ fun p => complexDegreeBound_mul (complexDegreeBound_mono_list c2 ((smooth_and_partial_bound degreeHyp (hThetaDegBound p) y2).2 j)) (d _))
        (complexDegreeBound_sum _ fun i => complexDegreeBound_mul (complexDegreeBound_mono_list c2 ((smooth_and_partial_bound degreeHyp (hScaledDegBound _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(hSupplementSpec _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (hSupplementSpec (o, false)).2 j]
      exact complexDegreeBound_mono_degree (complexDegreeBound_const_mul _ (complexDegreeBound_mul (hL2Prop (.inr o)) (complexDegreeBound_mono_list c2 ((smooth_and_partial_bound degreeHyp (hTransportDegBound _) y2).2 j)))) (by omega))) hE4LeE8) (tower_zero_bound_mono hAdjacent hE4LeE8)
  refine ⟨I, inferInstance, inferInstance, L₂, hKBound, Y, fun x => (P.zeroCharTheta M (upperTriangularCoords (tau2 (Y x))))⁻¹, by omega, hKc,
    continuous_matrix fun i j => ((smooth_and_partial_bound degreeHyp (hDeltaFourthPow i j) y2).1 0).continuous, hCubeAux,
    fun x => ⟨⟨(hAuxiliary x).1, show tau2 (Y x) ∈ siegelProof g from hSymEq x ▸ mem_analytic_domain_of_mem_level_set profileMoment (hThetaMem x)⟩, inv_ne_zero (theta_char_ne_zero auxInput5 hM (hThetaMem x) 0)⟩,
    hAddBound R (hM.1.trans hMLeR), fun i j => complexDegreeBound_mono_degree (complexDegreeBound_mono_list c2 (hDeltaFourthPow i j)) (by omega), fun k => ?_⟩
  refine Eq.mp (congrArg _ (funext fun x => ?_))
    (complexDegreeBound_mono_degree (complexDegreeBound_mul (hL2Prop (.inr k.1)) (hL2Prop (.inl (k.1, .inl (.inr (k.2, none, none)))))) (show 1 + 1 ≤ B' by omega))
  simp only [coe g r M _ k (hAuxiliary x).1, Sum.elim_inl, Sum.elim_inr, thetaMomentWithZeroSlice, normExponent, optionalCoordinate, Option.elim, one_mul, pairLinearTerm, pairQuadraticTerm, cond]
  ring

end ZilberPink3.C.EffectiveThetaRepresentationBound
