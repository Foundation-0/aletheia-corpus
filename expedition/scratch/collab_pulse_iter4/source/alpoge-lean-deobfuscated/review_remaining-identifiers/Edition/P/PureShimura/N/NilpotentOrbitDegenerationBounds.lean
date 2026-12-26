/- Reading edition
Combines nilpotent commuting integer elements, their real and imaginary decompositions,
and compactness bounds on imaginary translates to assemble the degeneration statement for
ultrafilter limits of domain points.
-/

import P.PureShimura.K.KillingFormDomainInstance
import P.PureShimura.A.AutomorphicFormGrowthInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N.NilpotentOrbitDegeneration
open Matrix Complex Filter Topology PureShimura2.L
open NormedSpace (exp)
variable {D : Datum2} {m : ℕ} (N : Fin m → Vec2 D.n ℤ)

theorem complex_combination_decomp (z : Fin m → ℂ) : (∑ j, z j • fun i => (N j i : ℂ)) =
    permutationTags (∑ j, (z j).re • countable_algebraicClosure_rat (matrixCentralizer (N j))) + I • permutationTags (∑ j, (z j).im • countable_algebraicClosure_rat (matrixCentralizer (N j))) :=
  funext fun i => Complex.ext (by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer]) (by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer])
theorem isAutomorphism_of_congruence (t : Fin m → ℝ) : (∑ j, (I * t j) • fun i => (N j i : ℂ)) = I • permutationTags (∑ j, t j • countable_algebraicClosure_rat (matrixCentralizer (N j))) :=
  funext fun i => Complex.ext (by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer]) (by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer])
theorem ad_cast_eq_map (x : Vec2 D.n ℤ) : ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer x)) = (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ x) :=
  Matrix.ext fun p q => by
    simp only [ad, countable_algebraicClosure_rat, matrixCentralizer, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, eq_intCast,
      Int.cast_sum, Int.cast_mul, Int.cast_id, Rat.cast_intCast]

variable {N} {x₀ E w : Vec2 D.n ℝ} (M : auxHeight2 D) (m0 : x₀ ∈ D.X) (T : A.IsSplitGadget (twistTerm D x₀) x₀ E w)
include M m0 T
theorem hEstimate13 {a b c : Vec2 D.n ℝ} (ha : a ∈ A.ev w 2) (hb : b ∈ A.ev w 2) (hc : c ∈ A.ev w 2) :
    ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 ∧ ad D.L ℂ (permutationTags a) * ad D.L ℂ (permutationTags b) * ad D.L ℂ (permutationTags c) = 0 := by
  have : ad D.L ℝ a * ad D.L ℝ b * ad D.L ℝ c = 0 := mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact T.ResidueVector (M.cartanDecompositionPoint x₀ m0) ha hb hc v)
  have k := congrArg ofRealHom.mapMatrix this
  rw [map_mul, map_mul, map_zero] at k
  rw [ad_complexify, ad_complexify, ad_complexify]
  exact ⟨this, k⟩

variable (hN : ∀ j, countable_algebraicClosure_rat (matrixCentralizer (N j)) ∈ A.ArithmeticComputability (killingBilin D) (twistTerm D x₀) x₀ w 0)
include hN
theorem stabilizer_proj_eq_of_cond_indep (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.exists_fourth_roots (hN i).1 (hN j).1
  have b := (hEstimate13 M m0 T (hN i).1 (hN j).1 (hN k).1).1
  rw [ad_cast_eq_map, ad_cast_eq_map, ad_cast_eq_map, ← map_mul, ← map_mul] at b
  rw [ad_cast_eq_map, show countable_algebraicClosure_rat (matrixCentralizer (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (hRelation3 : ∀ x ∈ D.X, ∀ Y ∈ A.ArithmeticComputability (killingBilin D) (twistTerm D x₀) x₀ w 0, ∃ y, D.IsAdjointDomainShift (I • permutationTags Y) x y ∧
  A.cartanInnerProduct (killingBilin D) (twistTerm D x) (y + (2 : ℝ)⁻¹ • Y) (y + (2 : ℝ)⁻¹ • Y) ≤ B)
include hRelation3
theorem scaled_adjoint_product_nonneg (ev : MatrixExpFacts) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.IsAdjointDomainShift (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • countable_algebraicClosure_rat (matrixCentralizer (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j).1
  have b := A.cone_sum_nonneg hN h
  rw [complex_combination_decomp]
  generalize ∑ j, (z j).re • countable_algebraicClosure_rat (matrixCentralizer (N j)) = S at a
  generalize ∑ j, (z j).im • countable_algebraicClosure_rat (matrixCentralizer (N j)) = Y at b
  obtain ⟨y, k, -⟩ := hRelation3 x hx Y b
  have c : ad D.L ℂ (permutationTags S) *ᵥ permutationTags Y = 0 := (complexAdjoint_complexify S Y).trans ((congrArg permutationTags (T.exists_fourth_roots a b.1)).trans (map_zero (complexifyLinear _)))
  have e : D.e2 (permutationTags S + I • permutationTags Y) = D.e2 (permutationTags S) * D.e2 (I • permutationTags Y) := (congrArg quadraticExp (ad_add _ _)).trans (truncExp_add_of_commute
    (sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, mulVec_smul, c, smul_zero, ad_zero]))
    (by simp only [ad_smul, Matrix.mul_smul, Matrix.smul_mul, (hEstimate13 M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [ad_smul, Matrix.mul_smul, (hEstimate13 M m0 T a a b.1).2, smul_zero]))
  have := transport6 (g := D.e2 (I • permutationTags Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (hEstimate13 M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem rowSchedule (idealUnit : domainAutomorphismProperties) (hFinite37 : AlgebraicDerivativeBounds) {K : Set (Vec2 D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.IsAdjointDomainShift (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := hFinite37 D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b := A.cone_sum_nonneg hN h
  obtain ⟨y', k', q⟩ := hRelation3 x (cp.2 hx) _ b
  rw [isAutomorphism_of_congruence] at k
  obtain rfl := (((idealUnit D).2.2 x (cp.2 hx)).2.2.2 _ y ((idealUnit D).1 _ (by
    rw [ad_smul, smul_pow, pow_three' (ad D.L ℂ _), (hEstimate13 M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rw [mk_eq_of_eventuallyEq] at q
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • countable_algebraicClosure_rat (matrixCentralizer (N j)) from
    funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

omit M m0 T hN hRelation3
theorem degeneration_estimate_of_inputs (s2 : Siegel2.WeightedMaximum) (idealUnit : domainAutomorphismProperties) (sp : LevelThreeSpecialSetSpec) (sl : CompatibleSlTwoTriples) (tr : scaledIntegralityTransitivity) (ev : MatrixExpFacts) (lt : LT) (hFinite37 : AlgebraicDerivativeBounds) (cn : ProjectiveThetaImageInvariance) :
    EntrywiseAnalyticAt.ultrafilterCuspApproach := fun D P c U y₁ 𝒰 c0 hCoverCondition h => by
  have M : auxHeight2 D := complexDimension2 sp sl tr ev lt
  obtain ⟨φ, R⟩ := mem_roots_map_of_eval_eq_zero (D := D)
  obtain ⟨bs, χ, C, hBsSpec, h0, hCSpec⟩ := reduce2 s2 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, z0, T, hTSpec, hReductionCondition, v0, vr, hVSpec, hs, hRelation3, fin⟩ := M.exists_reduction_data bs 𝒰 c0 h0 (S := project2 U) (realSpan_isSub hCoverCondition.2.1)
    (ad_mulVec_mem_of_generators hCoverCondition.2.2) (h.mono fun y k => ⟨k.1.1, k.1.2, hCSpec y k.2⟩) R hBsSpec
  obtain ⟨p1, p2, hLeftSpec, hRightSpec⟩ := T.half_ad_spec (M.cartanDecompositionPoint x₀ m0) rfl hTSpec
  have cp : IsCompact (D.subspaceSlice U y₁ ∩ Metric.closedBall x₀ 1) ∧ D.subspaceSlice U y₁ ∩ Metric.closedBall x₀ 1 ⊆ D.X :=
    ⟨(isCompact_closedBall x₀ 1).inter_left (M.cl.inter ((project2 U).closed_of_finiteDimensional.preimage
      (continuous_sub_right y₁))), fun _ k => k.1.1⟩
  have k : ∀ U', U ≤ U' → ∃ a : D.NilpotentConeData, a.K = D.subspaceSlice U y₁ ∩ Metric.closedBall x₀ 1 ∧ ∃ (k : Fin a.m → ℕ)
      (c : Fin a.m → Vec2 D.n ℝ →ₗ[ℝ] ℝ), (∀ j, matrixCentralizer (a.N j) ∈ U' ∧ countable_algebraicClosure_rat (matrixCentralizer (a.N j)) ∈ A.ev w 2) ∧
      (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ V (k j) ⊓ project2 U', c j v = 0) ∧
      ∀ v ∈ V r ⊓ project2 U', v = ∑ j, c j v • countable_algebraicClosure_rat (matrixCentralizer (a.N j)) := fun U' le => by
    have e : ∀ k, project2 (hbStep (V k) ⊓ U') = V k ⊓ project2 U' := fun k => by rw [realSpan_inf, rationalPart_eq_of_defined (hVSpec k)]
    obtain ⟨m, N, k, c, a1, a2, a3⟩ := cn _ r (fun k => hbStep (V k) ⊓ U') s O (fun _ _ u _ v => ⟨hReductionCondition u v.1, v.2⟩)
      (le_bot_iff.1 (realSpan_le_realSpan_iff.1 ((e 0).le.trans (inf_le_left.trans (v0.le.trans bot_le))))) fun i u =>
        ⟨(e _).ge ⟨(hs i u).1.1, realSpan_le_realSpan_iff.2 le (hs i u).1.2⟩, fun n => (hs i u).2.1 ((e _).le n).1, (hs i u).2.2.1⟩
    have hN : ∀ j, countable_algebraicClosure_rat (matrixCentralizer (N j)) ∈ A.ArithmeticComputability (killingBilin D) (twistTerm D x₀) x₀ w 0 := fun j =>
      let ⟨t, t0, u⟩ := (a2 j).2.2.1
      (hs _ (a2 j).1).2.2.2 _ (a2 j).2.1.1 t t0 u
    exact ⟨⟨m, N, _, cp, a1, stabilizer_proj_eq_of_cond_indep M m0 T hN, scaled_adjoint_product_nonneg M m0 T hN hRelation3 ev, rowSchedule M m0 T hN hRelation3 idealUnit hFinite37 cp⟩, rfl, k, c,
      fun j => ⟨(a2 j).2.1.2, (hN j).1⟩, fun j => ⟨(a2 j).1, (a2 j).2.2.2.1, fun v u => (a2 j).2.2.2.2 v ((e _).ge u)⟩,
      fun v u => a3 v ((e _).ge u)⟩
  obtain ⟨a, hASetEq, hACondition, hASpec, a1, a2, a3⟩ := k U le_rfl
  obtain ⟨b, -, -, hBSpec, hBCondition, -, hBConclusion⟩ := k ⊤ le_top
  have nb := Metric.closedBall_mem_nhds x₀ one_pos
  refine ⟨a, b, x₀, (2 : ℝ)⁻¹ • w, ⟨⟨m0, (mem_pp_iff_anti_fixed (mem_periods_of_mem_domain m0)).2 p1⟩, ?_, mulVec_injective (funext fun v => ?_), fun v =>
    (hLeftSpec v).trans ⟨fun u => ?_, fun u => Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (hBCondition j).2) u⟩⟩,
    fun j => (a1 j).imp_right (hLeftSpec _).2, hASetEq.le.trans Set.inter_subset_left, hASetEq.ge ⟨⟨m0, z0⟩, mem_of_mem_nhds nb⟩,
    hASetEq ▸ inter_mem_nhdsWithin _ nb, fun R O' o => (fin _ hACondition hASpec a2 R _ (inter_mem o nb)).mono
      fun y ⟨x, u1, hLeftMem, hRightMem, Y, u4, hComparison, hFinalCondition⟩ => ⟨x, ⟨u1.1, hASetEq.ge ⟨⟨hLeftMem, hRightMem⟩, u1.2⟩⟩, _, hComparison, ?_⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact hRightSpec v
  · rw [hBConclusion v ⟨vr.ge u, mem_realSpan_top⟩]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Datum2.NilpotentConeData.coordVal, isAutomorphism_of_congruence, ← a3 Y u4]
    exact hFinalCondition

end PureShimura2.N.NilpotentOrbitDegeneration
