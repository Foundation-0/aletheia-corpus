/- Reading edition
Shows that complexified real matrix exponentials have the expected strict derivative at
zero and combines this with analyticity to prove nearby domain points are small
exponential translates within a subspace.
-/

import P.PureShimura.E.ExponentialAndLocalTransitivityInputs
import P.PureShimura.E.ExponentialAdjointAutomorphisms

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace PureShimura2.N.LocalExponentialSurjectivity
open Matrix Filter Topology PureShimura2.Datum2 NormedSpace PureShimura2.L
open Complex hiding exp

theorem change_support_weight_bound {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (c : 𝔸 →ₗ[ℝ] F) :
    HasStrictFDerivAt (fun z => c (exp (a z))) (c ∘ₗ a).toContinuousLinearMap 0 := by
  have h : HasStrictFDerivAt exp (1 : 𝔸 →L[ℝ] 𝔸) (a.toContinuousLinearMap 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  exact c.toContinuousLinearMap.hasStrictFDerivAt.comp 0 (h.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)
def realToComplexMatrix (n : ℕ) : SquareMatrix n ℝ →ₗ[ℝ] hasGraphSizeBound n where
  toFun A := A.map ofReal
  map_add' _ _ := funext₂ fun _ _ => ofReal_add _ _
  map_smul' _ _ := funext₂ fun _ _ => ofReal_mul _ _
section
open scoped Matrix.Norms.Operator
theorem hKey7 {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] SquareMatrix n ℝ) :
    HasStrictFDerivAt (fun z => realToComplexMatrix n (exp (a z))) (realToComplexMatrix n ∘ₗ a).toContinuousLinearMap 0 := change_support_weight_bound a (realToComplexMatrix n)
theorem map_ofReal_exp {n : ℕ} (A : SquareMatrix n ℝ) : (exp A).map ofReal = exp (A.map ofReal) :=
  map_exp (ofRealHom.mapMatrix (m := Fin n)) (continuous_id.matrix_map continuous_ofReal) A
end

theorem exists_finite_valuation_conditions {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] SquareMatrix n ℝ)
    (b : E →ₗ[ℝ] Vec2 n ℂ) {Φ : hasGraphSizeBound n → Vec2 n ℂ} {g : hasGraphSizeBound n} (e1 : realToComplexMatrix n (exp (a 0)) = g) (hAnalytic2 : AnalyticAt ℂ Φ g)
    (s : ∀ ξ, ∃ p, fderiv ℂ Φ g (realToComplexMatrix n (a p)) + b p = ξ) : Tendsto (fun p => realToComplexMatrix n (exp (a p))) (𝓝 0) (𝓝 g) ∧
      ∀ U ∈ 𝓝 (0 : E), (fun p => Φ (realToComplexMatrix n (exp (a p))) + b p) '' U ∈ 𝓝 (Φ g) := by
  subst e1
  have k := hKey7 a
  have := FiniteDimensional.complete ℝ E
  have d : HasStrictFDerivAt (fun p => Φ (realToComplexMatrix n (exp (a p))) + b p) _ 0 :=
    ((hAnalytic2.hasStrictFDerivAt.restrictScalars ℝ).comp 0 k).add b.toContinuousLinearMap.hasStrictFDerivAt
  refine ⟨k.continuousAt.tendsto, fun U u => ?_⟩
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 s)
  rw [b.map_zero, add_zero] at e
  rw [← e]
  exact image_mem_map u

section
variable {D : Datum2} {y : Vec2 D.n ℝ} (hy : y ∈ D.X)
include hy
theorem weight_polynomial_matrix_bound : D.pm y * D.complexAdjoint y = -I • D.pm y := by
  have hCubeNeg : D.complexAdjoint y ^ 3 = -D.complexAdjoint y := ad_complex_cube (connectedComponentIn_subset _ _ hy)
  rw [pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, hCubeNeg, ← pow_two, smul_comm (-I), smul_sub (-I), smul_smul,
    neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
theorem two_pow_mono : D.pm y * (1 - D.pm y) = 0 := by
  nth_rw 2 [pm]
  rw [mul_sub, mul_one, mul_smul_comm, mul_sub, mul_smul_comm, pow_two, ← mul_assoc, weight_polynomial_matrix_bound hy, smul_mul_assoc, weight_polynomial_matrix_bound hy, smul_smul,
    smul_smul, ← sub_smul, smul_smul, neg_mul_neg, mul_neg, I_mul_I]
  norm_num
theorem hStep16 {s : Vec2 D.n ℝ} {ξ : Vec2 D.n ℂ} (e : monoElt D ℝ y (((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im) - s) = 0) :
    D.pm y *ᵥ ξ = D.pm y *ᵥ permutationTags s := by
  have hTagsSub : ∀ u v : Vec2 D.n ℝ, permutationTags (u - v) = permutationTags u - permutationTags v := fun u v => funext fun _ => ofReal_sub _ _
  have e2 := congrArg (fun v => D.pm y *ᵥ permutationTags v) e
  have hTagsReIm : permutationTags (fun i => (ξ i).re) = ξ - I • permutationTags fun i => (ξ i).im := funext fun i =>
    eq_sub_of_add_eq ((congrArg (_ + ·) (mul_comm _ _)).trans (re_add_im (ξ i)))
  have hPmAd : ∀ v, D.pm y *ᵥ permutationTags (ad D.L ℝ y *ᵥ v) = -I • D.pm y *ᵥ permutationTags v := fun v => by
    rw [complexify_mulVec2, ← ad_complexify, mulVec_mulVec, ← smul_mulVec, ← weight_polynomial_matrix_bound hy, complexAdjoint]
  simp only [monoElt] at e2
  rwa [hPmAd, show permutationTags (0 : Vec2 D.n ℝ) = 0 from rfl, mulVec_zero, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero), hTagsSub, hTagsSub,
    mulVec_sub, mulVec_sub, hPmAd, hTagsReIm, mulVec_sub, mulVec_smul, neg_smul, sub_neg_eq_add, sub_add_cancel, sub_eq_zero] at e2
theorem inj (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties) {x x' : Vec2 D.n ℝ} (hx : x ∈ D.X) (hx' : x' ∈ D.X) {η : Vec2 D.n ℂ}
    (e : D.co y x' + (1 - D.pm y) *ᵥ η = D.co y x) : x = x' := by
  have c2 := ((ch D).1 y hy).2
  obtain ⟨-, a1, -, a2⟩ := (idealUnit D).2.2 y hy
  have hPmCongr := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, (c2 _ hx').1, (c2 x hx).1, mulVec_mulVec, two_pow_mono hy, zero_mulVec, add_zero] at hPmCongr
  have t : D.IsAdjointDomainShift (D.co y x') y x := by rw [hPmCongr]; exact (c2 x hx).2.1
  exact (a2 _ _ ((idealUnit D).1 _ (a1 _ (c2 _ hx').1)) (c2 _ hx').2.1).1 x t
theorem sigma_equivariant (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties) (Z : Vec2 D.n ℝ) {ξ : Vec2 D.n ℂ} (h : isAutomorphismMatrix D ((exp (ad D.L ℝ Z)).map ofReal) →
    ∃ y' ∈ Set.univ, movesTo D ((exp (ad D.L ℝ Z)).map ofReal) y y' ∧ D.co y y' = ξ) : D.co y (exp (ad D.L ℝ Z) *ᵥ y) = ξ := by
  have A : isAutomorphismMatrix D ((exp (ad D.L ℝ Z)).map ofReal) := by
    rw [map_ofReal_exp, ← ad_complexify]; exact ⟨isUnit_det_of_right_inverse (exp_mul_exp_neg _), exp_ad_intertwines_ad _⟩
  obtain ⟨y', -, t1, t2⟩ := h A
  rw [(((idealUnit D).2.2 y hy).2.2.2 _ y' A t1).1 _ ⟨((ch D).2 Z).2 y hy, by rw [complexify_mulVec2, sub_self, mulVec_zero]⟩, t2]
end

theorem eventually_exists_small_exp_ad_mulVec (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties) (relfinrank_bounds_of_orbit_card : AdaptedValuationEstimates) (D : Datum2) (S : Submodule ℝ (Vec2 D.n ℝ)) {y} (hy : y ∈ D.X)
    (h : ∀ v, ∃ s ∈ S, monoElt D ℝ y (v - s) = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y := by
  obtain ⟨Φ, hAnalytic2, hPhiSpec, o⟩ := relfinrank_bounds_of_orbit_card D y hy y hy
  obtain ⟨a, ha⟩ : ∃ a : S × Vec2 D.n ℂ →ₗ[ℝ] SquareMatrix D.n ℝ, ∀ p, a p = ad D.L ℝ p.1 :=
    ⟨adLinear D.L ℝ ∘ₗ S.subtype ∘ₗ LinearMap.fst ℝ _ _, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : S × Vec2 D.n ℂ →ₗ[ℝ] Vec2 D.n ℂ, ∀ p, b p = (1 - D.pm y) *ᵥ p.2 :=
    ⟨(1 - D.pm y).mulVecLin.restrictScalars ℝ ∘ₗ LinearMap.snd ℝ _ _, fun _ => rfl⟩
  have e1 : realToComplexMatrix D.n (exp (a 0)) = (1 : SquareMatrix D.n ℂ) := by
    rw [map_zero, NormedSpace.exp_zero]; exact Matrix.map_one _ ofReal_zero ofReal_one
  obtain ⟨t, u⟩ := exists_finite_valuation_conditions a b e1 hAnalytic2 fun ξ => by
    obtain ⟨s, hs, e⟩ := h ((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im)
    refine ⟨(⟨s, hs⟩, ξ), ?_⟩
    rw [ha, hb, show realToComplexMatrix D.n (ad D.L ℝ s) = ad D.L ℂ (permutationTags s) from (ad_complexify s).symm, hPhiSpec _ rfl, ← hStep16 hy e, sub_mulVec, one_mulVec,
      add_sub_cancel]
  have q : ∀ᶠ p in 𝓝 (0 : S × Vec2 D.n ℂ), D.co y (exp (ad D.L ℝ p.1) *ᵥ y) = Φ (realToComplexMatrix D.n (exp (a p))) :=
    (t.eventually (o _ univ_mem)).mono fun p hp => by
      rw [ha] at hp ⊢
      exact sigma_equivariant hy ch idealUnit _ hp
  have z : Φ (1 : SquareMatrix D.n ℂ) = D.co y y := by
    rw [← e1, ← q.self_of_nhds, Prod.fst_zero, ZeroMemClass.coe_zero, ad_zero, NormedSpace.exp_zero, one_mulVec]
  replace u := u _ (q.and (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖(0 : S)‖ < ε by simpa using ε0)))
  rw [z] at u
  filter_upwards [((ch D).1 y hy).1 y hy u, self_mem_nhdsWithin] with x hx hWithin7
  obtain ⟨p, ⟨x1, hPMem⟩, hPEq⟩ := hx
  exact ⟨p.1, p.1.2, hPMem, inj hy ch idealUnit hWithin7 (((ch D).2 p.1).2 y hy) (η := p.2) (by rw [x1, ← hb]; exact hPEq)⟩

theorem main_reduction2 : LocalTransitivityReduction := by
  intro ch idealUnit relfinrank_bounds_of_orbit_card _ D S h
  refine ⟨fun y hy ε => eventually_exists_small_exp_ad_mulVec ch idealUnit relfinrank_bounds_of_orbit_card D S hy (h y hy), fun p hp x hx y hy =>
    isPreconnected_connectedComponentIn.induction₂' (fun x y => p x → p y) (fun x hx => ?_)
      (fun _ _ _ _ _ _ a b => b ∘ a) hx hy⟩
  filter_upwards [eventually_exists_small_exp_ad_mulVec ch idealUnit relfinrank_bounds_of_orbit_card D S hx (h x hx) one_pos, self_mem_nhdsWithin] with y ⟨Z, z, _, e⟩ hNear5
  refine ⟨fun a => e ▸ hp x hx Z z a, fun a => ?_⟩
  have := hp y hNear5 _ (neg_mem z) a
  rwa [e, mulVec_mulVec, ad_neg, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec] at this

end PureShimura2.N.LocalExponentialSurjectivity
