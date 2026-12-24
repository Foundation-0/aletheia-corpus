/- Reading edition
Combines Poincaré series, cusp limits and Fourier expansion estimates to bound automorphic
forms below near cusps. These bounds yield a finite cusp-neighbourhood cover with
nonvanishing forms.
-/

import P.PureShimura.U.UltrafilterCompactnessAndSeriesLemmas
import P.PureShimura.C.CuspShiftMovedPoints
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.B
open Matrix Complex Filter Topology Metric
open Siegel2 (ex)
open PureShimura2.N (isAutomorphismMatrix movesTo domainAutomorphismProperties BoundedFrobeniusPrime)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain integral_automorph_props)
open PureShimura2.EntrywiseAnalyticAt.Y (doubleCoverPoly mono isAutomorphism_e2_shift rational_action_mul e2_zero3)
variable {D : Datum2}

def DegreeBoundCondition (g : SquareMatrix D.n ℂ) (C : ℝ) (c : ℕ) : Prop := ∀ y ∈ D.X,
  (∀ γ, IsAut2 D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.idx5 (g * domainActionMatrix D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
    (∀ φ ∈ s, ∃ γ, IsAut2 D.L D.y₀ γ ∧ (φ = fun x => D.idx5 (g * domainActionMatrix D γ) x.1) ∧ ‖D.idx5 (g * domainActionMatrix D γ) y‖ ≤ T) →
      (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
abbrev LayeredIndex (M : ℕ) (g : SquareMatrix D.n ℂ) : Type := {φ : D.X → ℂ // ∃ γ ∈ D.level2 M, φ = fun x => D.idx5 (g * domainActionMatrix D γ) x.1}
theorem intCast_map_mul (γ δ : IntGL D.n) : domainActionMatrix D (γ * δ) = domainActionMatrix D γ * domainActionMatrix D δ := HermitianTransfer.B.cast_integral_matrix_mul γ δ
theorem unitBound3 : domainActionMatrix D 1 = 1 := HermitianTransfer.B.cast_integral_matrix_one

theorem tensorEval (cn : ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) (scaleChain : poincareSeriesConvergence) (M : ℕ) {g : SquareMatrix D.n ℂ} {C : ℝ} {c : ℕ} (h : DegreeBoundCondition g C c) :
    ∃ (ι : Type) (G : ι → SquareMatrix D.n ℂ) (i₁ : ι), (∀ y ∈ D.X, D.idx5 (G i₁) y = D.idx5 g y ∧ ∀ i, D.idx5 (G i) y ≠ 0) ∧
      ∀ k, 2 * c + 2 ≤ k → D.IsAutomorphicForm M k (fun y => ∑' i, 1 / D.idx5 (G i) y ^ k) ∧
        ∀ y ∈ D.X, Summable fun i => ‖1 / D.idx5 (G i) y ^ k‖ := by
  choose γ hγ eγ using fun φ : LayeredIndex M g => φ.2
  have ia := fun δ (h : δ ∈ D.level2 M) => (((lv D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.idx5 (g * domainActionMatrix D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (integral_automorph_props (ia δ h)).1 y hy _ ((integral_automorph_props (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((integral_automorph_props (ia δ h)).2.2 y hy).1
  refine ⟨_, fun i => g * domainActionMatrix D (γ i), ⟨_, 1, one_mem _, rfl⟩, fun y hy => ⟨?_, fun i e => ?_⟩, fun k hk => ?_⟩
  · refine (ev _ y hy).trans ?_
    show D.idx5 (g * domainActionMatrix D 1) y = _
    rw [unitBound3, mul_one]
  · have := (h y hy).1 _ (ia _ (hγ i))
    rw [show D.idx5 (g * domainActionMatrix D (γ i)) y = 0 from e, norm_zero, mul_zero] at this
    exact absurd this (by norm_num)
  obtain ⟨s1, s2⟩ := scaleChain D _ (fun i => g * domainActionMatrix D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1
    one_pos).elim fun _ h => (h y rfl).1⟩
  obtain ⟨r, hrSpec2⟩ : ∃ r : ∀ δ ∈ D.level2 M, LayeredIndex M g → LayeredIndex M g, ∀ δ h i, ∀ x ∈ D.X,
      D.idx5 (g * domainActionMatrix D (γ (r δ h i))) x = D.idx5 (g * domainActionMatrix D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, hrSpec2 _ _ _ _ x.2, intCast_map_mul, ← mul_assoc, (co δ' h' _ x.2).2.1, hrSpec2 _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← intCast_map_mul, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.idx5 (g * domainActionMatrix D (γ i)) (act2 δ y) ^ k = D.idx5 (domainActionMatrix D δ) y ^ k * ∑' i, 1 / D.idx5 (g * domainActionMatrix D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.idx5 (g * domainActionMatrix D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, hrSpec2 _ _ _ _ hy, intCast_map_mul, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

theorem val (idealUnit : domainAutomorphismProperties) (cn : ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) (scaleChain : poincareSeriesConvergence) (M : ℕ) {g : SquareMatrix D.n ℂ} {C : ℝ} {c : ℕ} (h : DegreeBoundCondition g C c)
    (a : D.NilpotentConeData) (hg : ∀ z, D.bracket2 D.y₀ * g * D.e2 (a.coordVal z) = D.bracket2 D.y₀ * g) {x : Vec2 D.n ℝ} (hx : x ∈ D.X) :
    ∃ k f l, 0 < k ∧ D.IsAutomorphicForm M k f ∧ l ≠ 0 ∧ ∀ y : ℝ → Vec2 D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.IsAdjointDomainShift (a.coordVal fun _ => I * t) x (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.idx5 (D.e2 (a.coordVal fun _ => I * t)) x ^ k) atTop (𝓝 l) := by
  obtain ⟨ι, G, i₁, h1, h2⟩ := tensorEval cn lv scaleChain M h
  choose p hp using fun i => doubleCoverPoly a (G i) 1 x
  have hp : ∀ i ζ, (p i).eval ζ = D.idx5 (G i * D.e2 (a.coordVal fun _ => ζ)) x := fun i ζ => (hp i ζ).trans (by
    rw [show (ζ • 1 : Fin a.m → ℂ) = fun _ => ζ from funext fun _ => mul_one ζ])
  choose l hl using fun i => ultralimitFiltration (p i)
  have co := fun z y t => (cn D).1 _ (isAutomorphism_e2_shift idealUnit a z) x hx y t
  have ne : ∀ i (ζ : ℂ), 0 ≤ ζ.im → (p i).eval ζ ≠ 0 := fun i ζ hζ => by
    obtain ⟨y, t⟩ := a.pos (fun _ => ζ) (fun _ => hζ) x hx
    rw [hp, (co _ y t).2.1]
    exact mul_ne_zero ((h1 y t.1).2 i) (co _ y t).1
  have rowSchedule : ∀ t : ℝ, 0 ≤ t → ∀ i, ‖((p i).eval (I * t))⁻¹‖ ≤ ‖D.idx5 (G i) x‖⁻¹ := fun t ht i => by
    have := mono ((p i).comp (Polynomial.X * Polynomial.C (t : ℂ))) fun ζ hζ => by
      rw [Polynomial.eval_comp]
      exact ne i _ (by simpa using mul_nonneg ht hζ)
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, zero_mul] at this
    rw [hp i 0, show (a.coordVal fun _ => 0) = 0 by simp [Datum2.NilpotentConeData.coordVal], e2_zero3, mul_one] at this
    rw [norm_inv]
    exact inv_anti₀ (norm_pos_iff.2 ((h1 x hx).2 i)) this
  have nm : ∀ k i, ‖D.idx5 (G i) x‖⁻¹ ^ k = ‖1 / D.idx5 (G i) x ^ k‖ := fun k i => by
    rw [one_div, norm_inv, norm_pow, inv_pow]
  have l1 : l i₁ ≠ 0 := by
    rw [tendsto_nhds_unique (hl i₁) (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      congrArg Inv.inv (show D.idx5 g x = _ from ?_)))]
    · exact inv_ne_zero ((h1 x hx).1 ▸ (h1 x hx).2 i₁)
    · obtain ⟨y, t⟩ := a.pos (fun _ => I * t) (fun _ => by simpa using ht) x hx
      rw [hp, (co _ y t).2.1, (h1 y t.1).1, ← (co _ y t).2.1, Datum2.idx5, Datum2.idx5, ← mul_assoc (D.bracket2 D.y₀), hg]
  obtain ⟨m, hm⟩ := scale2 l (2 * c + 2) (Summable.of_nonneg_of_le (fun _ => by positivity) (fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (le_of_tendsto (hl i).norm ((eventually_ge_atTop 0).mono fun t ht => rowSchedule t ht i))
      _).trans_eq (nm _ i)) ((h2 _ le_rfl).2 x hx)) l1
  obtain ⟨f1, f2⟩ := h2 (2 * c + 2 + m) (Nat.le_add_right _ _)
  refine ⟨_, _, _, by omega, f1, hm, fun y hy => (tendsto_tsum_of_dominated_convergence (f2 x hx)
    (fun i => (hl i).pow _) ((eventually_ge_atTop 0).mono fun t ht i => ?_)).congr'
      ((eventually_ge_atTop 0).mono fun t ht => ?_)⟩
  · rw [norm_pow, ← nm]
    exact pow_le_pow_left₀ (norm_nonneg _) (rowSchedule t ht i) _
  · refine Eq.trans (tsum_congr fun i => ?_) tsum_div_const
    rw [hp, (co _ _ (hy t ht)).2.1, inv_pow, mul_pow, div_div, one_div]

theorem norm_exp_div_two_mul (M : ℕ) (z : ℂ) : ‖ex (z / (2 * M))‖ = Real.exp (-(Real.pi / M * z.im)) := by
  rw [ex, norm_exp, show 2 * (Real.pi : ℂ) * I * (z / (2 * M)) = ((Real.pi / M : ℝ) : ℂ) * (I * z) by push_cast; ring,
    re_ofReal_mul]
  simp

theorem exists_lower_bound_of_tendsto_ne_zero (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties) (cn : ProjectiveThetaImageInvariance) (guardedPhi : SideFactorFamily) {M : ℕ} (M0 : 0 < M) (a : D.NilpotentConeData) {x₀ : Vec2 D.n ℝ}
    (hx : x₀ ∈ D.X) {k f} {l : ℂ} (hf : D.IsAutomorphicForm M k f) (hLNe2 : l ≠ 0)
    (h : ∀ y : ℝ → Vec2 D.n ℝ, (∀ t : ℝ, 0 ≤ t → D.IsAdjointDomainShift (a.coordVal fun _ => I * t) x₀ (y t)) →
      Tendsto (fun t : ℝ => f (y t) / D.idx5 (D.e2 (a.coordVal fun _ => I * t)) x₀ ^ k) atTop (𝓝 l)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, R ≤ (z j).im) → D.IsAdjointDomainShift (a.coordVal z) x y →
      ‖l‖ / 2 * ‖D.idx5 (D.e2 (a.coordVal z)) x‖ ^ k ≤ ‖f y‖ := by
  obtain ⟨η, hEtaPos, O, hOneLeIOne, hThreeLePow, -, H⟩ := guardedPhi D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  obtain ⟨Θ, hThetaProp, e, -⟩ := H k f hf
  have hCoMemO : D.co D.y₀ x₀ ∈ O := hThreeLePow ⟨_, rfl, rfl⟩
  have hContAt := (hThetaProp (0, D.co D.y₀ x₀) ⟨mem_ball_self (Real.exp_pos _), hCoMemO⟩).continuousAt
  have pM : 0 < Real.pi / M := div_pos Real.pi_pos (Nat.cast_pos.2 M0)
  have hExpDecay : Tendsto (fun t : ℝ => Real.exp (-(Real.pi / M * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pM)
  choose! y hy using fun (t : ℝ) (ht : 0 ≤ t) => a.pos (fun _ => I * t) (fun _ => by simpa using ht) x₀ hx
  have v : Θ (0, D.co D.y₀ x₀) = l := by
    refine tendsto_nhds_unique ((hContAt.tendsto.comp ((tendsto_pi_nhds.2 fun _ => ?_ :
      Tendsto (fun (t : ℝ) (_ : Fin a.m) => ex (I * t / (2 * M))) atTop (𝓝 0)).prodMk_nhds tendsto_const_nhds)).congr'
        ((eventually_ge_atTop 0).mono fun t ht => ?_)) (h y hy)
    · exact tendsto_zero_iff_norm_tendsto_zero.2 (hExpDecay.congr fun t => by rw [norm_exp_div_two_mul]; simp)
    · exact eq_div_of_mul_eq (pow_ne_zero _ ((cn D).1 _ (isAutomorphism_e2_shift idealUnit a _) x₀ hx _ (hy t ht)).1)
        (e x₀ hx hCoMemO (fun _ => I * t) _ (fun _ => by simpa using (neg_lt_zero.2 hEtaPos).trans_le ht) (hy t ht))
  have := hContAt.norm.eventually (lt_mem_nhds (show ‖l‖ / 2 < ‖Θ (0, D.co D.y₀ x₀)‖ from v ▸ half_lt_self (norm_pos_iff.2 (v ▸ hLNe2))))
  rw [nhds_prod_eq] at this
  obtain ⟨A, hA, B, hB, AB⟩ := eventually_prod_iff.1 this
  obtain ⟨r, hRPos23, hr⟩ := Metric.eventually_nhds_iff.1 hA
  obtain ⟨R, hRNonneg3, hR⟩ := ((eventually_ge_atTop 0).and (hExpDecay.eventually (gt_mem_nhds hRPos23))).exists
  refine ⟨R, hRNonneg3, ?_⟩
  filter_upwards [(((ch D).1 _ base_point_mem_domain).1 x₀ hx).eventually (hB.and (hOneLeIOne.mem_nhds hCoMemO)), self_mem_nhdsWithin] with x b hX z y hz t
  rw [← e x hX b.2 z y (fun j => (neg_lt_zero.2 hEtaPos).trans_le (hRNonneg3.trans (hz j))) t, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right (AB (hr ?_) b.1).le (by positivity)
  rw [dist_zero_right, pi_norm_lt_iff hRPos23]
  exact fun j => (norm_exp_div_two_mul M _).trans_lt
    ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hz j) pM.le))).trans_lt hR)

theorem comp (idealUnit : domainAutomorphismProperties) (a : D.NilpotentConeData) {z z' : Fin a.m → ℂ} {x x' y} (hx : x ∈ D.X) (t : D.IsAdjointDomainShift (a.coordVal z') x x') :
    D.IsAdjointDomainShift (a.coordVal z) x' y ↔ D.IsAdjointDomainShift (a.coordVal (z + z')) x y := by
  have := rational_action_mul idealUnit hx (isAutomorphism_e2_shift idealUnit a z') t (y' := y) (isAutomorphism_e2_shift idealUnit a z)
  rwa [← (idealUnit D).2.1] at this

def shift (hc : IsClosed D.X) (idealUnit : domainAutomorphismProperties) (a : D.NilpotentConeData) {R : ℝ} (hRNonneg3 : 0 ≤ R) {K : Set (Vec2 D.n ℝ)} (hK : IsCompact K)
    (s : K ⊆ a.K) : D.NilpotentConeData where
  m := a.m
  N := a.N
  K := {y | ∃ x ∈ K, D.IsAdjointDomainShift (a.coordVal fun _ => I * R) x y}
  hCompact2 := ⟨by
    obtain ⟨B, hB⟩ := a.rowSchedule
    have c1 : Continuous (permutationTags : Vec2 D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
    have c2 : Continuous D.complexAdjoint := (HermitianTransfer.B.adLinear D.L ℂ).continuous_of_finiteDimensional.comp c1
    have hContV : Continuous D.bracket2 := (((c2.const_smul I).add (c2.pow 2)).const_smul (2 : ℂ)⁻¹).neg.congr fun _ => rfl
    have hContResidual : Continuous fun p : Vec2 D.n ℝ × Vec2 D.n ℝ => permutationTags p.2 - D.e2 (a.coordVal fun _ => I * R) *ᵥ permutationTags p.1 :=
      (c1.comp continuous_snd).sub (continuous_const.matrix_mulVec (c1.comp continuous_fst))
    have := ((hK.prod (isCompact_closedBall (-∑ j, (R / 2) • fun i => (a.N j i : ℝ)) B)).inter_right
      ((hc.preimage continuous_snd).inter (isClosed_eq ((hContV.comp continuous_snd).matrix_mulVec hContResidual) hContResidual))).image
        continuous_snd
    refine (congrArg IsCompact (Set.ext fun y => ⟨?_, ?_⟩)).mp this
    · rintro ⟨p, ⟨m, t⟩, rfl⟩
      exact ⟨p.1, m.1, t⟩
    · rintro ⟨x, hx, t⟩
      refine ⟨(x, y), ⟨⟨hx, ?_⟩, t⟩, rfl⟩
      rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
      exact hB (fun _ => R) (fun _ => hRNonneg3) x (s hx) y t, fun _ ⟨_, _, t⟩ => t.1⟩
  ind := a.ind
  stabilizer_proj_eq_of_cond_indep := a.stabilizer_proj_eq_of_cond_indep
  pos := a.pos
  rowSchedule := by
    obtain ⟨B, hB⟩ := a.rowSchedule
    refine ⟨B + ‖∑ j, (R / 2) • fun i => (a.N j i : ℝ)‖, fun t ht x' ⟨x, hx, t1⟩ y t2 => ?_⟩
    have hCompStep := (comp idealUnit a (z := fun j => I * t j) (a.hCompact2.2 (s hx)) t1).1 t2
    rw [show ((fun j => I * t j) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * (t j + R : ℝ) from funext fun j => by
      simp [mul_add]] at hCompStep
    refine le_trans (le_of_eq_of_le (congrArg _ ?_) (norm_sub_le _ _)) (add_le_add
      (hB (fun j => t j + R) (fun j => add_nonneg (ht j) hRNonneg3) x (s hx) y hCompStep) le_rfl)
    simp only [add_div, add_smul, Finset.sum_add_distrib]
    abel

theorem finite_cusp_cover_of_inputs (hc : Lie.Comparison2) (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties) (lv : F.CanonicalHeights2) (cn : ProjectiveThetaImageInvariance) (hEmbedding7 : automorphicFormsClosure) (scaleChain : poincareSeriesConvergence) (guardedPhi : SideFactorFamily) (sq : ultrafilterCuspApproach)
    (rational_subspace_slice_result : localSliceParametrization) (cusp_factor_counting_bound_holds : cuspFactorCountingBound) : finiteCover := by
  intro D M P c U y₁ M0 c0 hU
  refine (exists_level {y | y ∈ D.subspaceSlice U y₁ ∧ D.IntegralChangeOfBasis P c y} {a : D.NilpotentConeData | a.K ⊆ D.subspaceSlice U y₁ ∧ (∀ j, matrixCentralizer (a.N j) ∈ U) ∧
    ∃ k f, 0 < k ∧ D.IsAutomorphicForm M k f ∧ ActiveKeysBounded a k f} Datum2.NilpotentConeData.set fun 𝒰 hS => ?_).imp fun 𝒞 h =>
      ⟨h.2.1, fun y a b => h.2.2 y ⟨a, b⟩, h.1⟩
  obtain ⟨a, b, x₀, h, pb, hN, hStepLeft, hStepRight, -, ev⟩ := sq D P c U y₁ 𝒰 c0 hU hS
  obtain ⟨g, C, c', g1, g2⟩ := cusp_factor_counting_bound_holds D b x₀ h pb
  have hx := pb.mem.1
  choose ρ hρ using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((pb.top _).1 (hN j).2)
  obtain ⟨k, f, l, hLBound, hf, hLNe2, hCoeffTendsto⟩ := val idealUnit cn lv scaleChain M g2 a (fun z => by
    refine (congrArg (D.bracket2 D.y₀ * g * D.e2 ·) (funext fun q => ?_)).trans (g1 fun i => ∑ j, z j * ρ j i)
    have : ∀ j, (a.N j q : ℂ) = ∑ i, ρ j i * (b.N i q : ℂ) := fun j => by
      simpa [countable_algebraicClosure_rat, matrixCentralizer] using congrArg ofReal (congrFun (hρ j) q).symm
    simp only [Datum2.NilpotentConeData.coordVal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, this, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm) hx
  obtain ⟨R, hRNonneg3, hRBound⟩ := exists_lower_bound_of_tendsto_ne_zero ch idealUnit cn guardedPhi M0 a hx hf hLNe2 hCoeffTendsto
  have up := fun x hx => a.pos (fun _ => I * R) (fun _ => by simpa using hRNonneg3) x hx
  have co := fun x hx y t => (cn D).1 _ (isAutomorphism_e2_shift idealUnit a fun _ => I * R) x hx y t
  have hNormPos : 0 < ‖D.idx5 (D.e2 (a.coordVal fun _ => I * R)) x₀‖ := (up x₀ hx).elim fun y t => norm_pos_iff.2 (co _ hx y t).1
  have hContOnX : ContinuousOn (D.idx5 (D.e2 (a.coordVal fun _ => I * R))) D.X := by
    obtain ⟨φ, p1, p2⟩ := ((hEmbedding7 D).2.1 (D.e2 (a.coordVal fun _ => I * R))).1
    exact (p1.continuousOn.comp ((ch D).1 _ base_point_mem_domain).1 (Set.mapsTo_image _ _)).congr p2
  obtain ⟨r, hRPos23, hr⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall D.X).mem_iff.1
    (hRBound.and ((hContOnX x₀ hx).norm.eventually (lt_mem_nhds (half_lt_self hNormPos))))
  obtain ⟨-, -, -, -, ws, -⟩ := rational_subspace_slice_result D a U y₁ hU fun j => (hN j).1
  refine ⟨shift (hc _ _ _ D.mem).2.2.2.1 idealUnit a hRNonneg3 (a.hCompact2.1.inter_left (isClosed_closedBall (x := x₀) (ε := r)))
    Set.inter_subset_right, ⟨fun y ⟨x, m, t⟩ => ws _ x y (hStepLeft m.2) t, fun j => (hN j).1, k, f, hLBound, hf, _,
      mul_pos (half_pos (norm_pos_iff.2 hLNe2)) (pow_pos (half_pos hNormPos) k), fun x' ⟨x, m, t⟩ (z : Fin a.m → ℂ) y
        (hz : ∀ j : Fin a.m, 0 ≤ (z j).im) (t' : D.IsAdjointDomainShift (a.coordVal z) x' y) => (?_ : _ * ‖D.idx5 (D.e2 (a.coordVal z)) x'‖ ^ k ≤ _)⟩,
    mem_of_superset (ev R _ (closedBall_mem_nhds x₀ hRPos23)) fun y ⟨x, m, t, ht, tr⟩ => ?_⟩
  · have hX := a.hCompact2.2 m.2
    obtain ⟨n1, hrSpec⟩ := hr ⟨m.1, hX⟩
    refine le_trans ?_ (n1 _ y (fun j => by simpa using hz j) ((comp idealUnit a (z := z) hX t).1 t'))
    rw [(idealUnit D).2.1 a z fun _ => I * R, (co x hX x' t).2.1 (D.e2 (a.coordVal z)), norm_mul, mul_pow, mul_assoc, mul_comm (_ ^ k)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hNormPos).le hrSpec.le k)
      (pow_nonneg (norm_nonneg _) k)) (half_pos (norm_pos_iff.2 hLNe2)).le
  · obtain ⟨x', t'⟩ := up x (a.hCompact2.2 m.2)
    refine ⟨fun j => t j - R, fun j => sub_nonneg.2 (ht j), x', ⟨x, m, t'⟩,
      (comp idealUnit a (z := fun j => I * (t j - R : ℝ)) (a.hCompact2.2 m.2) t').2 ?_⟩
    rwa [show ((fun j => I * (t j - R : ℝ)) + fun _ => I * R : Fin a.m → ℂ) = fun j => I * t j from funext fun j => by
      simp [mul_sub]]

theorem uniform_genus_bound_of_auxiliaries (sq : ultrafilterCuspApproach) : UniformGenusBound := fun D P c c0 =>
  (exists_level {y | D.IntegralChangeOfBasis P c y} Set.univ Datum2.NilpotentConeData.set fun 𝒰 hS => by
    obtain ⟨a, -, x₀, -, -, -, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0 ⟨base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩
      (mem_of_superset hS fun y h => ⟨⟨h.1, L.mem_realSpan_top⟩, h⟩)
    exact ⟨a, trivial, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩).imp
      fun _ h => h.2

end PureShimura2.EntrywiseAnalyticAt.B
