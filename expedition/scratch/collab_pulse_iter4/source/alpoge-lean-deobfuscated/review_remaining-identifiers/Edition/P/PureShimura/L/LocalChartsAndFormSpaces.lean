/- Reading edition
Introduces local algebraic charts extending weighted forms analytically, defines the
submodules of level M weight k forms and cuspidal forms, and assembles finiteness
consequences.
-/

import P.PureShimura.T.TransportOfCuspDataByGroup
import P.PureShimura.G.GradedFunctionAtlasesAndProjectiveEmbedding

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.Y
open Matrix Complex Filter Topology Metric
open Siegel2 (ex)
open PureShimura2.N (isAutomorphismMatrix movesTo domainAutomorphismProperties BoundedFrobeniusPrime)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain integral_automorph_props)

structure LocalChartData2 (D : Datum2) (M : ℕ) (S : Set (Vec2 D.n ℝ)) (N : ℕ) where
  K : Set (Fin N → ℂ)
  O : Set (Fin N → ℂ)
  G : Set (Fin N → ℂ)
  π : (Fin N → ℂ) → Vec2 D.n ℝ
  l : (Fin N → ℂ) → ℂ
  k : ℕ
  f : Vec2 D.n ℝ → ℂ
  ε : ℝ
  top : IsCompact K ∧ IsOpen O ∧ K ⊆ O ∧ O ⊆ closure G ∧ ∀ p ∈ G, l p ≠ 0 ∧ π p ∈ S
  ext : ∀ k f, D.IsAutomorphicForm M k f → ∃ F, AnalyticOnNhd ℂ F O ∧ (∀ p ∈ G, F p = l p ^ k * f (π p)) ∧ (BoundedEquationFamily D k f → ∀ p ∈ O \ G, F p = 0)
  low : 0 < k ∧ D.IsAutomorphicForm M k f ∧ 0 < ε ∧ ∀ p ∈ K ∩ G, ε ≤ ‖l p ^ k * f (π p)‖
variable {D : Datum2} {M N : ℕ} {S : Set (Vec2 D.n ℝ)}
def LocalChartData2.IsRepresented (c : LocalChartData2 D M S N) (x : Vec2 D.n ℝ) : Prop :=
  ∃ p ∈ c.K ∩ c.G, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ k f, D.IsAutomorphicForm M k f → f x = μ ^ k * f (c.π p)

theorem exists_localChartData_isRepresented (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties) (hbMem : PureShimura2.N.AdaptedValuationEstimates) (rational_subspace_slice_result : localSliceParametrization) (overflow_le_bucket_capacity : F.SpecialLieStructure) (cn : ProjectiveThetaImageInvariance) (guardedPhi : SideFactorFamily) (M0 : 0 < M) (a : D.NilpotentConeData) {U x₀}
    (h : D.TorsionMatrixCompatibility U x₀) (hN : ∀ j, matrixCentralizer (a.N j) ∈ U) {k₀ f₀} (hK6 : 0 < k₀) (hf : D.IsAutomorphicForm M k₀ f₀) (lw : ActiveKeysBounded a k₀ f₀)
    (e1 : D.subspaceSlice U x₀ = S) (e2 : D.hFinMod U x₀ = N) : ∃ c : LocalChartData2 D M S N, ∀ᶠ x in 𝓝[S] x₀, x ∈ a.K → ∀ z y,
      (∀ j, 0 ≤ (z j).im) → D.IsAdjointDomainShift (a.coordVal z) x y → c.IsRepresented y := by
  obtain ⟨k, ξ, s1, s2, hIterates, hMore⟩ := rational_subspace_slice_result D a U x₀ h hN
  subst e1
  obtain rfl := s1.trans e2
  have hx := h.1
  obtain ⟨η, hEtaPos, O, hO3, x1, hX1Bound, hCubicBound⟩ := guardedPhi D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  have sl : ∀ s : Fin k → ℂ, ∑ i, s i • ξ i ∈ D.slice U x₀ := fun s => sum_mem fun i _ => Submodule.smul_mem _ _ (s2 i)
  have pp : ∀ s : Fin k → ℂ, D.pm x₀ *ᵥ ∑ i, s i • ξ i = ∑ i, s i • ξ i := fun s => by
    obtain ⟨v, e⟩ := (sl s).2
    rw [← e, mulVecLin_apply, mulVec_mulVec]; exact congrArg (· *ᵥ v) (PureShimura2.N.ComplexStructureProjections.minusProj_idempotent (PureShimura2.N.ComplexStructureProjections.ResidueVector hx))
  have ga : ∀ s : Fin k → ℂ, isAutomorphismMatrix D (D.e2 (∑ i, s i • ξ i)) := fun s => (idealUnit D).1 _ (((idealUnit D).2.2 _ hx).2.1 _ (pp s))
  have t0 : movesTo D (D.e2 (∑ i, (0 : Fin k → ℂ) i • ξ i)) x₀ x₀ := ⟨hx, by simp [e2_zero3]⟩
  obtain ⟨-, -, hEquivariant⟩ := sigma_equivariant idealUnit hbMem hx (HasPolynomialCoordinates.e2 (D := D) (HasPolynomialCoordinates.padded_tensor_map_iff (vector_mem_analyticAt_iff.2 (analyticAt_id (z := 0))) ξ)) ga t0
  obtain ⟨xs, hxs⟩ : ∃ xs : (Fin k → ℂ) → Vec2 D.n ℝ, ∀ s, chosenPoint x₀ (D.e2 (∑ i, s i • ξ i)) = xs s := ⟨_, fun _ => rfl⟩
  simp only [id, hxs] at hEquivariant
  have hEventually : ∀ᶠ s in 𝓝 0, xs s ∈ D.subspaceSlice U x₀ ∧ movesTo D (D.e2 (∑ i, s i • ξ i)) x₀ (xs s) :=
    ((tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (f := fun s : Fin k → ℂ => ∑ i, s i • ξ i) (by fun_prop) 0 _
      (by simp [coeff_monomial_sum_of_not_mem]), Eventually.of_forall pp⟩).eventually
        ((((ch D).1 _ hx).2 _ hx).2.2.2 _ self_mem_nhdsWithin)).mono fun s ⟨x, m, e⟩ => by
      have t : movesTo D (D.e2 (∑ i, s i • ξ i)) x₀ x := e ▸ (((ch D).1 _ hx).2 _ m).2.1
      rw [← hxs, chosenPoint_eq idealUnit hx (ga s) t]
      exact ⟨((overflow_le_bucket_capacity D U x₀ h).2.2.2.2.2.1 x m).2 (e ▸ sl s), t⟩
  obtain ⟨r, hRPos, hr⟩ := eventually_nhds_iff_ball.1 (hEventually.and (hEquivariant.eventually_analyticAt.and (hEquivariant.continuousAt.eventually_mem
    (hO3.mem_nhds (x1 ⟨_, rfl, by rw [← hxs, chosenPoint_eq idealUnit hx (ga 0) t0]⟩)))))
  have hExpLt : Real.exp (Real.pi * (η / 2) / M) < Real.exp (Real.pi * η / M) := by
    have := Real.pi_pos
    gcongr; linarith
  have hOneLeExp : 1 ≤ Real.exp (Real.pi * (η / 2) / M) := Real.one_le_exp (by positivity)
  have hUniformQ := fun q => im_gt_of_mem_ball M0 (m := a.m) (η := η) (q := q)
  have hExpPos := Real.exp_pos (Real.pi * η / M)
  generalize Real.exp (Real.pi * η / M) = ρ at hCubicBound hExpLt hUniformQ hExpPos
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ r = δ * ρ := ⟨r / ρ, by positivity, by field_simp⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin (a.m + k) → ℂ) → Fin a.m → ℂ, q = fun (p : Fin (a.m + k) → ℂ) j => p (Fin.castAdd k j) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = fun (p : Fin (a.m + k) → ℂ) (j : Fin k) => (δ : ℂ) * p (Fin.natAdd a.m j) := ⟨_, rfl⟩
  have hQMapsBall : ∀ p ∈ ball 0 ρ, q p ∈ ball 0 ρ := fun p m => mem_ball_zero_iff.2 ((pi_norm_lt_iff hExpPos).2 fun j =>
    hq ▸ (norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m))
  have bs := fun p (m : p ∈ ball 0 ρ) => hr (s p) (mem_ball_zero_iff.2 ((pi_norm_lt_iff hRPos).2 fun j => by
    rw [hs, norm_mul, norm_real, Real.norm_of_nonneg δ0.le]
    exact mul_lt_mul_of_pos_left ((norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m)) δ0))
  have tr := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) => movesTo_movedPoint (hX1Bound _ (bs p m.1).1.1.1 (bs p m.1).2.2
    (fun j => size2 M (q p j)) fun j => hUniformQ _ (hQMapsBall p m.1) (m.2 j))
  have ne := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) =>
    ((cn D).1 _ (isAutomorphism_e2_shift idealUnit a _) _ (bs p m.1).1.1.1 _ (tr p m)).1
  have pj : ∀ i p, AnalyticAt ℂ (fun p : Fin (a.m + k) → ℂ => p i) p := fun i p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt p
  have hQAnalytic : ∀ p, AnalyticAt ℂ q p := fun p => hq ▸ analyticAt_pi_iff.2 fun j => pj _ p
  have as : ∀ p, AnalyticAt ℂ s p := fun p => hs ▸ analyticAt_pi_iff.2 fun j => analyticAt_const.mul (pj _ p)
  have ex' : ∀ k f, D.IsAutomorphicForm M k f → ∃ F, (AnalyticOnNhd ℂ F (ball 0 ρ) ∧ (∀ p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p =
      (D.idx5 (D.e2 (a.coordVal fun j => size2 M (q p j))) (xs (s p)))⁻¹ ^ k * f (chosenPoint (xs (s p)) (D.e2 (a.coordVal fun j => size2 M (q p j))))) ∧
      (BoundedEquationFamily D k f → ∀ p ∈ ball 0 ρ \ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p = 0)) ∧ ∀ p ∈ ball 0 ρ, ∀ z y, (∀ j, -η < (z j).im) →
        (q p = fun j => ex (z j / (2 * M))) → D.IsAdjointDomainShift (a.coordVal z) (xs (s p)) y →
          F p * D.idx5 (D.e2 (a.coordVal z)) (xs (s p)) ^ k = f y := fun k f hf => by
    obtain ⟨Θ, b1, b2, hThetaBound⟩ := hCubicBound k f hf
    refine ⟨Θ ∘ fun p => (q p, D.co D.y₀ (xs (s p))), ⟨fun p m => ?_, fun p m => ?_, fun c p m =>
      hThetaBound c (q p, _) ⟨hQMapsBall p m.1, (bs p m.1).2.2⟩ (by_contra fun n => m.2 ⟨m.1, not_exists.1 n⟩)⟩, fun p m z y hz e t => ?_⟩
    · exact (b1 _ (Set.mk_mem_prod (hQMapsBall p m) (bs p m).2.2)).comp_of_eq ((hQAnalytic p).prod ((bs p m).2.1.comp (as p))) rfl
    · rw [Function.comp_apply, ← b2 _ (bs p m.1).1.1.1 (bs p m.1).2.2 (fun j => size2 M (q p j)) _
        (fun j => hUniformQ _ (hQMapsBall p m.1) (m.2 j)) (tr p m), inv_pow, mul_comm,
        mul_inv_cancel_right₀ (pow_ne_zero _ (ne p m))]
      simp only [ex_logCoord_eq M0 (m.2 _)]
    · rw [Function.comp_apply, e]; exact b2 _ (bs p m).1.1.1 (bs p m).2.2 z y hz t
  obtain ⟨F₀, ⟨f1, f2, -⟩, hF0Prop⟩ := ex' _ _ hf
  obtain ⟨ε, ε0, lw⟩ := lw
  obtain ⟨B, b, hBBound, hB⟩ := exists_polynomial_bound_e2 a cn
  have hPowPos : 0 < (B * (1 + η) ^ b + 1) ^ k₀ := by positivity
  have hClosedSub := closedBall_subset_ball (x := (0 : Fin (a.m + k) → ℂ)) hExpLt
  refine ⟨⟨closedBall 0 _ ∩ F₀ ⁻¹' {w | ε / (B * (1 + η) ^ b + 1) ^ k₀ ≤ ‖w‖}, _, _, _, _, k₀, f₀, _,
    ⟨(isCompact_closedBall _ _).of_isClosed_subset ((f1.continuousOn.mono hClosedSub).preimage_isClosed_of_isClosed
      isClosed_closedBall (isClosed_le continuous_const continuous_norm)) Set.inter_subset_left, isOpen_ball,
      Set.inter_subset_left.trans hClosedSub, fun p m => ?_, fun p m => ⟨inv_ne_zero (ne p m), hIterates _ _ _ (bs p m.1).1.1 (tr p m)⟩⟩,
    fun k f hf => (ex' k f hf).imp fun _ => And.left, hK6, hf, div_pos ε0 hPowPos, fun p m => f2 p m.2 ▸ m.1.2⟩, ?_⟩
  · have t := (linearCombo p 1).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine mem_closure_of_tendsto t ?_
    filter_upwards [t.eventually (isOpen_ball.mem_nhds m), eventually_all.2 fun j => eventually_add_ne_zero_punctured (p j)] with u a b
    exact ⟨a, fun j => by simpa [hq] using b _⟩
  filter_upwards [hMore _ (ball_mem_nhds 0 (lt_min (half_pos hEtaPos) δ0))] with x ⟨w, hw, t1⟩ hNear6 z y hz t2
  obtain ⟨hWLtLeft, hWLtRight⟩ := lt_min_iff.1 (mem_ball_zero_iff.1 hw)
  replace hWLtLeft := (norm_fst_le w).trans_lt hWLtLeft
  have hImLower : ∀ j, -(η / 2) < ((z + w.1) j).im := fun j => by
    have := (abs_lt.1 (((abs_im_le_norm _).trans (norm_le_pi_norm w.1 j)).trans_lt hWLtLeft)).1
    rw [Pi.add_apply, add_im]; linarith [hz j]
  obtain ⟨p, hp⟩ : ∃ p, p = Fin.append (fun j => ex ((z + w.1) j / (2 * M))) fun j => w.2 j / δ := ⟨_, rfl⟩
  have p1 : q p = fun j => ex ((z + w.1) j / (2 * M)) := by simp only [hq, hp, Fin.append_left]
  have p2 : s p = w.2 := by simp only [hs, hp, Fin.append_right, mul_div_cancel₀ _ (ofReal_ne_zero.2 δ0.ne')]
  have hPClosed : p ∈ closedBall 0 (Real.exp (Real.pi * (η / 2) / M)) := mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 (Fin.addCases (fun j => by
      rw [hp, Fin.append_left]; exact ((norm_ex_lt_exp_iff_im_gt M0 _).2 (hImLower j)).le) fun j => by
      rw [hp, Fin.append_right, norm_div, norm_real, Real.norm_of_nonneg δ0.le]
      exact (div_le_one_of_le₀ (((norm_le_pi_norm w.2 j).trans (norm_snd_le w)).trans hWLtRight.le) δ0.le).trans hOneLeExp))
  have hPMem : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0} := ⟨hClosedSub hPClosed, fun j => by rw [p1]; exact exp_ne_zero _⟩
  obtain ⟨⟨⟨hPBall, -⟩, hQNonzero⟩, -⟩ := bs p hPMem.1
  rw [← p2, ← rational_action_mul idealUnit hx (ga _) hQNonzero (isAutomorphism_e2_shift idealUnit a _)] at t1
  have hReach : D.IsAdjointDomainShift (a.coordVal (z + w.1)) (xs (s p)) y := by
    have := (rational_action_mul idealUnit hPBall (isAutomorphism_e2_shift idealUnit a _) t1 (isAutomorphism_e2_shift idealUnit a z)).1 t2
    rwa [← (idealUnit D).2.1] at this
  have hImGtNegEta : ∀ j, -η < ((z + w.1) j).im := fun j => by linarith [hImLower j]
  refine ⟨p, ⟨⟨hPClosed, (div_le_iff₀ hPowPos).2 ?_⟩, hPMem⟩, _, mul_ne_zero (inv_ne_zero (ne p hPMem))
    ((cn D).1 _ (isAutomorphism_e2_shift idealUnit a _) _ hPBall _ hReach).1, fun k f hf => ?_⟩
  · have := lw x hNear6 z y hz t2
    rw [← hF0Prop p hPMem.1 _ y hImGtNegEta p1 hReach, (idealUnit D).2.1, ((cn D).1 _ (isAutomorphism_e2_shift idealUnit a _) _ hPBall _ t1).2.1, norm_mul, norm_pow, norm_mul,
      mul_pow, mul_comm (_ ^ k₀), ← mul_assoc] at this
    refine (le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 ((cn D).1 _ (isAutomorphism_e2_shift idealUnit a _) _ t1.1 _ t2).1) _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ _ hPBall).trans ?_) _) (norm_nonneg _))
    exact le_add_of_le_of_nonneg (by gcongr; linarith) zero_le_one
  · obtain ⟨F, ⟨-, g2, -⟩, hComp10⟩ := ex' k f hf
    rw [← hComp10 p hPMem.1 _ y hImGtNegEta p1 hReach, g2 p hPMem, mul_pow, mul_right_comm]

def modularFormSpace (homogeneous4 : automorphicFormsClosure) (D : Datum2) (M k : ℕ) : Submodule ℂ (Vec2 D.n ℝ → ℂ) where
  carrier := {f | D.IsAutomorphicForm M k f}
  add_mem' a b := (homogeneous4 D).1.elim fun 𝓜 h => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.add_apply, Pi.add_apply, a.2 γ g y m, b.2 γ g y m, mul_add]⟩
  zero_mem' := (homogeneous4 D).1.elim fun 𝓜 h => ⟨(h _).1 (zero_mem _), fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := (homogeneous4 D).1.elim fun 𝓜 h => ⟨(h _).1 (𝓜.smul_mem ((h _).2 a.1) c), fun γ g y m => by
    rw [Pi.smul_apply, Pi.smul_apply, a.2 γ g y m, mul_smul_comm]⟩
def exists_complexification (D : Datum2) (k : ℕ) : Submodule ℂ (Vec2 D.n ℝ → ℂ) where
  carrier := {f | ∀ γ, IsAut2 D.L D.y₀ γ → BoundedEquationFamily D k (certificateBoxes D γ k f)}
  add_mem' a b γ g c x hx j y h := by
    simpa only [certificateBoxes, Pi.add_apply, add_div, add_zero] using (a γ g c x hx j y h).add (b γ g c x hx j y h)
  zero_mem' γ _ c x _ j y _ := by simpa only [certificateBoxes, Pi.zero_apply, zero_div] using tendsto_const_nhds
  smul_mem' r _ a γ g c x hx j y h := by
    simpa only [certificateBoxes, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_zero] using (a γ g c x hx j y h).const_mul r
theorem mul_homogeneousCoefficients (homogeneous4 : automorphicFormsClosure) {k k' f f'} (a : D.IsAutomorphicForm M k f) (b : D.IsAutomorphicForm M k' f') : D.IsAutomorphicForm M (k + k') (f * f') :=
  (homogeneous4 D).1.elim fun 𝓜 h => ⟨(h _).1 (mul_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.mul_apply, Pi.mul_apply, a.2 γ g y m, b.2 γ g y m, pow_add, mul_mul_mul_comm]⟩
theorem pow_homogeneousCoefficients (homogeneous4 : automorphicFormsClosure) {k f} (a : D.IsAutomorphicForm M k f) (d : ℕ) : D.IsAutomorphicForm M (k * d) (f ^ d) :=
  (homogeneous4 D).1.elim fun 𝓜 h => ⟨(h _).1 (pow_mem ((h _).2 a.1) d), fun γ g y m => by
    rw [Pi.pow_apply, Pi.pow_apply, a.2 γ g y m, mul_pow, pow_mul]⟩
theorem bounded_of_mem_cuspidal (cn : ProjectiveThetaImageInvariance) {k f} (h : f ∈ exists_complexification D k) : BoundedEquationFamily D k f := fun a x hx j y hy => by
  have i : IsAut2 D.L D.y₀ 1 := ⟨fun x => by simp, by rw [funext arithmeticAction_one5]; exact Set.image_id' _⟩
  refine (h 1 i a x hx j y hy).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  obtain ⟨n, c, -⟩ := (cn D).1 _ (integral_automorph_props i).1 _ (hy t ht).1 _ ((integral_automorph_props i).2.2 _ (hy t ht).1)
  have := c (domainActionMatrix D 1)
  rw [show domainActionMatrix D 1 * domainActionMatrix D 1 = domainActionMatrix D 1 from (L.cast_integral_matrix_mul 1 1).symm.trans (by rw [mul_one]; rfl), arithmeticAction_one5] at this
  beta_reduce
  rw [certificateBoxes, arithmeticAction_one5, ← mul_left_cancel₀ n ((mul_one _).trans this), one_pow, div_one]

theorem local_chart_assembly_holds : frameCoverFromInputs := by
  intro red ch idealUnit hbMem rational_subspace_slice_result lv overflow_le_bucket_capacity hBoundAux hBoundStep hMonomial cn homogeneous4 bp guardedPhi D M U y M0 _ h
  classical
  obtain ⟨𝒞, c1, c2, hCover⟩ := finite_cusp_cover_holds red idealUnit lv hBoundStep hMonomial cn homogeneous4 bp D M U y M0 h
  have : ∀ a ∈ 𝒞, ∃ 𝒜 : Set (LocalChartData2 D M (D.subspaceSlice U y) (D.hFinMod U y)), 𝒜.Finite ∧ ∀ x ∈ a.K, ∀ z w, (∀ j, 0 ≤ (z j).im) →
      D.IsAdjointDomainShift (a.coordVal z) x w → ∃ c ∈ 𝒜, c.IsRepresented w := fun a ha => by
    obtain ⟨b1, b2, k, f, hK6, hf, lw⟩ := hCover a ha
    refine a.hCompact2.1.induction_on (p := fun T => ∃ 𝒜 : Set (LocalChartData2 D M (D.subspaceSlice U y) (D.hFinMod U y)), 𝒜.Finite ∧ ∀ x ∈ T,
      ∀ (z : Fin a.m → ℂ) w, (∀ j, 0 ≤ (z j).im) → D.IsAdjointDomainShift (a.coordVal z) x w → ∃ c ∈ 𝒜, c.IsRepresented w)
      ⟨∅, Set.finite_empty, fun _ m => m.elim⟩
      (fun _ _ s ⟨𝒜, u, v⟩ => ⟨𝒜, u, fun x m => v x (s m)⟩) (fun _ _ ⟨𝒜, u, v⟩ ⟨𝒜', u', v'⟩ => ⟨_, u.union u',
        fun x m z w i t => m.elim (fun m => (v x m z w i t).imp fun _ e => ⟨.inl e.1, e.2⟩)
          fun m => (v' x m z w i t).imp fun _ e => ⟨.inr e.1, e.2⟩⟩) fun x m => ?_
    obtain ⟨n, d⟩ := (hBoundAux D U y h).1 x (b1 m)
    obtain ⟨c, hc⟩ := exists_localChartData_isRepresented ch idealUnit hbMem rational_subspace_slice_result overflow_le_bucket_capacity cn guardedPhi M0 a n b2 hK6 hf lw (S := D.subspaceSlice U y) (Set.ext fun w => and_congr_right
      fun _ => by rw [← (project2 U).add_mem_iff_left (b1 m).2, sub_add_sub_cancel]) d
    exact ⟨_, (hc.filter_mono (nhdsWithin_mono _ b1)).and self_mem_nhdsWithin, {c}, Set.finite_singleton c,
      fun x m z w i t => ⟨c, rfl, m.1 m.2 z w i t⟩⟩
  choose! 𝒜 a1 a2 using this
  have := (c1.biUnion a1).fintype
  obtain ⟨k, hk⟩ : ∃ k, k = ∏ c : ↥(⋃ a ∈ 𝒞, 𝒜 a), c.1.k := ⟨_, rfl⟩
  choose d hd using fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => (hk ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ c) : c.1.k ∣ k)
  let e := Fintype.equivFin ↥(⋃ a ∈ 𝒞, 𝒜 a)
  let ρ := LinearMap.funLeft ℂ ℂ (Subtype.val : D.subspaceSlice U y → _)
  obtain ⟨π, hπ⟩ : ∃ π : LocalChartData2 D M (D.subspaceSlice U y) (D.hFinMod U y) → _ → D.subspaceSlice U y, ∀ c, ∀ p ∈ c.G, (π c p).1 = c.π p :=
    ⟨fun c p => if m : p ∈ c.G then ⟨_, (c.top.2.2.2.2 p m).2⟩ else ⟨y, h.1, by simp⟩, fun c p m => by simp only [dif_pos m]⟩
  refine ⟨k, ⟨fun j => (modularFormSpace homogeneous4 D M (k * j)).map ρ, fun j => (modularFormSpace homogeneous4 D M (k * j) ⊓ exists_complexification D (k * j)).map ρ, ↥(⋃ a ∈ 𝒞, 𝒜 a),
    inferInstance, fun c => c.1.K, fun c => c.1.O, fun c => c.1.G, fun c => π c.1, fun c p => c.1.l p ^ k, _,
    fun i => ρ ((e.symm i).1.f ^ d (e.symm i)), ⟨⟨_, pow_homogeneousCoefficients homogeneous4 (modularFormSpace homogeneous4 D M k).zero_mem 0, rfl⟩, fun i => ⟨_, ?_, rfl⟩⟩,
    fun c => ⟨c.1.top.1, c.1.top.2.1, c.1.top.2.2.1, c.1.top.2.2.2.1, fun p m => pow_ne_zero _ (c.1.top.2.2.2.2 p m).1⟩,
    fun c j φ hφ => ?_, fun x => ?_, ?_⟩, hk ▸ Finset.prod_pos fun c _ => c.1.low.1, fun j φ =>
      ⟨exists_congr fun f => and_congr_right fun _ => eq_comm, exists_congr fun f => and_assoc.trans
        (and_congr_right fun _ => and_congr_right fun _ => eq_comm)⟩⟩
  · have := pow_homogeneousCoefficients homogeneous4 (e.symm i).1.low.2.1 (d (e.symm i))
    rwa [← hd, ← mul_one k] at this
  · obtain ⟨f, f1, f2, rfl⟩ : ∃ f, D.IsAutomorphicForm M (k * j) f ∧ (φ ∈ (modularFormSpace homogeneous4 D M (k * j) ⊓ exists_complexification D (k * j)).map ρ →
        BoundedEquationFamily D (k * j) f) ∧ ρ f = φ := by
      by_cases c : φ ∈ (modularFormSpace homogeneous4 D M (k * j) ⊓ exists_complexification D (k * j)).map ρ
      · exact c.imp fun f m => ⟨m.1.1, fun _ => bounded_of_mem_cuspidal cn m.1.2, m.2⟩
      · exact hφ.imp fun f m => ⟨m.1, fun n => absurd n c, m.2⟩
    obtain ⟨F, g1, g2, hComp10⟩ := c.1.ext _ f f1
    exact ⟨F, g1, fun p m => by rw [g2 p m.2, pow_mul, ← hπ _ p m.2]; rfl, fun m => hComp10 (f2 m)⟩
  · obtain ⟨γ, g, a, ha, t, t0, x', m, tr⟩ := c2 x.1 x.2
    obtain ⟨c, hc, p, hp, μ, hMu, hμ⟩ := a2 a ha x' m _ _ (fun j => by simpa using t0 j) tr
    have i := integral_automorph_props (((lv D M).1 γ).1 g).1
    have n := ((cn D).1 _ i.1 _ x.2.1 _ (i.2.2 _ x.2.1)).1
    refine ⟨⟨c, Set.mem_biUnion ha hc⟩, p, hp, (μ / D.idx5 (domainActionMatrix D γ) x.1) ^ k, pow_ne_zero _ (div_ne_zero hMu n), ?_⟩
    rintro j _ ⟨f, hf, rfl⟩
    change f x.1 = _ * f (π c p).1
    rw [hπ c p hp.2, ← pow_mul, div_pow, div_mul_eq_mul_div, ← hμ _ f hf, hf.2 γ g _ x.2.1]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ n)).symm
  · obtain ⟨ε, e1, e0⟩ := (((eventually_all.2 fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => eventually_le_nhds
      (pow_pos c.1.low.2.2.1 (d c))).filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
    refine ⟨ε, e0, fun c p m => (e1 c).trans ((pow_le_pow_left₀ c.1.low.2.2.1.le (c.1.low.2.2.2 p m) _).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (e c)) (norm_nonneg _))))⟩
    rw [← norm_pow, mul_pow, ← pow_mul, ← hd, norm_mul, ← hπ _ p m.2, e.symm_apply_apply]; rfl

theorem finiteness_branch_holds2 : finitenessFromInputs := by
  intro overflow_le_bucket_capacity homogeneous4 hPermExpansion hFlagStep hComplexDim D M U y M0 hNilpotent h
  obtain ⟨k, A, hK6, hA⟩ := hFlagStep D M U y M0 hNilpotent h
  obtain ⟨C, hC⟩ := hComplexDim _ _ A
  obtain ⟨g, O, hO, -, p⟩ := hPermExpansion D M M0 hNilpotent y h.1
  obtain ⟨E, e1, e2, -⟩ := p _ (pow_homogeneousCoefficients homogeneous4 (modularFormSpace homogeneous4 D M 0).zero_mem 0).1
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin h.1 hO)).eventually_ne one_ne_zero))
  refine ⟨C * (k₀ + 1) ^ D.hFinMod U y, fun w ι _ f hf li => ?_⟩
  obtain ⟨w', e, hw⟩ : ∃ w', w + w' = k * (w + k₀) ∧ k₀ ≤ w' := by
    have := Nat.le_mul_of_pos_left (w + k₀) hK6
    exact ⟨k * (w + k₀) - w, by omega, by omega⟩
  obtain ⟨⟨b1, -⟩, b2⟩ := hk w' hw
  have := (hC (w + k₀)).1
  have : LinearIndependent ℂ fun i => (⟨_, (hA _ _).1.2 ⟨_, e ▸ mul_homogeneousCoefficients homogeneous4 (hf i) b1, rfl⟩⟩ : A.R (w + k₀)) :=
    Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 li c (funext fun x => by
      have := ((overflow_le_bucket_capacity D U y h).2.2.2.2.2.2.2.1 (∑ i, c i • f i) _
        (sum_mem fun i _ => (modularFormSpace homogeneous4 D M w).smul_mem (c i) (hf i)).1.1 b1.1.1 fun x hx => by
          simpa [Finset.sum_mul, mul_assoc] using congrFun (congrArg Subtype.val hc) ⟨x, hx⟩).resolve_right
        (fun z => left_ne_zero_of_mul b2 (z y ⟨h.1, by simp⟩)) x.1 x.2
      simpa using this)
  refine this.fintype_card_le_finrank.trans ((hC _).2.1.trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

end PureShimura2.EntrywiseAnalyticAt.Y
