/- Reading edition
Collects tools for bounded points, including finiteness of bounded rational matrices,
bounded images under the action, holomorphy of pulled-back functions, and approximation of
linear forms on spans with explicit constants.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.T.TensorPowerRepresentation
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.M.ModularAlgebraicityOfSlashes

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.HomogeneousApprox
open PureShimura2 PureShimura2.Datum2 Matrix Metric K
open H (modularAction)
open FunctionalTranscendence (ThetaCoordinateChange)
variable {D : Datum2} {R a j r : ℕ} {F : ℕ → ℕ} {S : Scheme2}

theorem A_comp_add (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ _ _ _).symm
theorem rat_cast (K : Type) [Field K] [CharZero K] {q : ℚ} (h : flagWeightsSatisfy a q) : flagWeightsSatisfy a (q : K) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  have := Polynomial.aeval_algHom_apply (Rat.castHom K).toIntAlgHom q P
  rw [k.2.2.2, map_zero] at this
  exact this⟩
theorem derivation_trivial_of_action {α : SquareMatrix D.n ℚ} {z : Vec2 D.n ℝ} (h : D.EquivariantBasisChanges D α) (m : z ∈ D.X) (c : D.shiftDerivation (D.partner z) = ⊥) :
    D.shiftDerivation (D.partner (modularAction D α z)) = ⊥ := by
  have hMappedAdZero : ∀ a ∈ (D.partner z).map α.mulVecLin, ∀ b ∈ (D.partner z).map α.mulVecLin, ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, a1, rfl⟩ _ ⟨b, hBMem, rfl⟩
    have : ad D.L ℚ a *ᵥ b = 0 := c.le (Submodule.subset_span ⟨a, a1, b, hBMem, rfl⟩)
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← h.2.2.1, ← mulVec_mulVec, this, mulVec_zero]
  have l : D.partner (modularAction D α z) ≤ (D.partner z).map α.mulVecLin := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [hMappedAdZero a ha b hb]
      exact zero_mem _
    · rw [L.map_real_span_mem]
      exact ⟨z, (L.admissible_minimal_subspace m).2.2, rfl⟩
  exact Submodule.span_eq_bot.2 fun _ ⟨a, ha, b, hb, e⟩ => e.trans (hMappedAdZero a (l ha) b (l hb))
theorem holomorphic (c : ThetaCoordinateChange D) {θ : Vec2 D.n ℝ → Fin r → ℂ} (h : ∀ i, D.IsHolomorphicAtIdentity (θ · i)) : DifferentiableOn ℂ (fun v => θ (c.pt v)) c.Ω := by
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  refine differentiableOn_pi.2 fun i => ?_
  obtain ⟨φ, d, k⟩ := h i
  exact (d.comp (LinearMap.toContinuousLinearMap c.B.mulVecLin).differentiable.differentiableOn
    fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr fun v m => (k _ (c.bij.1 v m).1).trans (congrArg φ (e v m))

section
variable (B : ScaleAtLeast65536 R)
include B
theorem bounded_rational_matrices_finite : {α : SquareMatrix D.n ℚ | ReducedFourVertexData R α}.Finite :=
  Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (((everyAtom.kerFixedField R {z | flagWeightsSatisfy R z} B fun _ => id).1.preimage
    (Rat.cast_injective (α := ℂ)).injOn).subset (s := _) (t := {q : ℚ | flagWeightsSatisfy R q}) fun _ => rat_cast ℂ)
theorem action_coords_bounded (n : D.n ≤ R) {α : SquareMatrix D.n ℚ} {z : Vec2 D.n ℝ} (h : ReducedFourVertexData R α) (k : hasBoundedCoords ℝ R z) : hasBoundedCoords ℝ (A 9 R) (modularAction D α z) := by
  have : levelPowerOperator (hcLe3 B) D.n 0 := ⟨n⟩
  have : K.smallCols ℝ (hcLe3 B) z 0 := ⟨k⟩
  have u : K.smallCols ℝ (hcLe3 B) (α.map (Rat.cast : ℚ → ℝ)) 0 := ⟨fun y => rat_cast ℝ (h y.1 y.2.1)⟩
  unfold modularAction
  generalize α.map (Rat.cast : ℚ → ℝ) = M at u
  exact degreeBlock (hcLe3 B) 9
theorem small (l : r ≤ R) (l' : j ≤ R) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (h : coeffBound2 R G) {u : Fin r → ℂ}
    (e : ∀ p, G p → ∃ s : ℂ, p.2 = s • u) {i : Fin r} (n : u i ≠ 0) (x : ∃ v, G (v, (u i)⁻¹ • u)) :
    hasBoundedCoords ℂ (A 20 R) (tensorPower j ((u i)⁻¹ • u)) := by
  have := everyAtom.complex_equivalence_extension.hcLe3 B
  have : levelPowerOperator (hcLe3 B) r 0 := ⟨l⟩
  have : levelPowerOperator (hcLe3 B) j 0 := ⟨l'⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 B) h).comp
  have d : coeffBound2 (A 12 R) fun w : Fin r → ℂ => (∃ v, G (v, w)) ∧ w i = 1 := predicate_bound_at_level (hcLe3 B) 12
  have k := ((complex_bounded_witness (Setup6.hundred_le_lam B) (le_affineLineGrading_of_le (hcLe3 B) _ 12) d ⟨x, inv_mul_cancel₀ n⟩).2 ((Set.countable_singleton ((u i)⁻¹ • u)).mono
    fun w ⟨⟨v, p⟩, q⟩ => by
      obtain ⟨s, (rfl : w = _)⟩ := e _ p
      exact congrArg (· • u) (eq_inv_of_mul_eq_one_left q))).1
  rw [A_comp_add] at k
  generalize (u i)⁻¹ • u = w at k
  have : K.smallCols ℂ (hcLe3 B) w 17 := ⟨k⟩
  exact fun t => degreeBlock (hcLe3 B) 20 (b := ∏ l, w (t.1 l)) (by decide) t.2
theorem ratio_scalar_descends {μ : Type} [Fintype μ] (l : Fintype.card μ ≤ R) {W : Set (μ → ℂ)} (h : ∀ w ∈ W, hasBoundedCoords ℂ R w) {v c : μ → ℂ} {s m : ℝ}
    (hWitness : ∀ c, (∀ w ∈ W, c ⬝ᵥ w = 0) → c ⬝ᵥ v = 0) (hc : ∀ w ∈ W, ‖c ⬝ᵥ w‖ ≤ s) (hm : ∀ i, ‖v i‖ ≤ m) :
    ∃ n ≤ R, ‖c ⬝ᵥ v‖ ≤ n * (s * (Fintype.card μ * ((A 17 R + 1 : ℕ) * m))) := by
  obtain ⟨n, hn, M, w, ⟨N, e⟩, sp⟩ := right_independent_of_basis_change W
  obtain ⟨t, rfl⟩ := sp v hWitness
  have : levelPowerOperator (hcLe3 B) (Fintype.card μ) 0 := ⟨l⟩
  have : levelPowerOperator (hcLe3 B) n 0 := ⟨hn.trans l⟩
  have : K.smallCols ℂ (hcLe3 B) M 0 := ⟨fun y => h _ (w y.2.1) (y.1, y.2.2)⟩
  have d : coeffBound2 (A 12 R) fun N : Matrix (Fin n) μ ℂ => N * M = 1 := predicate_bound_at_level (hcLe3 B) 12
  obtain ⟨N', e', k⟩ := (complex_bounded_witness (Setup6.hundred_le_lam B) (le_affineLineGrading_of_le (hcLe3 B) _ 12) d e).1
  rw [A_comp_add] at k
  exact ⟨n, hn.trans l, pow_bound_le_counting_bound e' (fun a i => (everyAtom.algebraic_height_properties _ _ (k (a, i, ()))).1.trans_eq (Nat.cast_succ _).symm) (fun a => hc _ (w a)) hm⟩
end

theorem composeLeft (g : MonotoneWithAckermannLowerBound F) (N : ExplicitInequalities2 F S) (cm : IsSpecialPoint F) (growthBound_scale : boundedPointVanishingCriterion F) (chartBound_scale : PeriodCoordinateTopology F) : HolomorphicCoordinateHeightComparison (hxPolar F) S := by
  intro D R b sd l j hIndex P s hP hs x hx y hy
  have up : ∀ {i k : ℕ}, i ≤ k → F^[i] R ≤ F^[k] R := fun h => J.ground_iterate_mono_count g h R
  have lv : ∀ i, logT 3 (F^[i] R) := fun i => ⟨by decide, dvd_rfl, le_trans (by decide) (bounded_datum_iterate g sd i).1⟩
  have nm : IsPlaneNorm (S.C D) 3 (F^[1] R) := N.nm D 3 R sd (lv 0)
  have inducedMap := fun z => N.inducedMap D D 0 z 3 3 _ (bounded_datum_iterate g sd 9) (bounded_datum_iterate g sd 9) (lv 9) (lv 9)
    fun _ _ => (K.smallCols.topPath (K := ℚ) (s := scaleOfGrowthBound g sd.1) (β := ℚ)).up (j := 9) (by decide) ()
  rw [← Function.iterate_succ_apply' F] at inducedMap
  obtain ⟨k, hk, -, -, hKBound, -⟩ := nm.bs
  have hr := nm.r
  have sc := nm.sc
  generalize (S.C D).θ 3 = θ at *
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have one : ∀ {n : ℕ} {u v : Vec2 D.n ℝ}, ‖u - v‖ ≤ 1 / n → ‖u‖ ≤ ‖v‖ + 1 := fun {n u v} h => by
    linarith [norm_sub_norm_le u v, (one_div (n : ℝ)).trans_le (Nat.cast_inv_le_one n)]
  have : ∀ i, levelPowerOperator (scaleOfGrowthBound g sd.1) (F^[i] R) i := fun i => ⟨le_rfl⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) j 0 := ⟨hIndex⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) k 1 := ⟨hk⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) ((S.C D).r 3) 1 := ⟨hr⟩
  have hNormControlledBound : ∀ u : Vec2 D.n ℝ, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → bracket2 (F^[2] R) u ≤ (F^[5] R : ℕ) := fun u h =>
    growth_le_of_norm_le (a := F^[1] R + 2) (by exact_mod_cast h) (le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) _ 5)
  have r2 : ∀ {n : ℕ}, F^[2] R ≤ n → ((F^[1] R : ℕ) : ℝ) + 2 ≤ n := fun h => by
    exact_mod_cast (le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) (F^[1] R + 2) 2).trans h
  obtain ⟨z, hZDomain, hZBound, zc⟩ := cm.at g sd 0 1
  obtain ⟨c, -, -, ch⟩ := (chartBound_scale.at g sd 0 1).1
  obtain ⟨α₁, ⟨a1, a2⟩, hAlphaMax⟩ := Set.exists_max_image {α | HasBoundedDenominator2 D (F^[2] R) α ∧ ‖modularAction D α z - z‖ ≤ 1 / (F^[1] R : ℕ)}
    (fun α => ‖θ (modularAction D α z)‖) ((bounded_rational_matrices_finite (bounded_datum_iterate g sd 2).1).subset fun _ h => h.1.2) (by_contra fun n => by
      have := growthBound_scale.at g sd 1 2 (by decide) _ (Nat.zero_le _) _ (-1) (scaleFactor5.K.homogeneousCoefficients_eval hKBound (MvPolynomial.isHomogeneous_zero _ _ 0)) z hZDomain
        (fun α p q => (n ⟨α, p, q⟩).elim) z hZDomain.1
      linarith [(norm_nonneg _).trans this, growth_pos (b := F^[2] R) (y := z)])
  have hActionMem : modularAction D α₁ z ∈ D.X := a1.1.2.2.2 z hZDomain.1
  have hActionChart := derivation_trivial_of_action a1.1 hZDomain.1 zc
  have hActionBound : hasBoundedCoords ℝ (F^[8] R) (modularAction D α₁ z) :=
    bounded_coords_mono2 (action_coords_bounded (bounded_datum_iterate g sd 2).1 (bounded_datum_iterate g sd 2).2.1.1 a1.2 (bounded_coords_mono2 hZBound (up (by decide)))) (A_iterate_le_iterate g R)
  have wn : ‖modularAction D α₁ z‖ ≤ (F^[1] R : ℕ) + 1 := by linarith [one a2, hZDomain.2]
  have hb : ∀ u ∈ D.X, ‖θ u‖ ≤ ‖θ (modularAction D α₁ z)‖ * bracket2 (F^[2] R) u := fun u m =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) growth_pos.le)).2 fun i => growthBound_scale.at g sd 1 2 (by decide) k hk _ _ (hKBound i) z hZDomain
      (fun α p q => (norm_le_pi_norm _ i).trans (hAlphaMax α ⟨p, q⟩)) u m
  clear hAlphaMax a2
  generalize modularAction D α₁ z = w at *
  have hb' : ∀ u ∈ D.X, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → ‖θ u‖ ≤ ‖θ w‖ * (F^[5] R : ℕ) := fun u m h =>
    (hb u m).trans (mul_le_mul_of_nonneg_left (hNormControlledBound u h) (norm_nonneg _))
  have s0 : 0 < ‖θ w‖ := (mul_pos_iff_of_pos_right growth_pos).1 (one_pos.trans_le (sc.ge.trans (hb _ hBaseMemX)))
  obtain ⟨-, c1, c2⟩ := ch w hActionMem
  have hNearbyThetaInvBound : ∀ u ∈ D.X, ‖u - w‖ ≤ 1 / (F^[7] R : ℕ) → ∃ i, θ u i ≠ 0 ∧ ‖(θ u i)⁻¹‖ ≤ 4 / ‖θ w‖ := fun u m h => by
    have hWBound : bracket2 (F^[1] R) w ≤ (F^[5] R : ℕ) := (growth_mono (up (by decide))).trans (hNormControlledBound w (by linarith))
    have p0 := growth_pos.trans_le hWBound
    have := norm_div_two_le_of_differentiableOn (f := fun v => θ (c.pt v)) (c := c.cd w) (v := c.cd u) one_le_growth hWBound
      ((holomorphic c fun i => (hKBound i).1.1).mono fun v a => (c1 v (ball_subset_closedBall a)).1) (fun v a => by
        obtain ⟨p, q⟩ := c1 v (ball_subset_closedBall a)
        have := (q.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 a).le growth_pos.le)).trans_eq (mul_inv_cancel₀ growth_pos.ne')
        rw [(c.bij.2 w hActionMem).2.1]
        exact hb' _ (c.bij.1 v p).1 (by linarith [norm_sub_norm_le (c.pt v) w]))
      ((c2 u m).trans (mul_le_mul_of_nonneg_left (h.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) (4 * F^[5] R ^ 3) 7))) growth_pos.le))
    rw [(c.bij.2 w hActionMem).2.1, (c.bij.2 u m).2.1] at this
    exact hundred_le_lam s0 this
  obtain ⟨coeffs, hRepresentation⟩ := rep hP
  obtain ⟨n, hn, fin⟩ := ratio_scalar_descends (bounded_datum_iterate g sd 13).1 (le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) _ 13) (v := tensorPower j (θ y)) (c := coeffs) (s := (4 / ‖θ w‖) ^ j * s)
    (W := {v | ∃ α, HasBoundedDenominator2 D (F^[8] R) α ∧ ‖modularAction D α w - w‖ ≤ 1 / (F^[7] R : ℕ) ∧ ∃ i, θ (modularAction D α w) i ≠ 0 ∧
      ‖(θ (modularAction D α w) i)⁻¹‖ ≤ 4 / ‖θ w‖ ∧ v = tensorPower j ((θ (modularAction D α w) i)⁻¹ • θ (modularAction D α w))})
    (by
      rintro _ ⟨α, p, -, i, n, -, rfl⟩
      have q : realMatrix (0 : SquareMatrix D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
      have d := inducedMap _ (bounded_coords_mono2 (action_coords_bounded (bounded_datum_iterate g sd 8).1 (bounded_datum_iterate g sd 8).2.1.1 p.2 hActionBound) (A_iterate_le_iterate g R))
        ⟨fun _ => by rw [zero_mul, mul_zero], ⟨by rw [q, mul_zero], derivation_trivial_of_action p.1 hActionMem hActionChart⟩, fun _ _ => by
          rw [q, zero_mulVec, zero_add]; exact p.1.2.2.2 w hActionMem⟩
      simp only [q, zero_mulVec, zero_add] at d
      exact bounded_coords_mono2 (small (bounded_datum_iterate g sd 10).1 (hr.trans (up (by decide))) (hIndex.trans (up (i := 0) (by decide))) d
        (fun _ ⟨_, _, _, t, _, _, e⟩ => ⟨t, congrArg Prod.snd e⟩) n ⟨_, w, hActionMem, 1, _, one_ne_zero, inv_ne_zero n, rfl⟩) (A_iterate_le_iterate g R))
    (fun c' h => by
      obtain ⟨Q, hQ, hQRelation⟩ := remaining_condition c'
      have := growthBound_scale.at g sd 7 8 (by decide) _ (le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) _ 7) _ 0 (scaleFactor5.K.homogeneousCoefficients_eval hKBound hQ) w
        ⟨hActionMem, by linarith [r2 (up (k := 7) (by decide))]⟩ (fun α p q => by
          obtain ⟨i, n, e⟩ := hNearbyThetaInvBound _ (p.1.2.2.2 w hActionMem) q
          have := h _ ⟨α, p, q, i, n, e, rfl⟩
          rw [monomial_smul, dotProduct_smul, ← hQRelation] at this
          exact norm_le_zero_iff.2 ((smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero n)))) y hy
      rwa [zero_mul, norm_le_zero_iff, hQRelation] at this)
    (by
      rintro _ ⟨α, p, q, i, -, e, rfl⟩
      rw [monomial_smul, dotProduct_smul, ← hRepresentation, norm_smul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e j) (hs _ ⟨p.1.2.2.2 w hActionMem, by linarith [one q, r2 (iterate_le_of_scale_le g l)]⟩)
        (norm_nonneg _) (by positivity))
    (exponent_le_of_mem_support2 _)
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) n 13 := ⟨hn⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) (A 17 (F^[13] R)) 15 := ⟨A_iterate_le_iterate g R⟩
  rw [hRepresentation]
  refine mul_pow_le_of_scaled_bounds s0 ((norm_nonneg _).trans (hs z (boundedSet_mono (iterate_le_of_scale_le g l) hZDomain))) (norm_nonneg _) (by positivity) (Nat.cast_nonneg _) fin
    (hb' x hx.1 (by linarith [(boundedSet_mono (up (i := 0) (k := 1) (by decide)) hx).2])) ?_
  exact_mod_cast (le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) (n * (Fintype.card (Fin j → Fin ((S.C D).r 3)) * ((A 17 (F^[13] R) + 1) * (4 * F^[5] R) ^ j))) 30).trans
    (iterate_le_of_scale_le g l)

end PureShimuraBounds2.ValuationMatrixBounds.HomogeneousApprox
