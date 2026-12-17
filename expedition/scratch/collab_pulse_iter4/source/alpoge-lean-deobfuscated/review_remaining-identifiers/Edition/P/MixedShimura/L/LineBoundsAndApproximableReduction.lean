/- Reading edition
Gives tower-bounded constants for line monodromy, a lifted period statement, a
doubled-dimension tower bound, and assembles many inputs to prove the approximable
reduction statement.
-/

import P.Siegel.M.MonodromyAndSliceAssembly
import P.MixedShimura.B.BoundedPointsAndLinePeriods
import P.MixedShimura.C.CoordinateContinuityAndMainAssembly
import P.MixedShimura.T.TowerBoundedIntermediateStatements
import P.MixedShimura.P.PolynomialHeightBoundsForMatrixFamilies
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)

theorem exists_tower_bounded_line_constant (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) (coveringMap_holds : AnalyticUniformization.CoverIsCoveringMap) (uniq : LiftUniqueness) (exists_int_lift_of_reduction : uniformHeightOrSubspace.AnalyticLiftStatement) (move : boundedWeightRealization) (two : DiagonalJoinBound) (scaleChain : BlockStatementFamily) (ch : BoundedFrobeniusPrime)
    (R₀ : ℕ) (hR₀ : GrowthBounds.ScaleAtLeast65536 R₀) : ∃ C : ℕ, C ≤ GrowthBounds.E 2 R₀ ∧ ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (ParameterFiberPair G d e)) (Γ : Subgroup (SubFamily G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : Point3 G → Point3 G') (π : Γ →* SubFamily G'),
    IsEquivariantSheetCover h S Γ → EquivariantPeriodMap S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (hPrimeCase h b o).Finite → (hPrimeCase h b o).Nonempty →
    IsWellSeparated (hPrimeCase h b o) ρ → 1 ≤ Y → ((hPrimeCase h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → IsFiniteUpToGroup Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → StepFiber G e) (a : SubmoduleReindexing G') (k : ℕ), a.IsAnalyticDisc ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | RelChain IntegralAdjoints k a (a.map (act5 (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', RelChain IntegralAdjoints k a a' ∧ a'.β a'.c = act5 (π γ) (f q.1) := by
  classical
  obtain ⟨C, k₁, two⟩ := two R₀ hR₀
  refine ⟨6 * C + 11, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 1) k₁)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY hYBound2 hρ hRhoSpec ⟨q₀, hq₀⟩ hj => ?_⟩
  clear k₁ hR₀
  have intCast_mulVec_eq : uniformHeightOrSubspace.ApproximableFamily h S := ⟨fun p hp => (hc.mem p hp).1, coveringMap_holds G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := exists_lift_along_line hAnalyticInput9 hc uniq exists_int_lift_of_reduction b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ valuation_condition_algebraic_iff S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [valuation_condition_algebraic_iff]
  let act := fiberMulAction2 hAnalyticInput9 hc b o
  let el : valuation_condition_algebraic_iff S b o Set.univ → SubmoduleReindexing G' := fun p => ⟨p.1.1, infDist p.1.1 (hPrimeCase h b o), fun t => f (σ p.1 t).1⟩
  let r : valuation_condition_algebraic_iff S b o Set.univ → valuation_condition_algebraic_iff S b o Set.univ → Prop := fun p q =>
    IsNearPair (hPrimeCase h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : valuation_condition_algebraic_iff S b o Set.univ) s, RelChain (IsNearPair (hPrimeCase h b o)) k x.1.1 s →
      ∃ y : valuation_condition_algebraic_iff S b o Set.univ, y.1.1 = s ∧ RelChain r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, chain_zero_iff.1 hs, chain_zero_iff.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := chain_succ_iff.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.mem_ball_infDist hP hn)⟩, rfl, chain_succ_iff.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, hT0Card, -, hT0Cover⟩ := hRhoSpec b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (valuation_condition_algebraic_iff S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : valuation_condition_algebraic_iff S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) hT0Card, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : valuation_condition_algebraic_iff S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := scaleChain Γ (valuation_condition_algebraic_iff S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ squareThickening (hPrimeCase h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY hYBound2 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' intCast_mulVec_eq hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := hT0Cover q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have hMulLeftLe : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨hKeyLeft, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (hPrimeCase h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have hNZeroLeExpY : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (hPrimeCase h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : valuation_condition_algebraic_iff S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).IsAnalyticDisc := fun x hx =>
    ⟨infDist_pos_of_not_mem hP hn (H1 _ x.2).1.1.1, hf.hAnalytic2.comp (analyticOnNhd_fst (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, RelChain r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ RelChain IntegralAdjoints k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← chain_zero_iff.1 hy]; exact ⟨by simpa using hNZeroLeExpY, chain_zero_iff.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := chain_succ_iff.1 hy
      obtain ⟨a3, hMulLeftLe⟩ := ih (by omega) x a1
      have hDistLe34 := (lipschitz_infDist_pt (hPrimeCase h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hDistLe34
      have hNYLePowMulExp : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have b1 := a2.1.2.2
        have b2 := min_le_left (infDist x.1.1 (hPrimeCase h b o)) (infDist y.1.1 (hPrimeCase h b o))
        have first_index_card_le_two_pow_T := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at first_index_card_le_two_pow_T
        have hInfDistNonneg : 0 ≤ infDist x.1.1 (hPrimeCase h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 hDistLe34).1, norm_nonneg x.1.1]
      exact ⟨hNYLePowMulExp, chain_succ_iff.2 ⟨_, hMulLeftLe, ok x (a3.trans (up k (by omega))), ok y (hNYLePowMulExp.trans (up _ hk)), a2.1.2.2, hDistLe34,
        fun t ht => congrArg (fun q : StepFiber G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, RelChain r K f₀ (γ • x) → RelChain IntegralAdjoints (K + 1) (el f₀) ((el x).map (act5 (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine chain_succ_iff.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.stab γ _ ((H1 _ x.2).2.1 t ht)
    have hMulLeftLe : σ (x.1.1, actFiber γ.1 x.1.2) t = actFiber γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, actFiber γ.1 x.1.2) t).1 = act5 (π γ) (f (σ x.1 t).1)
    rw [hMulLeftLe]
    exact a3
  have hNFZeroLePowMulExp : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := hNZeroLeExpY.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ hNFZeroLePowMulExp, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ hNFZeroLePowMulExp t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (hKeyLeft.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : StepFiber G e => act5 (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

theorem lifted_period_statement_holds (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) (hRecursiveBound : AnalyticUniformization.recursive_bound_spec) (coveringMap_holds : AnalyticUniformization.CoverIsCoveringMap) (analyticContinuation_holds : AnalyticUniformization.AnalyticLiftingUpperHalfPlane) (uniq : LiftUniqueness) (exists_int_lift_of_reduction : uniformHeightOrSubspace.AnalyticLiftStatement)
    (move : boundedWeightRealization) (two : DiagonalJoinBound) (scaleChain : BlockStatementFamily) (hUniformA : GenericDirectionJoinedTransfer) (hUniformB : BallComplementPreconnectedDense) (hUniformC : LocalSectionJoinsBaseFiber) (haAux6 : AnalyticDiscDistortion) (gram_bound_holds : heightComparison3) (ch : BoundedFrobeniusPrime)
    (ind : InducedHomFamilyExists) (bp : GoodSliceBasePointExists) : EffectiveHeightDescentStatement := by
  classical
  intro R₀ hR₀
  obtain ⟨c₁, k₁, bp⟩ := bp R₀ hR₀
  obtain ⟨C, k₂, short⟩ := exists_tower_bounded_line_constant hAnalyticInput9 coveringMap_holds uniq exists_int_lift_of_reduction move two scaleChain ch R₀ hR₀
  obtain ⟨c, k₃, hc⟩ := explicit_exponent_dominates c₁ C 0
  refine ⟨c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 2) k₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 2) k₂)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 2) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G G' d e _ _ X h S Γ f π hX hXSpec hz hS hcon hO hf => ?_⟩
  clear k₁ k₂ k₃ hR₀
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, hASpec, hD, ho, hfin, hnon, hcard, hsep, hSeparated4⟩ :=
    bp d h X hX hXSpec (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hASpec a (mem_ball_self hε) I I_mem_region
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hPowMono : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have hPowCube : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hCNonneg : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY hPowMono hPowCube hCNonneg n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖upperRay r a I‖ ≤ Real.exp Y := by
    have := norm_le_exp_of_bounded_point (hSeparated4 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 hPowMono)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := norm_le_exp_of_bounded_point (hSeparated4 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (upperRay r a I + o) (upperRay r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 hPowMono]
  have hOneLeExpY : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp hCNonneg
  have hTripleExpProdLeExpW : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have hExpYLeProd : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have hRayNormAddOneLeExpW : ‖upperRay r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, hCompat39, hc0, hR, hk, hBetaCompat, hBallSpec3, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hPowMono))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (hRecursiveBound _ _ e _ S Γ hS hcon.nonempty _ hb)
    (joinedIn_fibre_of_connected hAnalyticInput9 hS coveringMap_holds hUniformA hUniformB hUniformC hcon.isPreconnected hD ho)
  have hOnePow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hAtZero := (pow_two_mul_three_and_sq_le_exp k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ heightSubmodule G' := hCompat39.2.2 (by rw [hc0]; exact mem_ball_self hCompat39.1)
  obtain ⟨ε', hε', hEpsSpec⟩ := exists_ball_uniform_image_equivalence hAnalyticInput9 hS haAux6 hf hb hRayNormAddOneLeExpW
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have hY2 := hASpec y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : upperRay r y I ∈ ball (upperRay r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have hNormBound36 : ∀ u ∈ upperHalf, ‖upperRay r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (upperRay r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, norm_ex2, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖upperRay r a I‖ := norm_le_pi_norm (upperRay r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨hLocalLeft, hLocalRight⟩ := exists_equivariant_period_le hAnalyticInput9 analyticContinuation_holds uniq hS hO hY2
  obtain ⟨T₀, hT₀, hTS, hT0Spec⟩ := hO (upperRay r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, IsUpperRayLift S r y β ∧ β I = actFiber γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : Point3 G' → Point3 G''), AnalyticOnNhd ℂ F (heightSubmodule G') → Set.MapsTo F (heightSubmodule G') (heightSubmodule G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', hQRelation⟩ := hEpsSpec _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hLocalLeft I I_mem_region _ (hS.exists_stabilize_of_monotone γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := gram_bound_holds G''
    have m1 : f (actFiber γ.1 q').1 ∈ heightSubmodule G' :=
      hf.mem (upperRay r a I, actFiber γ.1 q') (hS.exists_stabilize_of_monotone γ.1 γ.2 _ hq') (show ‖upperRay r a I‖ ≤ _ by linarith)
    have rho_inv_mul_rho : f (β I).1 ∈ heightSubmodule G' := hf.mem _ (hβ.2 I I_mem_region) (hNormBound36 I I_mem_region)
    obtain ⟨hMemSpec3, hEquiv5⟩ := ((ch _ k a₀ hCompat39).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ hMemSpec3).1 _ hEquiv5).2.1
    have hFEquivariant : f (actFiber γ.1 q').1 = act5 (π γ) (f q'.1) := hf.stab γ (upperRay r a I, q') hq'
    rw [hc0, e0, ← hFEquivariant] at e2
    have hGammaTransform := hQRelation γ.1 γ.2 G'' F hF hF'
    rw [← e1] at hGammaTransform
    have hAtThree := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ hOnePow e2).2.2.1 3 _ zero_le_three hGammaTransform
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' rho_inv_mul_rho)).2 _ (by linarith) hAtThree).2.1 _ hAtZero
  choose β γ hγ hβ hBetaMem3 hMem55 using h1
  have h2 := fun i => (hLocalRight _ (hβ i)).2
  choose remaining_condition T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, remaining_condition, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, hY2, hT₀, hβ, fun β' hβ' => ?_, hLocalLeft, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, hNormBound36, by linarith, hCompat39, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, hBetaCompat, hBallSpec3,
    fun m Q hQ hm => coordinate_bound_mono3 (hSeparated4 m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, hMem55⟩
  have hq := hβ'.2 I I_mem_region
  obtain ⟨δ, hδ, hmem⟩ := hT0Spec _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (hLocalRight _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [hBetaMem3, Equiv.symm_apply_apply, ← fullBoxFactor_mul hAnalyticInput9 hS _ hδ hq, fullBoxFactor_inv_cancel2 hAnalyticInput9 hS (Γ.mul_mem (hγ _) hδ) hq]

open Siegel2.IsKeyConsistent
open MixedShimura2.Special2.MainReduction3 (imaginaryCornerShift ArcReductionData EffectiveSpecialAlgebraStatement)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem tower_bound_doubled_dimension {g r R₀ : ℕ} (hR₀ : GrowthBounds.ScaleAtLeast65536 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) : IsSufficientlyLarge (g + g + (r + r)) (GrowthBounds.E 1 R₀) :=
  ⟨hR₀.E 1, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hg)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hr)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hg)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hr)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done))⟩

set_option maxHeartbeats 1000000 in
theorem approximable_reduction_holds (en : SiegelQuadraticNormComparisons) (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) (hDiffInput2 : SiegelProductProjections) (hUniform12 : AnalyticUniformization.AdjointRepresentationExists) (ht : TensorSquareRepresentation)
    (hPowEq19 : AnalyticUniformization.LatticeSpanProperty) (mon : AnalyticUniformization.CanonicalHeightBoundForInducedHom) (hRigidity : AnalyticUniformization.RationalLieSubalgebraExists) (gram_bound_holds : heightComparison3) (ch : BoundedFrobeniusPrime) (periodStatement : periodicCurveStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance)
    (hRegular18 : ProductCompatibilityStatement) (line_period_statement_holds : EffectiveHeightDescentStatement) (hReduction12 : AlgebraicMonodromyLieStatement) (hNormSmul : EffectiveSpecialAlgebraStatement) : ApproximableReductionStatement := by
  intro g r c₀ d _ R₀ hR₀ hg₀ hr₀ k₀ _
  have hF₀ := tower_bound_doubled_dimension hR₀ hg₀ hr₀
  obtain ⟨c₁, k₁, line_period_statement_holds⟩ := line_period_statement_holds R₀ hR₀
  obtain ⟨c₂, k₂, g2⟩ := N.exists_exponent_translated_height_bound l1 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hPullData g r _ (hF₀.mono (by omega))
  obtain ⟨c₃, k₃, hCubicSpec⟩ := N.exists_exponent_translated_height_bound l1 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hPullData (g + g) (r + r) _ hF₀
  obtain ⟨c₄, k₄, hNormSmul⟩ := hNormSmul (g + g) (r + r) c₀ _ hF₀ (GrowthBounds.le_E_of_le 1 k₀)
  obtain ⟨C, auxParam, hC, hCSpec⟩ := N.conjugated_element_height_bound routing_lower_bound en (g + r) _ (hF₀.mono (by omega))
  rw [GrowthBounds.E_comp] at auxParam
  obtain ⟨c, auxExponent, hc⟩ := N.exists_exponent_dominating_expression c₀ c₁ (c₂ + c₃ + 1) c₄ C (GrowthBounds.E 31 R₀) (hR₀.E 31) (GrowthBounds.le_E_of_le 31 k₀) (GrowthBounds.up k₁) (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 2) (le_tower_add_of_le_tower_comp k₂))
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 2) (le_tower_add_of_le_tower_comp k₃))
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done))
    (GrowthBounds.up (le_tower_add_of_le_tower_comp k₄)) (zero_le_one.trans hC) (GrowthBounds.real_le_E_of_le_E auxParam)
  refine ⟨c, GrowthBounds.up (le_tower_add_of_le_tower_comp auxExponent), fun X e _ h S Γ ρ hX hz intCast_mulVec_eq => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ auxParam auxExponent hF₀ hg₀ hr₀ hR₀
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, hProjectionSpec⟩ := exists_paired_monodromy intCast_mulVec_eq routing_lower_bound overflow_le_bucket_capacity hSum8 hStep53 hAnalyticInput9 hDiffInput2 hUniform12 ht hPowEq19 mon hRigidity rho_inv_mul_rho base_ad_cube_mul_vec hRegular18 hReduction12
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, hLamEq⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have hOnS := fun p (hp : p ∈ S) => shifted_mem_of_norm_bound intCast_mulVec_eq base_ad_cube_mul_vec hRegular18 hp hW
  obtain ⟨s, y, n, β, remaining_condition, T, A, b, o, σ, a, k, P0, hNormBound36, hSampleSpec, hCompat39, hc0, hR, hBetaCompat, hBallSpec3, hSeparated4, hgen, hk, hch, hE⟩ :=
    line_period_statement_holds _ _ d e X h S Γ (shiftImaginaryCorner (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' intCast_mulVec_eq.size hz intCast_mulVec_eq.cast_val_of_dvd intCast_mulVec_eq.conn intCast_mulVec_eq.bound7
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ siegelProof _ by
        rw [sym_embedVector, hLamEq]; exact up_add_one_mem (intCast_mulVec_eq.matrixBlock p hp).1 (upImagPosSemidef_of_mem (hOnS p hp h2).1), fun γ p hp => by
        show _ = upperTriangularCoords (act2 γ.1.1 (sym (shiftImaginaryCorner (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [sym_embedVector, up, (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec (fixesLowVectors_of_product intCast_mulVec_eq hRegular18 γ) (intCast_mulVec_eq.matrixBlock p hp).1).2.2 _ (isSymm_smul_one _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← hLamEq] at hOnS hY
  have hLamNonneg : 0 ≤ lam := by rw [hLamEq]; positivity
  clear hLamEq
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hYPowNonneg : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have b2 : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have hAbsLamAddOneLeExp : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have hOneLeK : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have hKNonneg : 0 ≤ K := by linarith
  have hOneLeKSquare : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le hOneLeK hOneLeK
  have hOneLeKFourth : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le hOneLeKSquare hOneLeKSquare
  have hExpWLeK : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (exp_le_two_pow_of_two_mul_le (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → Point3 (augmentedCoordinates g r) → Point3 (g + r) := fun j v => restrictSymmetricCoordinates (finiteIndex j) (shiftImaginaryCorner (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (principalSymmetricBlock j v) := fun j v => by
    simp only [F]; rw [sym_restrictCoords, sym_embedVector, up_submatrix_finiteIndex]; rfl
  have cF : ∀ j v, F j v = upperTriangularCoords (up (lam + 1) (principalSymmetricBlock j v)) := fun j v => by rw [← sF, ((hSum8 _).2.1 _).1]
  have hFAnalytic : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (analyticAt_restrictCoords _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (principalSymmetricBlock j p.2.1) ∈ siegelProof (g + r) := fun p hp h2 j =>
    up_add_one_mem (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp j) (upImagPosSemidef_of_mem ((hOnS p hp h2).2 j))
  have hUpEquivariant : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (principalSymmetricBlock j (act5 γ.1 p.2.1)) = act2 (ρ j γ).1 (up (lam + 1) (principalSymmetricBlock j p.2.1)) :=
    fun p hp γ j => by
      rw [component_action_eq_rho_action intCast_mulVec_eq hAnalyticInput9 hRegular18 γ hp, up, up, (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec ((intCast_mulVec_eq.grp γ).2.2 j) (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp j)).2.2 _ (isSymm_smul_one _)]
  have hBetaMemS : ∀ i, ∀ u ∈ upperHalf, (upperRay s y u, β i u) ∈ S := fun i => (P0.monoElt i).2
  have hM := fun i j => periodStatement (g + r) (remaining_condition i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (hFAnalytic j _).comp (analyticOnNhd_fst (P0.monoElt i).1 u hu))
    (fun u hu => show sym _ ∈ siegelProof _ by rw [sF]; exact mF _ (hBetaMemS i u hu) (hNormBound36 u hu) j) (P0.remaining_condition i).1 (isNearInteger_rho intCast_mulVec_eq j _)
    fun u hu => by
      rw [(P0.remaining_condition i).2.2 u hu, act5, sF, cF]
      exact congrArg upperTriangularCoords (hUpEquivariant _ (hBetaMemS i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := hBallSpec3 0 (mem_ball_self hCompat39.1)
  have r₀ := hSeparated4 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα hLinApprox2 using (intCast_mulVec_eq.admissible_of_index W (by linarith) _ h₀ r₀).2
  replace hLinApprox2 : ∀ j, Control (Real.exp V₀) (inducedMap (act2 (α j).1 (principalSymmetricBlock j (σ 0).1))) := fun j =>
    bound_mono8 (hLinApprox2 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, principalSymmetricBlock j (σ 0).1 ∈ siegelBlockMatrices g r := principal_block_mem_domain intCast_mulVec_eq hRegular18 h₀
  have s₀ : ∀ j, up (lam + 1) (principalSymmetricBlock j (σ 0).1) ∈ siegelProof (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) b2 hAbsLamAddOneLeExp ((hOnS _ h₀ n₀).2 j) (hLinApprox2 j)
  have hEqvSigma : ∀ i j (κ : SubFamily (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (principalSymmetricBlock j (σ 0).1))
      (act2 κ.1 (up (lam + 1) (principalSymmetricBlock i (σ 0).1))) → Control (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    bound_mono8 (hCSpec _ (s₀ i) _ (s₀ j) _ _ κ _ _ hOneLeKFourth (f₀ i) (f₀ j) a) fin
  have hUpBetaMem : ∀ i j, up (lam + 1) (principalSymmetricBlock j (β i I).1) ∈ siegelProof (g + r) := fun i => mF _ (hBetaMemS i I I_mem_region) (hNormBound36 I I_mem_region)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (principalSymmetricBlock j (σ 0).1)) (up (lam + 1) (principalSymmetricBlock j (β i I).1)) := fun i j => by
    have := hE i _ (restrictSymmetricCoordinates (finiteIndex j)) (fun v _ => analyticAt_restrictCoords _ v) (mapsTo_restrictCoords_upper (finite_index_injective2 j))
    rw [hBetaCompat] at this
    refine eqv_mono ?_ (s₀ j) (hUpBetaMem i j) hExpWLeK
    rw [← sF, ← sF]; exact this
  have hSquareAddFourLeK : ∀ i, (remaining_condition i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (pow_two_mul_three_and_sq_le_exp 0 (remaining_condition i) _ (by push_cast; linarith) (by linarith [(P0.remaining_condition i).2.1])).2
  have e2 : ∀ i j b, isCuspLimit (fun u => principalSymmetricBlock j (β i u).1) b → up (lam + 1) b ∈ siegelProof (g + r) ∧
      Eqv (K * K) (up (lam + 1) (principalSymmetricBlock j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := shifted_limit_mem_and_tendsto lam hb fun u hu => (hOnS _ (hBetaMemS i u hu) (hNormBound36 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (upperTriangularCoords (up (lam + 1) b)) ⟨show sym _ ∈ siegelProof _ by rwa [sym_of_isSymm a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, sym_of_isSymm a1.1] at this
    exact ⟨a1, eqv_trans (e1 i j) (eqv_mono this (hUpBetaMem i j) a1
      (le_trans (by nlinarith [sq_nonneg ((remaining_condition i : ℝ) - 2)]) (hSquareAddFourLeK i))) hKNonneg hKNonneg⟩
  obtain ⟨δ, hδ, -, hDeltaSpec⟩ := (hRegular18 g r g r).2.1 _ _ (hα false) (hα true)
  have hDeltaActionSym : ∀ p ∈ S, act2 δ.1 (sym p.2.1) = reindexedBlockDiagonal (act2 (α false).1 (principalSymmetricBlock false p.2.1)) (act2 (α true).1 (principalSymmetricBlock true p.2.1)) :=
    fun p hp => by rw [← hDeltaSpec _ (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp false) _ (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp true), ← (intCast_mulVec_eq.matrixBlock p hp).2]
  have sh : ∀ t, imaginaryCornerShift (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [hBetaCompat, imaginaryCornerShift, sym_embedVector, up_add_neg_imaginary_corner]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, hOtherNSpec, hPairSpec, hPeriod, hOtherPeriod⟩ := hNormSmul Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, hAbsLamAddOneLeExp.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (intCast_mulVec_eq.matrixBlock p hp).1,
      fun γ => ⟨fixesLowVectors_of_product intCast_mulVec_eq hRegular18 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, intCast_mulVec_eq.cast_val_of_dvd.exists_stabilize_of_monotone γ.1 γ.2 p hp, sym_action_eq_arithmeticAction intCast_mulVec_eq hAnalyticInput9 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := hProjectionSpec p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨hCompat39, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := hBallSpec3 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (intCast_mulVec_eq.admissible_of_index _ (by linarith) _ hξ (hSeparated4 m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hδ (intCast_mulVec_eq.matrixBlock _ h₀).1).1
      have a2 := hCubicSpec _ (intCast_mulVec_eq.matrixBlock _ h₀).1 lam _ δ hδ b2 hAbsLamAddOneLeExp (hOnS _ h₀ n₀).1 (by
        rw [hDeltaActionSym _ h₀] at a1 ⊢
        rw [((hRegular18 g r g r).1 _ _).2.2 a1]
        exact isLinearApproach_pairMatrix (Real.exp_pos _).le (hLinApprox2 false) (hLinApprox2 true))
      show Control _ (hcLe2 (sym (act5 δ (a.β 0))))
      rw [sym_action_eq hSum8 δ _ (hCompat39.2.2 (by rw [hc0]; exact mem_ball_self hCompat39.1)), hBetaCompat, sym_embedVector]
      refine bound_mono8 a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, remaining_condition, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.monoElt, P0.all, P0.existsUnique_lift2, P0.remaining_condition,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => hEqvSigma _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, b1, first_index_card_le_two_pow_T⟩ := key
      refine ⟨imaginaryCornerShift (lam + 1) b, add_corner_mem_mixed (mem_mixed_of_mem_siegel b1) (isSymm_smul_one _), ?_⟩
      refine (((continuous_sym2.add continuous_const).tendsto b).comp first_index_card_le_two_pow_T).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, up_add_neg_imaginary_corner]
    · have hu : (t : ℂ) * I ∈ upperHalf := by simpa [upperHalf] using ht
      show Control _ (hcLe2 (sym (act5 γ (F j (β i (t * I)).1))))
      rw [sym_action_eq hSum8 γ _ (show sym _ ∈  siegelProof _ by rw [sF]; exact mF _ (hBetaMemS i _ hu) (hNormBound36 _ hu) j), sF]
      exact g2 _ (principal_block_mem_domain intCast_mulVec_eq hRegular18 (hBetaMemS i _ hu) j) lam _ γ hγ (le_max_of_le_right b2) (le_max_of_le_right hAbsLamAddOneLeExp)
        ((hOnS _ (hBetaMemS i _ hu) (hNormBound36 _ hu)).2 j) (bound_mono8 a1 (le_max_left _ _))
  · have hSymRestrict : ∀ v : Point3 (augmentedCoordinates g r), sym (restrictSymmetricCoordinates (finiteIndex j ∘ Fin.castAdd r) v) = tau2 (principalSymmetricBlock j v) := fun v => sym_restrictCoords _ v
    obtain ⟨b, b1, first_index_card_le_two_pow_T⟩ := (periodStatement g (remaining_condition i) (fun u => restrictSymmetricCoordinates (finiteIndex j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (analyticAt_restrictCoords _ _).comp (analyticOnNhd_fst (P0.monoElt i).1 u hu))
      (fun u hu => show sym _ ∈ siegelProof _ by rw [hSymRestrict]; exact (principal_block_mem_domain intCast_mulVec_eq hRegular18 (hBetaMemS i u hu) j).2) (P0.remaining_condition i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg tau2 (component_action_eq_rho_action intCast_mulVec_eq hAnalyticInput9 hRegular18 (T i) (hBetaMemS i u hu) j)
        rw [(action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec ((intCast_mulVec_eq.grp _).2.2 j) (principal_block_mem_domain intCast_mulVec_eq hRegular18 (hBetaMemS i u hu) j)).2.1, h1] at a1
        rw [(P0.remaining_condition i).2.2 u hu, act5, hSymRestrict]
        exact congrArg upperTriangularCoords a1).2.2.1 rfl
    exact ⟨sym b, b1, ((continuous_sym2.tendsto b).comp first_index_card_le_two_pow_T).congr fun t => hSymRestrict _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (principalSymmetricBlock j (σ 0).1)) (act2 (ρ j γ).1 (up (lam + 1) (principalSymmetricBlock j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨hMemSpec3, hEquiv5⟩ := ((ch _ k a hCompat39).1 _ (hch γ hγ)).2.2 _ (restrictSymmetricCoordinates (finiteIndex j)) (fun v _ => analyticAt_restrictCoords _ v)
          (mapsTo_restrictCoords_upper (finite_index_injective2 j))
        have a2 : Eqv (2 ^ k) (sym (restrictSymmetricCoordinates (finiteIndex j) (a.β a.c))) (sym (restrictSymmetricCoordinates (finiteIndex j) (act5 γ.1 (a.β a.c)))) :=
          ((ch _ k _ hMemSpec3).1 _ hEquiv5).2.1
        rw [sym_restrictCoords, sym_restrictCoords, sym_action_eq hSum8 _ _ (hCompat39.2.2 (mem_ball_self hCompat39.1)), hc0, hBetaCompat, sym_embedVector, up_submatrix_finiteIndex] at a2
        have a3 : act2 γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (act5 γ.1 (σ 0).1)) := by
          rw [sym_action_eq_arithmeticAction intCast_mulVec_eq hAnalyticInput9 γ h₀]
          exact (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec (fixesLowVectors_of_product intCast_mulVec_eq hRegular18 γ) (intCast_mulVec_eq.matrixBlock _ h₀).1).2.2 _ (isSymm_smul_one _)
        rw [a3, up_submatrix_finiteIndex] at a2
        have hMulLeftLe := (pow_two_mul_three_and_sq_le_exp k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have hDistLe34 : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine eqv_mono (κ := 2 ^ k) ?_ (s₀ j) (arithmeticAction_mem_and_inv_cancel routing_lower_bound _ (s₀ j)).1 (by nlinarith)
        rw [← hUpEquivariant _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact eqv_trans (eqv_trans (e1 i j) (eqv_mono a2 (hUpBetaMem i j) (arithmeticAction_mem_and_inv_cancel routing_lower_bound _ (hUpBetaMem i j)).1 (hSquareAddFourLeK i)) hKNonneg hKNonneg)
          (eqv_arithmeticAction2 gram_bound_holds (eqv_mono (eqv_symm (e1 i j)) (hUpBetaMem i j) (s₀ j) (by nlinarith)) (hUpBetaMem i j) (s₀ j) hOneLeKSquare _)
          (by linarith) (by linarith)
    refine ⟨hEqvSigma j j _ a1, hEqvSigma j j _ (eqv_symm ?_)⟩
    have a2 := eqv_arithmeticAction2 gram_bound_holds a1 (s₀ j) (arithmeticAction_mem_and_inv_cancel routing_lower_bound _ (s₀ j)).1 hOneLeKFourth (ρ j γ)⁻¹
    rwa [(arithmeticAction_mem_and_inv_cancel routing_lower_bound _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (act2 κ.1 b) = act2 κ.1 (up (lam + 1) b) from
      ((action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hκ h1.1).2.2 _ (isSymm_smul_one _)).symm] at a3
    exact eqv_trans a3 (eqv_arithmeticAction2 gram_bound_holds (eqv_symm a2) a1 (s₀ false) hOneLeKSquare κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := hPairSpec
    simp only [← (intCast_mulVec_eq.matrixBlock p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, hMulLeftLe, hDistLe34⟩ =>
      ⟨a3, B, fun i j => (hMulLeftLe i j).trans (Nat.cast_le.2 this), hDistLe34⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast hOtherNSpec.trans (exp_le_two_pow_of_two_mul_le (n := X ^ c) (by push_cast; linarith))
    simp only [← hDeltaActionSym p hp]
    exact le_trans hPeriod (Submodule.span_mono fun _ ⟨a3, B, hMulLeftLe, hDistLe34⟩ =>
      ⟨a3, B, fun i j => (hMulLeftLe i j).trans (Nat.cast_le.2 this), hDistLe34⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (intCast_mulVec_eq.matrixBlock p hp).2, ← (intCast_mulVec_eq.matrixBlock q hq).2]
    exact hOtherPeriod _ ⟨q, hq, rfl⟩

end MixedShimura2.Special2
