/- Reading edition
Bounds the level three congruence index, proves monotonicity of component bounds and
controls iterations of shifted growth functions by the twenty-first Ackermann function.
-/

import P.SpecialPoints.P.PairedOrbitsAndTwoVarietyBounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.U
open PureShimura2 PureShimura2.HasLocalProductExpansion Matrix Set PureShimuraBounds2.U.isDefinedAtLevel PureShimuraBounds2.K

theorem level_three_index_bound (lv : F.CanonicalHeights2) (D : Datum2) {i : ℕ} (l : 3 ^ (D.n * D.n) ≤ i) : Index2 D.L D.y₀ (level2 D.L D.y₀ 3) i := by
  classical
  refine ⟨fun γ g => isAut_unipotent_real lv (M := 3) g, Finset.univ.image fun m : Fin D.n × Fin D.n → ZMod 3 => Classical.epsilon fun t : IntGL D.n =>
    IsAut2 D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = m, Finset.card_image_le.trans (by simpa using l),
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun p => (γ.1 p.1 p.2 : ZMod 3)), ?_⟩⟩
  suffices k : ∀ t : IntGL D.n, (IsAut2 D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) =
      fun p => (γ.1 p.1 p.2 : ZMod 3)) → t⁻¹ * γ ∈ D.level2 3 from k _ (Classical.epsilon_spec (p := fun t : IntGL D.n => IsAut2 D.L D.y₀ t ∧
        (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = fun p => (γ.1 p.1 p.2 : ZMod 3)) ⟨γ, g, rfl⟩)
  rintro t ⟨a, b⟩
  refine ((lv D 3).1 _).2 ⟨isAut_unipotent_real lv (mul_mem (inv_mem (mem_level_one_of_isAut lv a)) (mem_level_one_of_isAut lv g)), fun i j => ?_⟩
  rw [Units.val_mul, ← t.inv_mul, ← Matrix.mul_sub, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun b (k, j))) _
theorem component_bounds_mono {n : ℕ} {L : LieLattice2 n} {J Γ} {c c' : ℕ → ℕ} (h : HasComponentBounds L J Γ c) (l : ∀ δ, c δ ≤ c' δ) : HasComponentBounds L J Γ c' :=
  fun V v => ⟨(h V v).1, fun δ u => let ⟨a, b, d⟩ := (h V v).2 δ u; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z =>
    ⟨z.1.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t.2⟩, z.2⟩⟩⟩
theorem ack_six_add_le_ack_twenty_one {b t x : ℕ} (h : b ≤ t) (l : x ≤ ack 21 t) : A 1 (x + b) ≤ ack 21 (t + 2) := by
  have := lt_ack_right 21 t
  refine (ack_le_ack (show 6 ≤ 20 by omega) (le_trans ?_ ((ack_mono_left _ (show 2 ≤ 20 by omega)).trans_eq
    (ack_succ_succ 20 t).symm))).trans_eq (ack_succ_succ 20 (t + 1)).symm
  simp only [ack_two]
  change _ ≤ 2 * ack 21 t + 3
  omega
theorem shifted_iterate_le_ack {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (h : ∀ R, ScaleAtLeast65536 R → F R ≤ ack 18 R) {a y : ℕ} (b : ScaleAtLeast65536 a) (l : a + 99 ≤ y) (m : ℕ) :
    (fun d => hxPolar F (d + a))^[m] y ≤ ack 21 (y + m) := by
  induction m with
  | zero => exact (lt_ack_right _ _).le
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := lt_ack_right 21 (y + m)
    obtain ⟨z, e⟩ : ∃ z, ack 21 (y + m) = z + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have b' : ScaleAtLeast65536 (z + 1 + a) := b.trans le_add_self
    have k : ∀ j, (scaleOfGrowthBound g b').affineLineGrading j ≤ ack 19 (z + 1 + a + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
      ((scaleOfGrowthBound g b').succ_of_scale_by_q j).trans_le ((h _ ((scaleOfGrowthBound g b').exists_model_with_given_periods j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
    refine (g.mono.iterate 99 (Nat.add_le_add_right (ih.trans_eq e) a)).trans ((k 99).trans (((ack_mono_right 19 (le_trans ?_
      (ack_mono_left z (show 2 ≤ 20 by omega)))).trans_eq (ack_succ_succ 19 z).symm).trans_eq
        ((congrArg (ack 20) e.symm).trans (ack_succ_succ 20 _).symm)))
    simp only [ack_two]
    omega

theorem adjoin_eq_top_of_tower_generators (fx : GrowthBounds.IsTrivialOn) (lv : F.CanonicalHeights2) (sp : LevelThreeSpecialSetSpec) (defectIdeal : LatticeIndexBound) (adjugateTracePairing : complexEquivalenceExtension) : U.AutomorphicZilberPinkReduction := fun baseInput deriveLe auxStep auxBound mv F ok zeroAddShift n L J Γ s m scaleChain i => by
  have g := ok.inducedMap.1.toMonotoneWithAckermannLowerBound
  have b : ScaleAtLeast65536 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (scaleOfGrowthBound g b).affineLineGrading i := fun i => le_self_add.trans ((scaleOfGrowthBound g b).up (Nat.zero_le i))
  have hScaleBound : ∀ i, Small2 L ((scaleOfGrowthBound g b).affineLineGrading i) := fun i => ⟨scaleChain.1.trans (o i), fun a j k => (scaleChain.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', hFirstCond, hSum⟩ := ok.hyPos n L _ b (hScaleBound 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Datum2, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ hFirstCond⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : isBoundedDatum D ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨(scaleOfGrowthBound g b).exists_model_with_given_periods 1, hScaleBound 1, hSum⟩
  have l : logT 3 ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  obtain ⟨S, N, hSN⟩ := exists_choice_with_source ok.hFinMod
  have up : ∀ j, F ((scaleOfGrowthBound g b).affineLineGrading 1) ≤ (scaleOfGrowthBound g b).affineLineGrading (2 + j) := fun j => ((scaleOfGrowthBound g b).succ_of_scale_by_q 1).ge.trans (scaleOfGrowthBound g b).up
  have u0 := fun j => (ok.inducedMap.1.hAtZero3 _).trans (up j)
  obtain ⟨n1, hnEq, hDegLe, hPeriod, hPeriodSpec⟩ := N.nm D 3 _ sd l
  have : levelPowerOperator (scaleOfGrowthBound g b) ((S.C D).r 3) 2 := ⟨n1.trans (u0 0)⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) D.n 0 := ⟨(hScaleBound 0).1⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (A 27 ((scaleOfGrowthBound g b).affineLineGrading 2)) 5 := ⟨ack_iterate_le g b 2 3 le_rfl⟩
  have hModel := ((S.C D).base 3 three_pos dvd_rfl).1.model
  obtain ⟨α, a1, a2, a3⟩ := G.coordinate_map_of_bracket_preserving (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.inducedMap D D α 0 3 3 _ sd sd l l a1 (fun _ => bounded_polynomial_root_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have dg := ZilberPink3.A.CoordinateRelationDegreeBound.mono ((ZilberPink3.A.maximal_components_count_le fx hModel (δ := (scaleOfGrowthBound g b).affineLineGrading 6) (frameEquations ((scaleOfGrowthBound g b).exists_model_with_given_periods 2) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) defectIdeal adjugateTracePairing
    (PureShimuraBounds2.K.P.predicate_bound_mono gp (u0 0)) hModel) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (V := D.X) ⟨∅, nofun, by simp⟩).2 _
      ⟨⟨((sp S D).sub _ (sp S D).top).1, subset_rfl⟩, fun _ u _ => u.2⟩) (ω' := (scaleOfGrowthBound g b).affineLineGrading 15) (by rw [ZilberPink3.A.levelStepCount]; exact le_affineLineGrading_of_le _ _ _)
  have f1 : Monotone fun d => hxPolar F (d + (scaleOfGrowthBound g b).affineLineGrading 1) := fun _ _ h => g.mono.iterate 99 (Nat.add_le_add_right h _)
  have f2 : Monotone fun δ => (fun d => hxPolar F (d + (scaleOfGrowthBound g b).affineLineGrading 1))^[3 * (scaleOfGrowthBound g b).affineLineGrading 15 + 9] (δ + (scaleOfGrowthBound g b).affineLineGrading 15) :=
    fun _ _ h => f1.iterate _ (Nat.add_le_add_right h _)
  obtain ⟨a, x1, r, θ, ζ, -, hScaledLe, hZetaSpec⟩ := zeroAddShift D _ 3 _ sd (hSN D) l
  obtain ⟨hOneLeY, T, y2, hCubeAux⟩ := ((mv _ _ J m _ hFirstCond).1 Γ s id).1 i
  refine ((mv _ _ J m _ hFirstCond).1 Γ s _).2 (component_bounds_mono (auxBound _ _ _ D.mem _ Γ _ _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 15) (level_three_index_bound lv D (le_affineLineGrading_of_le _ _ _)) ⟨hOneLeY, T, y2.trans (o 15), hCubeAux⟩
    (fun _ _ h => ack_mono_right 6 (Nat.add_le_add_right (f2 h) _)) (auxStep D _ _ _ r θ ζ a ((scaleOfGrowthBound g b).exists_model_with_given_periods 15)
      ⟨n1.trans (u0 13), hnEq.imp fun _ k => ⟨k.1.trans (u0 13), k.2⟩, hDegLe, bounded_polynomial_root_mono hPeriod (u0 13), hPeriodSpec⟩ (x1.trans (up 13)) f2 (G.imported_model_bound_mono2 hScaledLe (up 13)) hZetaSpec
      (deriveLe D _ _ _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 15) (le_affineLineGrading_of_le _ _ _) dg f1 (fun x => (aLeM g (by omega) x).trans (g.mono.iterate 99 le_self_add))
        (baseInput F ok D _ _ sd (hSN D))))) fun δ => ?_)
  have b' : ScaleAtLeast65536 (δ + s + 65536) := le_add_self
  have : levelPowerOperator (scaleOfGrowthBound g b') ((scaleOfGrowthBound g b).affineLineGrading 15) 15 := ⟨g.mono.iterate 15 (Nat.add_le_add_right le_add_self _)⟩
  have : levelPowerOperator (scaleOfGrowthBound g b') δ 0 := ⟨le_self_add.trans le_self_add⟩
  have : levelPowerOperator (scaleOfGrowthBound g b') (A 1 (δ + (scaleOfGrowthBound g b).affineLineGrading 15)) 17 := ⟨ack_iterate_le g b' 16 1 (le_affineLineGrading_of_le _ _ _)⟩
  refine (ack_six_add_le_ack_twenty_one (by omega) (ack_six_add_le_ack_twenty_one (by omega) (shifted_iterate_le_ack g ok.inducedMap.2 ((scaleOfGrowthBound g b).exists_model_with_given_periods 1) ((le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 15).trans le_add_self) _))).trans
    ((ack_mono_right 21 (((le_affineLineGrading_of_le (scaleOfGrowthBound g b') _ 99).trans (G.scale_at_ninety_nine_le_ack_bound g ok.inducedMap.2 _ b')).trans ?_)).trans_eq (ack_succ_succ 21 _).symm)
  exact ((ack_mono_right 20 (le_trans (by omega) (add_add_one_le_ack 21 (δ + s)))).trans_eq (ack_succ_succ 20 _).symm).trans
    (ack_succ_right_le_ack_succ_left 21 _)

end PureShimuraBounds2.U
