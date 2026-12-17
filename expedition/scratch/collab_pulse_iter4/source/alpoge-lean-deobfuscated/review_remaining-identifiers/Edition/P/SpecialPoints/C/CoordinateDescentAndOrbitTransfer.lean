/- Reading edition
Combines canonical height hypotheses, a base supplement, bounded coordinate descent,
equality expansions, and orbit transfer to establish an intermediate reduction statement.
-/

import P.SpecialPoints.M.ModularFormCutOutSets
import P.PureShimura.P.PoincareSeriesLocalApproximation

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FinitenessProof.ChartBounds
open PureShimura2 PureShimura2.HasLocalProductExpansion Set Pointwise PureShimuraBounds2.B.LayeredIndex
attribute [local instance] arithmeticMulAction

theorem grading_rep (lv : PureShimura2.F.CanonicalHeights2) (coordForm : AnalyticFrameCoordinates) (fr : LocalStructureStatement) (exists_bezout_on_zero_locus : B.HasBoundedEqualityExpansion) (hProd5 : B.CutOutOrbitTransfer) : FrobeniusGradingExists :=
    fun D M s r θ ζ b₀ b C C' κ M0 hNilpotentComm weightedMonomial ge hb hKappa fs hC Γ finiteIndex V intCastMulVec r' Θ δ d e K e0 fg _ co replaceActivityBit => by
  classical
  have g1 : Γ ≤ D.level2 1 := fun γ g => mem_level_one_of_isAut lv (finiteIndex.1 γ g)
  obtain ⟨Λ, l1, hLambdaSpec, routingIndexCount, hLambdaIndex⟩ := exists_intermediate_subgroup_eq_product (Λ := D.level2 M) g1 (fun _ u => mem_level_one_of_isAut lv (isAut_unipotent_real lv u)) (norm2 lv)
  obtain ⟨T, t1, t2⟩ := finiteIndex.2
  obtain ⟨-, T', hLower, hUpper⟩ := PureShimuraBounds2.F.index (D := D) lv M0
  obtain ⟨N, U, n1, iSupFinTwoEqMax, hUSpec, hNSpec, hBoundN⟩ := exists_subgroup_normalized_le_inf_coset_reps (H := D.level2 1) (fun γ g => t2 γ (isAut_unipotent_real lv g)) fun γ g => hUpper γ (isAut_unipotent_real lv g)
  have i : Index2 D.L D.y₀ N b := ⟨fun γ g => finiteIndex.1 γ (n1 g), U, hNSpec.trans ((Nat.factorial_le (Nat.mul_le_mul t1 hLower)).trans (by omega)),
    fun γ g => hBoundN γ (mem_level_one_of_isAut lv g)⟩
  obtain ⟨P, -, p⟩ := exists_descent_data_of_normal_subgroup lv coordForm exists_bezout_on_zero_locus hProd5 i finiteIndex n1 hUSpec
  obtain ⟨Q, hQSpec2, q⟩ := exists_descent_data_of_normal_subgroup lv coordForm exists_bezout_on_zero_locus hProd5 i (R := s) ⟨fun γ g => isAut_unipotent_real lv (routingIndexCount g), T, t1, fun γ g => (t2 γ g).imp fun _ u => ⟨u.1, l1 u.2⟩⟩
    (n1.trans l1) hUSpec
  obtain ⟨ι, _, o, oneLeIOne, -, threeLeTwoPow, hCosetReps, hCardEq⟩ := exists_coset_reps_card_eq_index (Λ := D.level2 M) fun γ g => t2 γ (isAut_unipotent_real lv g)
  obtain ⟨k, adjointPairs, hkAddTwo⟩ := co.form
  obtain ⟨k₀, -, -, hK0Spec, -⟩ := weightedMonomial.form
  have kf : ∀ i, CutOutInWeight2 D.L D.y₀ N (s * δ) (o i • V) := fun i =>
    (q.haAux7 (q.c.km (Nat.mul_le_mul_right δ adjointPairs) (cut_out_by_forms_of_cut_out_over_field (fun i => le_partition2 (le_inf n1 iSupFinTwoEqMax) (hkAddTwo i)) replaceActivityBit))).1 _ (hLambdaSpec (threeLeTwoPow i))
  have hInv := p.inv intCastMulVec
  have hLayerInvariant : ∀ m, hbMem Λ (multiplicityLayer (o · • V) m) ⊆ multiplicityLayer (o · • V) m := by
    rintro m _ ⟨μ, u, x, h, rfl⟩
    refine mem_layer_of_injective_matching (fun i i' => (o i')⁻¹ * (μ * o i) ∈ Γ) (fun i w => ?_) (fun i₁ i₂ i' a c => hCardEq _ _ ?_) h
    · obtain ⟨β, a, γ, c, z⟩ := hLambdaIndex _ (mul_mem u (hLambdaSpec (threeLeTwoPow i)))
      obtain ⟨i', v⟩ := hCosetReps β a
      have v' : (o i')⁻¹ * (μ * o i) ∈ Γ := by rw [z, ← mul_assoc]; exact mul_mem v c
      exact ⟨i', v', by rw [← smul_eq_of_inv_mul_mem hInv v', mul_smul]; exact smul_mem_smul_set w⟩
    · simpa [mul_assoc] using mul_mem (inv_mem a) c
  have hLayerSpec := fun m (h : m ∈ Finset.Icc 1 s) =>
    have hLayerBound : CutOutInWeight2 D.L D.y₀ Λ (b ^ 3 * δ) (multiplicityLayer (o · • V) m) := (hLayerInvariant m).antisymm subset_gamma_orbit ▸ q.c'.km (by
      rw [Finset.card_powersetCard, pow_succ b 2, mul_assoc, ← mul_assoc _ s]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right two_pos (oneLeIOne.trans t1)))).trans (by omega)))) (q.haAux7 (cutOut_finset_union fr (Finset.univ.powersetCard m) fun B u =>
          q.bounded_sinter_finset_image kf ((Finset.mem_Icc.1 h).1.trans_eq (Finset.mem_powersetCard.1 u).2.symm))).2
    fs Λ hLambdaSpec routingIndexCount _ _ d e K e0 fg hLayerBound fun σ f x h => by
      have hxMem : x ∈ D.X := hLayerBound.elim fun _ z => (z.2.le h).1
      have m := fun i => arithmeticAction_mem_of_terms lv (inv_mem (threeLeTwoPow i)) hxMem
      obtain ⟨x', x1, hxRat, -⟩ := co.rat σ f x hxMem
      refine ⟨x', mem_layer_of_injective_matching (fun i i' => (σ ∘ ·) '' cone2 D.L D.y₀ Θ {act2 (o i)⁻¹ x} = cone2 D.L D.y₀ Θ {act2 (o i')⁻¹ x'}) (fun i w => ?_)
        (fun i₁ i₂ i' a c => ?_) h, hxRat⟩
      · obtain ⟨y', hYLower, y2, hYUpper⟩ := co.rat σ f _ (m i)
        obtain ⟨β, a, rfl⟩ := weightedMonomial.sep y' hYLower x' x1 (y2.symm.trans ((congrArg _ (cone_invariant_of_level lv hK0Spec le_rfl (inv_mem (threeLeTwoPow i)) x)).trans hxRat))
        obtain ⟨i', c⟩ := hCosetReps β a
        refine ⟨i', hYUpper.trans ?_, ?_⟩
        · rw [← arithmeticAction_mul_apply]
          exact (cone_invariant_of_level lv hkAddTwo inf_le_right (Subgroup.mem_inf.2 ⟨c, mul_mem (inv_mem (threeLeTwoPow i')) a⟩) y').symm
        · rw [← smul_eq_of_inv_mul_mem hInv c]
          exact smul_mem_smul_set (mem_of_galois_conj_cone replaceActivityBit f (mem_smul_set_iff_inv_smul_mem.1 w) hYLower hYUpper)
      obtain ⟨ε, a1, a2⟩ := co.sep _ (m i₁) _ (m i₂) (image_injective.2 σ.injective.comp_left (a.trans c.symm))
      rw [Subgroup.mem_inf] at a1
      have : o i₂ * (ε * (o i₁)⁻¹) = 1 := congrArg Subtype.val (EntrywiseAnalyticAt.P.linear_combination_not_torsion lv hNilpotentComm hxMem ⟨_, mul_mem (threeLeTwoPow i₂) (mul_mem a1.2 (inv_mem (threeLeTwoPow i₁)))⟩ (by
        rw [arithmeticAction_mul_apply, arithmeticAction_mul_apply, ← a2]; exact smul_inv_smul (o i₂) x))
      exact (hCardEq _ _ (by rw [inv_eq_of_mul_eq_one_right this, inv_mul_cancel_right]; exact a1.1)).symm
  obtain ⟨i₀, z⟩ := hCosetReps 1 (one_mem _)
  have a := fun W (w : W ∈ {W | Optimal2 D.L D.y₀ Γ V W}) => (p.lift intCastMulVec w).imp fun y u => And.intro u.1.1 (And.intro u.2
    ((q.opt (y := y) kf i₀ (((one_smul _ V).symm.trans (smul_eq_of_inv_mul_mem hInv z)) ▸ u.1) hLayerInvariant).imp fun m v =>
      And.intro (Finset.mem_Icc.2 ⟨v.1, v.2.1.trans (oneLeIOne.trans t1)⟩) v.2.2))
  have hOneLeB : 1 ≤ b := by have := Nat.factorial_pos (s * M ^ D.n ^ 2); omega
  have hSLeB : s ≤ b := (Nat.le_mul_of_pos_left s (Nat.two_pow_pos s)).trans (by omega)
  have c1 : ∀ e, (b : ℝ) ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e := fun e => by exact_mod_cast hC δ e
  have c2 : (1 : ℝ) ≤ b := by exact_mod_cast hOneLeB
  have hNonneg : 0 ≤ C (b ^ 3 * δ) e * (d : ℝ) ^ (1 / (e : ℝ)) := by positivity
  have hMulLe := (mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (c1 e) (Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))))
  obtain ⟨f1, f2⟩ := q.left_independent_input_proof a fun m h => ⟨(hLayerSpec m h).1, Nat.le_floor (hLayerSpec m h).2.1⟩
  refine ⟨f1, le_trans ?_ hMulLe, fun W w => ?_⟩
  · refine (Nat.cast_le.2 (f2.trans (Nat.mul_le_mul hSLeB (Nat.mul_le_mul_right _ hQSpec2)))).trans ?_
    rw [← mul_assoc, ← pow_two, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hNonneg) (by positivity)
  obtain ⟨y, u, rfl, m, h, w'⟩ := a W w
  obtain ⟨⟨_, ⟨𝒢, hGMem, rfl⟩, hQSpec⟩, _, s1, A, a1, a2, rfl⟩ := (hLayerSpec m h).2.2 _ w'
  obtain ⟨-, -, hIndexSpec, -, le⟩ := exists_bezout_on_zero_locus D N (admissible_of_index i)
  obtain ⟨S₀, s0⟩ := le y u
  obtain ⟨_, _, -, x, ne, -⟩ := u.2.1.mono (subset_gamma_orbit.trans s1.1.2)
  obtain ⟨t, hTMem, rfl⟩ := q.translateWitt (hIndexSpec _ s0.1.1) (hIndexSpec _ ⟨_, a2, ⟨x, ne⟩, rfl⟩) (((q.exists_local_minimal_denominator u s0).unique s1).trans (orbit_is_invariant_family (n1.trans l1) _).symm)
  obtain ⟨t', u1, hLeftCond, hRightCond⟩ := exists_bounded_coset_rep lv ge finiteIndex (routingIndexCount (q.t t hTMem))
  refine ⟨⟨_, ⟨𝒢, fun P m => ⟨(hGMem P m).1.trans ((le_mul_of_one_le_left hNonneg (one_le_pow₀ c2)).trans hMulLe), (hGMem P m).2⟩, rfl⟩,
    q.comp p u l1 (fun Y c g => ?_) hQSpec⟩, _, p.exists_local_minimal_denominator u s0, ?_⟩
  · rintro _ ⟨μ, v₀, x, j, rfl⟩
    obtain ⟨β, v, γ, v', rfl⟩ := hLambdaIndex μ v₀
    have := g (p.inv c ⟨γ, v', x, j, rfl⟩)
    rw [mul_smul]
    exact ⟨arithmeticAction_mem_of_terms lv v this.1, fun P m x w => this.2 P m x ((cone_invariant_of_level lv hK0Spec le_rfl v _).le w)⟩
  refine Eq.subst (motive := ComplexityAtMost2 D.L D.y₀ Γ _) ((gammaOrbit_smul hRightCond).symm.trans ((congrArg (hbMem Γ) (smul_smul (t * t'⁻¹) t' _)).trans ?_))
    (translate_span_bounded lv u1 hLeftCond a1 a2 ?_)
  · rw [inv_mul_cancel_right]
    exact ((congrArg (orbitSet Γ) (action_image_saturation_of_normal hUSpec (routingIndexCount (q.t t hTMem)) _)).trans (orbit_is_invariant_family n1 _)).symm
  have n : D.n * (D.n * b₀ + 1) ^ s ≤ (b ^ 2) ^ κ := by
    refine le_trans ?_ ((Nat.le_self_pow two_ne_zero b).trans (Nat.le_self_pow hKappa.ne' _))
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) s)).trans ((pow_succ' (D.n * b₀ + D.n + 1) s).ge.trans (by omega))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show _ ≤ ((b : ℝ) ^ 2) ^ κ by exact_mod_cast n) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (c1 1) d.cast_nonneg) κ
end PureShimuraBounds2.FinitenessProof.ChartBounds
