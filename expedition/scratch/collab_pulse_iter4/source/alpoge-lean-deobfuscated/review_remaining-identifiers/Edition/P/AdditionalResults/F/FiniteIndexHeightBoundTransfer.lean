/- Reading edition
Combines height estimates, discriminant bounds and analytic coordinate constructions to
transfer a bound from a larger subgroup to a smaller one with a coset count factor.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.E.ExplicitHeightParameterEstimates
set_option autoImplicit false

open CanonicalHeights2 CanonicalHeights2.P.HeightParameterEstimates Matrix in
theorem CanonicalHeights2.P.subgroup_bound_of_coset_cover (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (hk : CanonicalHeights2.ProjectiveHeightLaws) (ql : CanonicalHeights2.QuadraticHeightLaws) (mod : CanonicalHeights2.DefiningMatrixHeightBound) (height_comparison_of_addition_law : CanonicalHeights2.CanonicalHeightComparison) (polynomial_map_height_bound : CanonicalHeights2.TupleHeightOfDuplicationModel) (vanishing_on_generated_subgroup : CanonicalHeights2.BihomogeneousVanishingPropagation) (exists_subfield_discr_bound_of_fixed : CanonicalHeights2.FixedSubfieldDiscriminantBound) (ker : CanonicalHeights2.TwistedTorsionFiberOfHeightBounds) (height_condition_of_subgroup_vanishing : CanonicalHeights2.BoundedCoordinateDescent) (pairedWordEquiv : CanonicalHeights2.QuarticDoublingAndModelBound)
    (conclusion_of_combined_inputs : CanonicalHeights2.GeneratingHeightLowerBound) (height_condition_of_normalization : CanonicalHeights2.CoordinateHeightImprovement) : CanonicalHeights2.ModelHeightBoundOfLinearDescent := by
  intro ι T D _ _ _ k R β x ξ τ M d S t hd t0 hBoundsPull hS hSBound iso
  obtain ⟨L, G₀, E, -, hL⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨⟨-, pr⟩, hq⟩ := height_comparison_of_addition_law ι T D k R β x ξ τ M L G₀ E
  obtain ⟨hFirst, -, hLast⟩ := ql T _ pr
  have := M.fd
  have d1 : 1 ≤ d := (Module.finrank_pos (R := ℚ) (M := k)).trans_le hd
  have r1 := M.le.1
  replace polynomial_map_height_bound := polynomial_map_height_bound ι T D k R β x ξ τ M
  replace ker := ker ι T D k R β x ξ τ M
  replace height_condition_of_subgroup_vanishing := height_condition_of_subgroup_vanishing ι T D k R β x ξ τ M
  replace pairedWordEquiv := pairedWordEquiv ι T D k R β x ξ τ M
  replace conclusion_of_combined_inputs := conclusion_of_combined_inputs ι T D k R β x ξ τ M
  replace height_condition_of_normalization := fun g (k₁ : GroundField) (_ : NumberField k₁) F => height_condition_of_normalization ι T D k R β x ξ τ M g k₁ F (slotDegree 9 R)
  beta_reduce at polynomial_map_height_bound ker height_condition_of_subgroup_vanishing pairedWordEquiv conclusion_of_combined_inputs height_condition_of_normalization hq hL
  have m := fun j j' h => slot_degree_growth_bounds.1 j j' R R h le_rfl
  have c0 := slot_degree_growth_bounds.2.1 3 R
  have c1 := m 1 3 (by omega)
  have c2 := m 2 3 (by omega)
  have hM46 := m 4 6 (by omega)
  have hM69 := m 6 9 (by omega)
  have hPowerLower := (HeightParameterEstimates.toTensor2 (show 10 ≤ slotDegree 3 R by omega)).trans ((slot_degree_growth_bounds.2.2.1 3 R _ le_rfl).trans (m (3 + 1) 9 (by omega)))
  have hSlotGrowth := slot_degree_growth_bounds.2.1 6 R
  have g1 := lt_ack_right 7 (slotDegree 9 R)
  have g2 : _ ≤ ack 8 R := (slot_degree_growth_bounds.2.2.1 8 _ _ (le_self_add.trans (slot_degree_growth_bounds.2.1 8 (ack 7 (slotDegree 9 R))))).trans (slot_degree_growth_bounds.2.2.2.2.2 7 R (by omega) (by omega)).2
  generalize ack 7 (slotDegree 9 R) = G at height_condition_of_normalization g1 g2
  generalize ack 8 R = W at g2 ⊢
  generalize slotDegree 9 R = κ at height_condition_of_normalization hM69 hPowerLower g1
  generalize slotDegree 6 R = e₆ at ker hM46 hM69 hSlotGrowth
  generalize slotDegree 4 R = e₄ at conclusion_of_combined_inputs hM46
  generalize slotDegree 3 R = c at polynomial_map_height_bound hq c0 c1 c2 hPowerLower
  generalize slotDegree 2 R = w₂ at pairedWordEquiv c2
  generalize slotDegree 1 R = w₁ at height_condition_of_subgroup_vanishing hL c1
  clear m slot_degree_growth_bounds
  replace c0 : R + 16 ≤ c := by omega
  replace hSlotGrowth : 1 ≤ e₆ := by omega
  have hCLeCube : c ≤ c ^ 3 := Nat.le_self_pow three_ne_zero c
  have C1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have hFourLeG : (4 : ℝ) ≤ G := by exact_mod_cast (by omega : 4 ≤ G)
  have hGPos : (0 : ℝ) < G := by linarith
  have wd : ∀ e ≤ G, ∀ b, b ∈ degreeClosure e x {a | a ∈ AddSubgroup.closure S ∧ canonicalHeight3 (ht ∘ x) a ≤ ((G : ℝ) ^ (2 * G)) ^ 2 * t} := fun e he b p hp => by
    have u : ∀ y : ι → Q, (fun r : (Fin e → ι) × (Fin 0 → ι) => p r.1) ⬝ᵥ CanonicalHeights2.toTensor2 (tensorPower e y) (tensorPower 0 y) = p ⬝ᵥ tensorPower e y := fun y => by
      simp [dotProduct, CanonicalHeights2.toTensor2, tensorPower, Fintype.sum_prod_type]
    refine hSBound b e p fun a s => (u _).symm.trans (vanishing_on_generated_subgroup ι ι T x x _ _ e 0 _ S E.ResidueVector E.ResidueVector (fun w r => (u _).trans (hp w ⟨?_,
      (hLast S _ t t0 (fun a s => (hS a s).2) w r).trans (mul_le_mul_of_nonneg_right (sq_monomial_count_le_pow_sq (by omega) he (by omega)) t0)⟩)) a s)
    obtain ⟨l, -, h, rfl⟩ := r
    exact list_sum_mem fun b hb => (h b hb).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  have hOneLePow : (1 : ℝ) ≤ (G : ℝ) ^ (2 * G) := one_le_pow₀ (by linarith)
  obtain ⟨hTraceBounds, hTopGram, hThreeTermRatio⟩ := parameter_bounds_of_tower_factorial_le (c := c) (R := G) (E := e₆) (by omega) (by omega) d1 (by omega) (by omega) le_rfl (by omega) g2
  have hCastEq : ((16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 : ℕ) : ℝ) = 16 * c ^ 2 * G ^ 2 * ((G : ℝ) ^ (2 * G)) ^ 2 * d ^ 3 := by push_cast; rfl
  generalize 16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 = Z at hTraceBounds hTopGram hThreeTermRatio hCastEq
  generalize (G : ℝ) ^ (2 * G) = N at wd hOneLePow hCastEq
  have eq : ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : GroundField) (H : ℝ), 0 ≤ H → (∀ a ∈ AddSubgroup.closure S, canonicalHeight3 (ht ∘ x) a ≤ 4 * (N ^ 2 * t) → Corresponds k₁ (g (x a)) ∧ ht (g (x a)) ≤ H) →
      HasUniformTupleHeightBound ξ (c * (c * (H + 1) + 1)) ∧ ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, Support2 k₁ (F i)) ∧ ∀ a, NonzeroScalarProportional (F *ᵥ tensorPower 4 (g (x a))) (g (x (2 • a))) := fun g k₁ H H0 h =>
    (pairedWordEquiv g k₁ _ H (wd (2 * R) (by omega)) fun a ha n hn => h _ (nsmul_mem ha.1 n) (((congrArg _ (natCast_zsmul a n)).symm.trans (hFirst n a)).trans_le (sq_mul_le_four_mul_of_one_or_two hn (by positivity) ha.2))).imp_left
      fun j n a => ((polynomial_map_height_bound _ j).2 n a).trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c2) (by linarith)) le_rfl) c.cast_nonneg)
  have hTopTuple : ∀ y : ι → Q, Corresponds ⊤ y := fun y => ⟨y, fun _ => IntermediateField.mem_top, 1, one_ne_zero, (one_smul _ _).symm⟩
  have n0 : ∀ H, HasUniformTupleHeightBound ξ H → 0 ≤ H := fun H j => (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 := (hk _ Unit (co L G₀) 0).1
  obtain ⟨V, hUniformBound, hMinimal⟩ : ∃ V, HasUniformTupleHeightBound ξ V ∧ ∀ H, HasUniformTupleHeightBound ξ H → V ≤ H := ⟨sInf {H | HasUniformTupleHeightBound ξ H}, fun n a => le_csInf ⟨_, (eq (.refl _ _) ⊤ (4 * (N ^ 2 * t) + c * (ht (co L G₀) + 1)) (by positivity)
    fun a _ l => ⟨hTopTuple _, (hq a).trans (add_le_add l le_rfl)⟩).1⟩ fun H j => j n a, fun H j => csInf_le ⟨0, n0⟩ j⟩
  have hNV := n0 V hUniformBound
  have hWidthBound : (w₁ : ℝ) ≤ c := Nat.cast_le.2 c1
  obtain ⟨u1, hLeMul, hMonodromy⟩ := scaled_height_and_value_bounds C1 hWidthBound hNV (hL V hUniformBound)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 * c ^ 2 * (V + 1) := ⟨_, rfl⟩
  rw [← hU] at u1 hLeMul hMonodromy
  have hData : IsHeightControlled k x S t U := ⟨t0, hLeMul, hS, fun a => (hq a).trans (add_le_add le_rfl u1)⟩
  have hOneLeZ : (1 : ℝ) ≤ Z := Nat.one_le_cast.2 (by omega)
  have key : V ≤ Z ^ e₆ * (t + 1) := not_lt.1 fun h => by
    obtain ⟨ω, rfl⟩ : ∃ ω : ℝ, G * ω = V := ⟨V / G, mul_div_cancel₀ _ hGPos.ne'⟩
    obtain ⟨hScaledLe, hCapacityLe, hIndexCard, hCostLe, hSizeLe⟩ := height_parameter_bounds_of_scale_le (κ := κ) C1 (by exact_mod_cast hPowerLower) hFourLeG hOneLePow (Nat.one_le_cast.2 d1) t0 hCastEq hU
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeZ (by omega)) (by linarith)).trans h.le)
    have omegaZero : 0 ≤ U / Z := div_nonneg (by linarith) (by linarith)
    obtain ⟨k₁, hK1Le, hK1Discr, fx, hK1Bound⟩ := exists_subfield_discr_bound_of_fixed k (U / Z) M.fd omegaZero
    obtain ⟨g, a1, -, a2⟩ := height_condition_of_subgroup_vanishing S t U hData hSBound
    have hA2 := a2 k₁ fun z hz f => fx z hz fun s hS2 => f s (iso s (ker s Z S t U hBoundsPull (by omega) hData (h.le.trans hMonodromy) hS2))
    have hb : ∀ a, canonicalHeight3 (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * (G * ω) := fun a l =>
      ((a1 _).trans (add_le_add ((hData.2.2.2 a).trans (add_le_add l le_rfl)) (mul_le_mul_of_nonneg_right hWidthBound (by linarith)))).trans hCostLe
    obtain ⟨F, f1, f2⟩ := (eq g k₁ _ (mul_nonneg κ.cast_nonneg hNV) fun a ha l => ⟨hA2 a ha, hb a (l.trans hIndexCard)⟩).2
    obtain ⟨g', hg⟩ := height_condition_of_normalization g k₁ hK1Le F ω (by omega) f1 f2 (indexWeight (IntermediateField.finrank_le_of_le_right hK1Discr) hd omegaZero hK1Bound hScaledLe)
      (fun b p hp => wd G le_rfl b p fun a ha => hp a ⟨hA2 a ha.1, (mul_le_mul_of_nonneg_left ha.2 hGPos.le).trans hCapacityLe⟩) hb
    exact hSizeLe.not_ge (hMinimal _ (eq g' ⊤ _ (div_nonneg hNV κ.cast_nonneg) fun a ha l => ⟨hTopTuple _, hg a (hA2 a ha) (l.trans hIndexCard)⟩).1)
  obtain ⟨f1, f2⟩ := small (d := d) C1 (by exact_mod_cast hTopGram) (Nat.cast_le.2 (by omega)) (by omega) hM46 t0 key fun l =>
    (conclusion_of_combined_inputs (Z ^ (e₆ + 1)) S t U hData (((add_le_add (Nat.cast_le.2 hd) hU.le).trans l).trans_eq (Nat.cast_pow _ _).symm) hSBound).trans_eq (by rw [Nat.cast_pow])
  have hPowLe : (Z : ℝ) ^ (e₆ + 1) ^ 2 * t ≤ (2 * d) ^ W * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hThreeTermRatio) t0
  exact ⟨f1.trans hPowLe, fun n a => (hUniformBound n a).trans (f2.trans hPowLe)⟩
