/- Reading edition
Bounds indicator grid weights above by the level cutoff and below by a scaled height sum,
then derives a lower bound for combined profile weights.
-/

module

public import P.Zeta.E.ExponentialStepWeightIdentities
public import P.Zeta.S.SliceMeasurabilityAndIntegrals
public import P.Zeta.L.LocalRealizabilityBudgets

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le

open ZetaTheory ZetaTheory.GridApproximation ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le.ProjectionDecomposition ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le.SliceIntegrals

theorem wt_nonneg (P : WeightSystem) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ WeightSystem.wt P η m k₀ k₁ := by
  unfold WeightSystem.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))

theorem indicator_grid_weight_le_cutoff (g : ℤ → ℕ) {β₀ η : ℝ} (hβ₀ : 0 < β₀) (hFrickeTransform : β₀ ≤ 1 / 100) (hη : 0 < η)
    (eta_le_one_div_fifty : η ≤ 1 / 100) (m : ℕ) : WeightSystem.wt (WeightSystem.indicatorBelow g) η m 0 (levelCount2 β₀ η) ≤ m := by
  set T := levelCount2 β₀ η with hTEq4
  have hTNonneg : 0 ≤ T := by
    rw [hTEq4, levelCount2]; exact Int.ceil_nonneg (div_nonneg hβ₀.le hη.le)
  have hTEtaLe : (T : ℝ) * η ≤ 2 / 100 := by
    have h1 : (T : ℝ) < β₀ / η + 1 := by rw [hTEq4, levelCount2]; exact Int.ceil_lt_add_one _
    have h2 : (T : ℝ) * η < (β₀ / η + 1) * η := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith
  have hS : Real.exp (T * η) - 1 ≤ 1 := by
    have := Real.exp_le_exp.mpr (hTEtaLe.trans (show (2 / 100 : ℝ) ≤ Real.log 2 by
      have := Real.log_two_gt_d9; linarith))
    rw [Real.exp_log (by norm_num)] at this
    linarith
  unfold WeightSystem.wt
  calc ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T,
        (WeightSystem.indicatorBelow g j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        have hl : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        have hP : (WeightSystem.indicatorBelow g j k : ℝ) ≤ 1 := by
          unfold WeightSystem.indicatorBelow; split_ifs <;> simp
        nlinarith [NNReal.coe_nonneg (WeightSystem.indicatorBelow g j k)]
    _ = m * (Real.exp (T * η) - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_exp_increments_telescope η T hTNonneg]
    _ ≤ m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

theorem scaled_sum_le_indicator_grid_weight {g : ℤ → ℕ} {β₀ η : ℝ} {m : ℕ} (hη : 0 < η) (hg : ∀ k, g k ≤ m) :
    η * ∑ k ∈ Finset.Ico 0 (levelCount2 β₀ η), (g k : ℝ) ≤ WeightSystem.wt (WeightSystem.indicatorBelow g) η m 0 (levelCount2 β₀ η) := by
  unfold WeightSystem.wt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hKNonneg : 0 ≤ k := (Finset.mem_Ico.mp hk).1
  have hDigitSum : ∑ j ∈ Finset.range m, (WeightSystem.indicatorBelow g j k : ℝ) = g k := by
    unfold WeightSystem.indicatorBelow
    simp only [apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_one, NNReal.coe_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range m).filter (fun j => j < g k) = Finset.range (g k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := hg k; omega
    rw [this, Finset.card_range]
  rw [← Finset.sum_mul, hDigitSum, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_exp_increment hη.le hKNonneg) (Nat.cast_nonneg _)


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem combined_profile_weight_sum_lower {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ} (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η n (f t))
    (hβ₀ : 0 < β₀) (hFrickeTransform : β₀ ≤ 1 / 100) (hη : 0 < η) (hEtaLeInvD : η ≤ 1 / (2 : ℝ) ^ g) (hn : 1 ≤ n)
    (hnx : (n : ℝ) ≤ x) (τ : L ≃ₐ[ℚ] L) :
    (2 : ℝ) ^ g / (64 * n) * stageCount2 (Fintype.card (L ≃ₐ[ℚ] L)) n *
        (∑ β : Fin N × Fin n × Fin M, WeightSystem.wt (WeightSystem.indicatorBelow fun k => f β.1 k - β.2.1) η n 0 (levelCount2 β₀ η)) -
      Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (fiftyTimes n + 1) * (4 * n) ≤
      ∑ ν : Fin (goodSliceCard N n M g) ⊕ Fin (badSliceCard N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        WeightSystem.wt (WeightSystem.indicatorBelow (ZetaTheory.combineProfiles L (goodShiftedProfiles (n := n) (M := M) f g) (badSliceProfiles (n := n) (M := M) f g η x) τ ν τ')) η n 0 (levelCount2 β₀ η) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : n ≤ ⌈x⌉₊ := by exact_mod_cast hnx.trans (Nat.le_ceil x)
  have hD : 0 < 2 ^ g := by positivity
  have hEtaLe : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact hEtaLeInvD
  have hr : fiftyTimes n = 50 * n := rfl
  have hOneLeAutCard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hfb : ∀ β : Fin N × Fin n × Fin M, ∀ k, f β.1 k - β.2.1 ≤ n := fun β k =>
    (Nat.sub_le _ _).trans ((hAdmissible22 β.1).1 k)
  obtain ⟨W, hW⟩ : ∃ W : Fin N × Fin n × Fin M → ℝ, ∀ β, W β =
      WeightSystem.wt (WeightSystem.indicatorBelow fun k => f β.1 k - β.2.1) η n 0 (levelCount2 β₀ η) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin N × Fin n × Fin M → Fin (fiftyTimes n + 1) → ℕ → ℝ, ∀ β i α, Q β i α =
      WeightSystem.wt (WeightSystem.indicatorBelow (fullSliceCount (slice (2 ^ g) (64 * n) (tiltedProfileWeights (n := n) f 1 η (fiftyTimes n) 1 β i) α) 1 η ⌈x⌉₊))
        η n 0 (levelCount2 β₀ η) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin N × Fin n × Fin M → Fin (fiftyTimes n + 1) × Fin (2 ^ g) → ℝ, ∀ β p, G β p =
      Q β p.1 p.2 + ((Fintype.card (L ≃ₐ[ℚ] L) - 1 : ℕ) : ℝ) * Q β (Fin.rev p.1) p.2 := ⟨_, fun _ _ => rfl⟩
  have hWtSumEq : ∀ t : Fin (goodSliceCard N n M g), ∑ τ' : L ≃ₐ[ℚ] L, WeightSystem.wt (WeightSystem.indicatorBelow
      (ZetaTheory.combineProfiles L (goodShiftedProfiles (n := n) (M := M) f g) (badSliceProfiles (n := n) (M := M) f g η x) τ (Sum.inl t) τ'))
        η n 0 (levelCount2 β₀ η) = W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × GoodSliceIndex n g)).symm t).1 := by
    intro t
    classical
    simp only [ZetaTheory.combineProfiles]
    rw [Fintype.sum_eq_single τ (fun τ' hτ' => by rw [if_neg hτ', wt_indicator_zero]), if_pos rfl, hW]
    rfl
  have hQb : ∀ (t : Fin (badSliceCard N n M g)) (b : Bool),
      WeightSystem.wt (WeightSystem.indicatorBelow (badSliceProfiles (n := n) (M := M) f g η x t b)) η n 0 (levelCount2 β₀ η) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).1
          (if b then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).2.1.2 : ℕ) := by
    intro t b
    rw [hQ]
    rfl
  have hball : ∀ t : Fin (badSliceCard N n M g), ∑ τ' : L ≃ₐ[ℚ] L, WeightSystem.wt (WeightSystem.indicatorBelow
      (ZetaTheory.combineProfiles L (goodShiftedProfiles (n := n) (M := M) f g) (badSliceProfiles (n := n) (M := M) f g η x) τ (Sum.inr t) τ'))
        η n 0 (levelCount2 β₀ η) = G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).1
          ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).2.1 := by
    intro t
    classical
    simp only [ZetaTheory.combineProfiles, hQb]
    rw [Fintype.sum_eq_add_sum_compl τ, hG]
    have hc : ∀ τ' ∈ ({τ}ᶜ : Finset (L ≃ₐ[ℚ] L)),
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).1
          (if decide (τ' = τ) = true then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).2.1.2 : ℕ) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).1
          (Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).2.1.2 : ℕ) := by
      intro τ' hτ'
      have hTauNe : τ' ≠ τ := by simpa using hτ'
      simp [hTauNe]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_compl, Finset.card_singleton, nsmul_eq_mul]
    simp
  have hGLeW : ∀ y : (Fin N × Fin n × Fin M) × GoodSliceIndex n g, G y.1 y.2.1 ≤ W y.1 := by
    intro y
    obtain ⟨β, ⟨⟨i, α⟩, hy⟩⟩ := y
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨hi, hα, hα'⟩ := hy'
    have hΘ : (0 : ℝ) < 64 * n := by linarith
    have hk := slice_tilted_eq_one f hAdmissible22 hFrickeTransform one_pos hη hr β i hi hΘ hD (α : ℕ) hα hα'
    have hSliceSpec := slice_tilted_of_lower_bound f hAdmissible22 hFrickeTransform one_pos hη hr β i hi hΘ hD (α : ℕ) hα
    have hQLeW : Q β i α ≤ W β := by
      rw [hQ, hW, hk]
      exact wt_indicator_mono (fun k => fullSliceCount_le _ hη _ k) hη.le _ _ _
    have hQRevZero : Q β (Fin.rev i) α = 0 := by
      rw [hQ, hSliceSpec, show fullSliceCount (0 : ℕ → ℝ → ℝ≥0) 1 η ⌈x⌉₊ = fun _ => 0 from funext (fullSliceCount_zero hη _),
        wt_indicator_zero]
    show G β (i, α) ≤ W β
    rw [hG]
    simp only
    rw [hQRevZero, mul_zero, add_zero]
    exact hQLeW
  have hA : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (fiftyTimes n + 1) × Fin (2 ^ g), G β p ≤
      ∑ ν : Fin (goodSliceCard N n M g) ⊕ Fin (badSliceCard N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        WeightSystem.wt (WeightSystem.indicatorBelow (ZetaTheory.combineProfiles L (goodShiftedProfiles (n := n) (M := M) f g) (badSliceProfiles (n := n) (M := M) f g η x) τ ν τ'))
          η n 0 (levelCount2 β₀ η) := by
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun t _ => hWtSumEq t, Finset.sum_congr rfl fun t _ => hball t]
    have eK : ∑ t : Fin (goodSliceCard N n M g), W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × GoodSliceIndex n g)).symm t).1 =
        ∑ y : (Fin N × Fin n × Fin M) × GoodSliceIndex n g, W y.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × GoodSliceIndex n g)).symm.sum_comp (fun y => W y.1)
    have eB : ∑ t : Fin (badSliceCard N n M g), G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).1
        ((Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm t).2.1 =
        ∑ y : (Fin N × Fin n × Fin M) × BadSliceIndex n g, G y.1 y.2.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)).symm.sum_comp (fun y => G y.1 y.2.1)
    rw [eK, eB]
    have eL : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (fiftyTimes n + 1) × Fin (2 ^ g), G β p =
        ∑ y : (Fin N × Fin n × Fin M) × GoodSliceIndex n g, G y.1 y.2.1 +
          ∑ y : (Fin N × Fin n × Fin M) × BadSliceIndex n g, G y.1 y.2.1 := by
      have hGSum : ∀ β, ∑ p : Fin (fiftyTimes n + 1) × Fin (2 ^ g), G β p =
          ∑ p : GoodSliceIndex n g, G β p.1 + ∑ p : BadSliceIndex n g, G β p.1 := fun β => by
        rw [← Finset.sum_subtype (goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n)) (fun _ => Iff.rfl) (G β),
          ← Finset.sum_subtype (goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n))ᶜ (fun _ => Finset.mem_compl) (G β),
          Finset.sum_add_sum_compl]
      rw [Finset.sum_congr rfl fun β _ => hGSum β, Finset.sum_add_distrib,
        ← Fintype.sum_prod_type' (f := fun β (p : GoodSliceIndex n g) => G β p.1),
        ← Fintype.sum_prod_type' (f := fun β (p : BadSliceIndex n g) => G β p.1)]
    rw [eL]
    exact add_le_add (Finset.sum_le_sum fun y _ => hGLeW y) le_rfl
  have hB : ∀ β, ∑ p : Fin (fiftyTimes n + 1) × Fin (2 ^ g), G β p =
      Fintype.card (L ≃ₐ[ℚ] L) * ∑ i : Fin (fiftyTimes n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β
    have hQRevSum : ∑ p : Fin (fiftyTimes n + 1) × Fin (2 ^ g), Q β (Fin.rev p.1) p.2 =
        ∑ p : Fin (fiftyTimes n + 1) × Fin (2 ^ g), Q β p.1 p.2 :=
      (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin (2 ^ g)))).sum_comp
        (fun p : Fin (fiftyTimes n + 1) × Fin (2 ^ g) => Q β p.1 p.2)
    have hsplit : ∑ p : Fin (fiftyTimes n + 1) × Fin (2 ^ g), Q β p.1 p.2 =
        ∑ i : Fin (fiftyTimes n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun α => Q β i α) _
    simp only [hG]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hQRevSum, hsplit, Nat.cast_sub hOneLeAutCard]
    push_cast
    ring
  have hP : ∀ β i, ∑ α ∈ Finset.range (2 ^ g),
      integratedMass (slice (2 ^ g) (64 * n) (tiltedProfileWeights (n := n) f 1 η (fiftyTimes n) 1 β i) α) 1 β₀ ⌈x⌉₊ - 4 * n ≤
        ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β i
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hSliceAux := sum_sliceMass_bound f hAdmissible22 hFrickeTransform one_pos hη hr hn β i hD hEtaLe ⌈x⌉₊ hm
    have hWtSlice : ∀ α ∈ Finset.range (2 ^ g), WeightSystem.wt (WeightSystem.indicatorBelow (fullSliceCount (slice (2 ^ g) (64 * n)
        (tiltedProfileWeights (n := n) f 1 η (fiftyTimes n) 1 β i) α) 1 η ⌈x⌉₊)) η ⌈x⌉₊ 0 (levelCount2 β₀ η) = Q β i α := by
      intro α _
      have hw := (sum_slice_subspaceDist_bound f hAdmissible22 hFrickeTransform one_pos hη hr hn β i hD hEtaLe 2 ⌈x⌉₊ hm).2 α
      rw [hQ, wt_indicator_eq_sum _ _ (fun k => (hw.1 k).trans hm), wt_indicator_eq_sum _ _ hw.1]
    rw [Finset.sum_congr rfl hWtSlice] at hSliceAux
    linarith
  have hCoeffSupport : ∀ β : Fin N × Fin n × Fin M, ∀ j k', WeightSystem.indicatorBelow (fun k => f β.1 k - β.2.1) j k' ≠ 0 →
      0 ≤ k' ∧ (k' + 1) * η ≤ β₀ := by
    intro β j k' h0
    unfold WeightSystem.indicatorBelow at h0
    by_cases hj : j < f β.1 k' - β.2.1
    · exact (hAdmissible22 β.1).2 k' (by omega)
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  obtain ⟨I, hI⟩ : ∃ I : Fin N × Fin n × Fin M → ℕ → ℝ, ∀ β j, I β j =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (profile2 f 1 η β j μ : ℝ) / 1 := ⟨_, fun _ _ => rfl⟩
  have hS : ∀ β, ∑ j ∈ Finset.range ⌈x⌉₊, I β j = W β := by
    intro β
    simp only [hI]
    rw [hW, wt_indicator_eq_sum _ _ (hfb β), ← wt_indicator_eq_sum _ _ (fun k => (hfb β k).trans hm)]
    exact sliceMass_toBoundedStep_eq_wt _ one_pos hη hβ₀ ⌈x⌉₊ (hCoeffSupport β)
  have hSliceSumEq : ∀ β, ∑ i : Fin (fiftyTimes n + 1), ∑ α ∈ Finset.range (2 ^ g), integratedMass (slice (2 ^ g) (64 * n) (tiltedProfileWeights (n := n) f 1 η (fiftyTimes n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (fiftyTimes n + 1), ((fiftyTimes n - i : ℕ) : ℝ)) * W β +
        (fiftyTimes n + 1) * ∑ k' : Fin n, W (β.1, k', β.2.2)) := by
    intro β
    unfold integratedMass
    rw [sum_comm_three, Finset.sum_congr rfl fun j _ => slice_integral_sum_bound f hAdmissible22 hn hFrickeTransform hη (2 ^ g) β j]
    simp only [← hI]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.range ⌈x⌉₊) (t := Finset.univ), hS]
    simp only [hS]
  have hW' : ∑ β : Fin N × Fin n × Fin M, ∑ k' : Fin n, W (β.1, k', β.2.2) = n * ∑ β, W β := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
  have hC : ∑ β : Fin N × Fin n × Fin M, ∑ i : Fin (fiftyTimes n + 1), ∑ α ∈ Finset.range (2 ^ g), integratedMass (slice (2 ^ g) (64 * n) (tiltedProfileWeights (n := n) f 1 η (fiftyTimes n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (fiftyTimes n + 1), ((fiftyTimes n - i : ℕ) : ℝ)) + (fiftyTimes n + 1) * n) *
        ∑ β, W β := by
    rw [Finset.sum_congr rfl fun β _ => hSliceSumEq β, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hW']
    ring
  have hTriangSum : (∑ i : Fin (fiftyTimes n + 1), ((fiftyTimes n - i : ℕ) : ℝ)) = ((fiftyTimes n * (fiftyTimes n + 1) / 2 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => fiftyTimes n - i) (fiftyTimes n + 1)]
    have := Finset.sum_range_reflect (fun i => i) (fiftyTimes n + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  have h1 : ∀ β : Fin N × Fin n × Fin M, (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
      (∑ i : Fin (fiftyTimes n + 1), ∑ α ∈ Finset.range (2 ^ g), integratedMass (slice (2 ^ g) (64 * n) (tiltedProfileWeights (n := n) f 1 η (fiftyTimes n) 1 β i) α) 1 β₀ ⌈x⌉₊) -
        Fintype.card (L ≃ₐ[ℚ] L) * ((fiftyTimes n + 1) * (4 * n)) ≤ ∑ p : Fin (fiftyTimes n + 1) × Fin (2 ^ g), G β p := by
    intro β
    rw [hB β]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (fiftyTimes n + 1)))) => hP β i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hCardNonneg : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 hCardNonneg
    push_cast at h3 ⊢
    linarith
  have hWtTotal : (∑ β : Fin N × Fin n × Fin M, WeightSystem.wt (WeightSystem.indicatorBelow fun k => f β.1 k - β.2.1) η n 0 (levelCount2 β₀ η)) =
      ∑ β, W β := Finset.sum_congr rfl fun β _ => (hW β).symm
  rw [hWtTotal]
  refine le_trans (le_of_eq ?_) (le_trans (Finset.sum_le_sum fun β _ => h1 β) hA)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hC, hTriangSum, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  unfold stageCount2
  push_cast
  ring

end ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le
