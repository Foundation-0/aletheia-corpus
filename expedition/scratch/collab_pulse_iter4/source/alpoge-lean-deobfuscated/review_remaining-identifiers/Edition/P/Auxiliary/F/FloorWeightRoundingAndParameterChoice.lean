/- Reading edition
Shows unit weight perturbations move combined vectors boundedly, floor rounding of block
weights errs by at most one, and selects integer scalings and small parameters giving
stable local approximation data.
-/

module

public import P.Auxiliary.S.StableCoprimeBlockApproximation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.Approximation13
open ExpBounds
variable {R : GrowthScale} {σ : Type} [Fintype σ]

theorem exists_dist_bound_of_weight_diff_le_one (W : HeightModel R) {Z : σ → IntegerProcess} (h : HeightModel.StructuralData R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) →
      dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨1 + ∑ α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, ((min (j : ℕ) j' + 1) * W.κ : ℝ),
    fun a a' ha => ?_⟩
  nlinarith [sq_nonneg (dist (W.K Z a) (W.K Z a') - 1), (W.dist_combination_sq_eq_sum h a a').trans_le
    (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ =>
      mul_le_of_le_one_left (mul_nonneg (by positivity) W.growth.le)
        (by nlinarith [abs_le.1 (ha (α, j)), abs_le.1 (ha (α, j'))]))]

omit [Fintype σ] in
theorem floor_block_weights_error_le_one (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(blockLevelWeights o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • blockLevelWeights o t) p| ≤ 1 := by
  simp only [blockLevelWeights, levelWeight, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t p.1)
    rw [abs_le]; constructor <;> linarith
  · simp

theorem exists_integer_block_weight_approximation (W : HeightModel R) {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      BoundedTensorSublattice W Z z k (blockLevelWeights o fun α => k α) (e * r) ∧
      dist (W.K Z (blockLevelWeights o fun α => k α)) ((r : ℝ≥0) • W.K Z (blockLevelWeights o t)) ≤ e * r := by
  have hF := HeightModel.StructuralData.of_joint_box_law h
  obtain ⟨C, hC⟩ := exists_dist_bound_of_weight_diff_le_one W hF
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev : ∀ᶠ r : ℕ in atTop, (∀ α, 1 ≤ (r : ℝ) * t α) ∧ C ≤ e * r ∧ 0 < r := by
    refine (eventually_all.2 fun α => (hN.eventually_ge_atTop (1 / t α)).mono fun r hr => ?_).and
      (((hN.eventually_ge_atTop (C / e)).mono fun r hr => ?_).and (eventually_gt_atTop 0))
    · rwa [div_le_iff₀ (NNReal.coe_pos.2 (ht α))] at hr
    · rw [div_le_iff₀ he] at hr; linarith
  obtain ⟨r, hr, hr1, hr2, hr0⟩ := ((W.eventually_block_dist_le_epsilon_mul (σ := σ) _ he).and ev).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr0, fun α => ⟨Nat.floor_pos.2 (hr1 α), hk α⟩,
    fun P Z₂ hP hG hc => hr o _ (fun α => (hk α).trans (by
      gcongr; exact Finset.single_le_sum (fun β _ => (t β).2) (Finset.mem_univ α))) hP hG
      (tower_constants_of_shift_range z) h hc, ?_⟩
  rw [← W.combination_smul hF]
  exact (hC _ _ (floor_block_weights_error_le_one o t r)).trans hr2

theorem exists_local_data_approx_blocks {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c) {Z : σ → IntegerProcess} {z} (h : R.JointBoxLaw Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.budget (z α)) {e v : ℝ} (he : 0 < e)
    (hWitness : 0 < v) :
    ∃ τ : W.toHeightModel.LocalPointData, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (norm2 (W.K Z (blockLevelWeights o t)) + 2 * e) ∧
      ∀ x, pairing2 x (W.K Z (blockLevelWeights o t)) - (v * norm2 (W.K Z (blockLevelWeights o t)) + 2 * e) * norm2 x ≤ τ.weightedBusemannSlopeSum x := by
  set ω := W.K Z (blockLevelWeights o t)
  obtain ⟨r, k, hr0, hk, st, hd⟩ := exists_integer_block_weight_approximation W.toHeightModel h o (fun α => (ht α).1) he
  set m := ⌈1 / v - 1⌉₊
  have h1 : 1 - v ≤ m * v := by
    have := Nat.le_ceil (1 / v - 1); rw [sub_le_iff_le_add, div_le_iff₀ hWitness] at this; nlinarith
  have h2 : (m : ℝ) * v < 1 := by
    rcases le_or_gt (1 / v - 1) 0 with h0 | h0
    · simp [m, Nat.ceil_eq_zero.2 h0]
    · have := Nat.ceil_lt_add_one h0.le; rwa [sub_add_cancel, lt_div_iff₀ hWitness] at this
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  set w := v / r
  have hw : 0 < w := div_pos hWitness hr
  have hwr : w * r = v := div_mul_cancel₀ _ hr.ne'
  obtain ⟨u, pt, hpt, hcop, hsq, hfix, hBound⟩ :=
    exists_coprime_block_fixed_points W h st (fun α => (hk α).1) m hw fun α =>
    calc (m : ℝ) * (k α * w) ≤ m * (r * t α * w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hk α).2 hw.le) m.cast_nonneg
      _ = t α * (m * v) := by linear_combination (m * t α : ℝ) * hwr
      _ < t α * 1 := mul_lt_mul_of_pos_left h2 (NNReal.coe_pos.2 (ht α).1)
      _ ≤ _ := by rw [mul_one]; exact (ht α).2
  have hDistLe : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ e * r + e * r := fun β =>
    (dist_triangle _ _ _).trans (add_le_add (hBound β) ((W.dist_le3 _ _ _ (hpt β).1).trans hd))
  refine ⟨⟨m, u, pt, fun β => (hpt β).1, fun β β' hNe => ?_, hsq, hfix, v * (norm2 ω + 2 * e),
    fun β => ?_⟩, h2.le, rfl, fun x => ?_⟩
  · simp only [Place2.IsCoprime2]; exact Eventually.of_forall fun i => hcop i hNe
  · rw [(hpt β).2]
    have hb := dist_local_zero_le_of_dist_le W.toHeightModel (hpt β).1 ω (r : ℝ≥0) (hDistLe β)
    push_cast at hb
    linear_combination mul_le_mul_of_nonneg_left hb hw.le + (norm2 ω + 2 * e) * hwr
  have hb : ∀ β, w * (r * pairing2 x ω - norm2 x * (e * r + e * r)) ≤
      (Place2.fin (u β)).depth R * W.busemannSlope _ x (pt β) := fun β => by
    rw [(hpt β).2]
    have := local_pairing_lower_of_dist_le W.toHeightModel (hpt β).1 x ω (r : ℝ≥0) (hDistLe β)
    push_cast at this
    exact mul_le_mul_of_nonneg_left this hw.le
  refine le_trans ?_ (Finset.sum_le_sum fun β _ => hb β)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hI := (le_abs_self _).trans (GramCone.abs_inner_le_norm_mul_norm x ω)
  have h0 : 0 ≤ norm2 x := dist_nonneg
  have h3 : (0 : ℝ) ≤ 1 - m * v := by linarith
  linear_combination mul_le_mul_of_nonneg_left hI h3 + mul_le_mul_of_nonneg_right
    (by linarith : 1 - m * v ≤ v) (mul_nonneg h0 (dist_nonneg : 0 ≤ norm2 ω)) +
    mul_nonneg h3 (mul_nonneg (mul_nonneg zero_le_two he.le) h0) -
    (m * (pairing2 x ω - 2 * e * norm2 x)) * hwr

theorem exists_pos_mul_and_rpow_le (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h := (((continuous_id.mul continuous_const : Continuous fun v : ℝ => v * M).tendsto' 0 0
    (zero_mul M)).eventually (ge_mem_nhds hε)).and
    (((continuous_const.mul (Real.continuous_rpow_const (by norm_num)) :
      Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by norm_num)).eventually
        (ge_mem_nhds hε))
  obtain ⟨v, ⟨h1, h2⟩, hWitness⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨v, hWitness, h1, h2⟩

theorem rpow_three_quarters_mul_le {m v : ℝ} (hm : 0 ≤ m) (hWitness : 0 < v) (h : m * v ≤ 1) :
    m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  calc m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow hm hWitness.le, mul_assoc, ← Real.rpow_add hWitness]; norm_num
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one (by positivity) h (by norm_num))

end AuxiliaryTheory.GrowthScaleModels.Approximation13
