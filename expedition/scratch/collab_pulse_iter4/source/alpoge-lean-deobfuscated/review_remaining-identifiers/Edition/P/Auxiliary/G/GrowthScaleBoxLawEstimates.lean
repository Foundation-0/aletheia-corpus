/- Reading edition
Gives growth-scale estimates such as log J over J tending to zero, then combines total
variation bounds to show integer linear combinations of jointly box-distributed
coordinates again satisfy box laws.
-/

module
public import P.Auxiliary.B.BoxDistributionTransport

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.Encoding2
open GrowthScale ModularEquidistribution

variable {R : GrowthScale} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendsto_log_J_div_J : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_scale_atTop

theorem eventually_one_le_log_J : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) := by
  filter_upwards [tendsto_scale_atTop.eventually_ge_atTop (Real.exp 1)] with i hi
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hi)).2 hi

theorem eventually_J_le_exp_of_scale {z : ℕ → ℝ} (hz : R.AdmissibleLogWidth z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, eventually_one_le_log_J, eventually_J_pos] with i hz hl hIndexJ
  rw [← Real.log_le_iff_le_exp hIndexJ]
  unfold GrowthScale.logSquaredScale at hz
  nlinarith

theorem linear_form_error_isBigO_inv_J {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.AdmissibleLogWidth x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.IsInverseScaleError fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine isBigO_of_le2 (const_div_J_small 8) (fun i => by positivity) ?_
  filter_upwards [h, eventually_J_le_exp_of_scale hx, eventually_J_pos] with i ⟨hc, h1, h2⟩ hxJ hIndexJ
  have hc0 : (0 : ℝ) < c i := Nat.cast_pos.2 (by omega)
  have hA : a i * Real.exp (y i) / c i * R.J i ≤ Real.exp (x i) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
    linarith
  have t1 : 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) ≤ 4 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) hIndexJ]
    nlinarith
  have t2 : 2 * (c i : ℝ) / Real.exp (y i) ≤ 2 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) hIndexJ]
    nlinarith
  have hExpBound : 2 * (c i : ℝ) / Real.exp (x i + Real.log (c i)) ≤ 2 / R.J i := by
    rw [Real.exp_add, Real.exp_log hc0, div_le_div_iff₀ (by positivity) hIndexJ]
    nlinarith
  have : (8 : ℝ) / R.J i = 4 / R.J i + 2 / R.J i + 2 / R.J i := by ring
  linarith

theorem map_pi_pair_of_ne (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (hNonzero : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hNonzero
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable] at h
  rw [h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem box_of_coprime_linear_form {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} (h : R.JointBoxLaw Z z) {α γ : σ} (hNonzero : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.AdmissibleLogWidth fun i => z α i + Real.log (c i)) :
    R.BoxLaw (constantLift c • Z α + constantLift a • Z γ) fun i => z α i + Real.log (c i) := by
  have hm := h.map_total_variation_is_small fun i v => (c i : ℤ) * v α + a i * v γ
  have hL : ∀ i, (constantLift c • Z α + constantLift a • Z γ) i = fun ω => (c i : ℤ) * Z α i ω + a i * Z γ i ω := fun i => by
    funext ω
    simp only [Pi.add_apply, smul_process_apply]
  refine box_law_of_small_total_variation (fun i => ?_) hs ?_
  · rw [hL i]
    exact ((h.1 α i).pair2 (h.1 γ i)).comp fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2
  refine isBigO_of_le2 (hm.add (linear_form_error_isBigO_inv_J (h.2.1 α) hc)) (fun _ => total_variation_nonneg _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  have hMapEq : (Measure.pi fun β => uniformExpIntervalMeasure (z β i)).map (fun v => (c i : ℤ) * v α + a i * v γ) =
      ((uniformExpIntervalMeasure (z α i)).prod (uniformExpIntervalMeasure (z γ i))).map fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2 := by
    rw [← map_pi_pair_of_ne (fun β => uniformExpIntervalMeasure (z β i)) hNonzero, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  refine (total_variation_triangle _ ((Measure.pi fun β => uniformExpIntervalMeasure (z β i)).map fun v => (c i : ℤ) * v α + a i * v γ) _).trans
    (add_le_add (le_of_eq (by rw [hL i])) ?_)
  rw [hMapEq]
  exact linear_form_box_error_le _ _ hc.1 hac

theorem mod_error_isBigO_inv_J_of_budget {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.ExpBounded (constantLift Q)) (hQ : Q = 1 ∨ R.budget (fun i => Real.log (Q i)) < t) :
    R.IsInverseScaleError fun i => totalVariationDistance ((uniformExpIntervalMeasure (z i)).map fun x => x % (Q i : ℤ)) (uniformMod (Q i)) := by
  rcases hQ with rfl | hQ
  · simp only [Pi.one_apply, Nat.cast_one, map_mod_one_eq_uniformMod_one, total_variation_self]
    exact zero_is_small
  have hAddZero := (tendsto_log_J_div_J (R := R)).add hE.tendsto_log_div.1
  rw [zero_add] at hAddZero
  refine isBigO_of_le2 (small_of_J_mul_le_exp (z := z) (u := Q) ?_) (fun _ => total_variation_nonneg _ _)
    (Eventually.of_forall fun i => tvDist_box_mod_le _ (h1 i))
  filter_upwards [hAddZero.eventually_lt hz hQ, eventually_J_pos] with i hi hIndexJ
  have hQPos : (0 : ℝ) < Q i := Nat.cast_pos.2 (h1 i)
  rw [← add_div, div_lt_div_iff_of_pos_right hIndexJ] at hi
  calc R.J i * Q i = Real.exp (Real.log (R.J i) + Real.log (Q i)) := by
        rw [Real.exp_add, Real.exp_log hIndexJ, Real.exp_log hQPos]
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hi.le

theorem paired_linear_form_mod_estimate {X Y : κ → IntegerProcess} {W : τ → IntegerProcess} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.JointBoxLaw (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.UniformResiduesBelowDepth (Sum.elim (fun k => constantLift u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.budget (w β))) := by
  intro Q h1 hE hQ
  have hk := fun k : κ => (linear_form_error_isBigO_inv_J (a := fun _ => 1) (h.2.1 (.inl k)) hu).add
    ((mod_error_isBigO_inv_J_of_budget ht (h1 (.inl k)) (hE _) (hQ _)).add (mod_error_isBigO_inv_J_of_budget ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))
  have hw := fun β : τ => mod_error_isBigO_inv_J_of_budget (h.2.1 (.inr (.inr β))).tendsto_pairing (h1 (.inr (.inr β))) (hE _) (hQ _)
  unfold GrowthScale.UniformResidues
  refine isBigO_of_le2 (h.2.2.add ((IsInverseScaleError.sum2 hk).add (IsInverseScaleError.sum2 hw))) (fun _ => total_variation_nonneg _ _) ?_
  filter_upwards [hu] with i hu
  have := fun s => isProbabilityMeasure_uniformMod (u := (Q s i : ℤ)) (by exact_mod_cast h1 s i)
  let φ : κ → ℤ × ℤ → ℤ × ℤ := fun k p =>
    ((u i * p.1 + p.2) % (Q (.inl k) i : ℤ), p.1 % (Q (.inr (.inl k)) i : ℤ))
  let ψ : τ → ℤ → ℤ := fun β v => v % (Q (.inr (.inr β)) i : ℤ)
  let F : (κ ⊕ κ ⊕ τ → ℤ) → κ ⊕ κ ⊕ τ → ℤ := fun v =>
    exists_pow_eval_lower_bound (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))
  have hF : (fun ω α => (Sum.elim (fun k => constantLift u • X k + Y k) (Sum.elim X W)) α i ω % (Q α i : ℤ)) =
      fun ω => F fun α => Sum.elim X (Sum.elim Y W) α i ω := by
    funext ω α
    rcases α with k | k | β <;> simp [F, φ, ψ, exists_pow_eval_lower_bound]
  rw [hF]
  refine (total_variation_triangle _ ((Measure.pi fun α => uniformExpIntervalMeasure
      (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) α i)).map F) _).trans
    (add_le_add (tv_map_le (PrimeCoordinates.Loc.stack fun α => h.1 α i) F _) ?_)
  refine (pi_block_map_error_le_sum _ (fun α => uniformMod (Q α i)) φ ψ).trans
    (add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl)
  exact linear_form_pair_mod_error_le (x i) (y i) hu.1 (by exact_mod_cast h1 _ i) (by exact_mod_cast h1 _ i)

end AuxiliaryTheory.GrowthScaleModels.Encoding2
