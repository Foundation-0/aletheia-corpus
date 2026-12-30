module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderTwist.Places

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.OrderTwist
open TwistBlocks
variable {R : Regime} {σ : Type} [Fintype σ]

theorem exists_dist_le (W : LimData R) {Z : σ → IntVariableSeq} (h : LimData.Fam R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.dist_K_sq h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.κ_pos.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

omit [Fintype σ] in
theorem abs_ordWt_floor_sub (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(ordWt o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • ordWt o t) p| ≤ 1 := by
  simp only [ordWt, sing, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

theorem exists_depth (W : LimData R) {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      Stable W Z z k (ordWt o fun α => k α) (e * r) ∧
      dist (W.K Z (ordWt o fun α => k α)) ((r : ℝ≥0) • W.K Z (ordWt o t)) ≤ e * r := by
  have fam := LimData.Fam.of_config h
  obtain ⟨C, hC⟩ := exists_dist_le W fam
  have big : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, ∀ᶠ r : ℕ in atTop, c ≤ r * s := fun hs c =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually_ge_atTop c
  obtain ⟨r, hr, one, far, step⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun α =>
    big (NNReal.coe_pos.2 (ht α)) 1).and ((big he C).and (W.dist_nu_congr_ord (σ := σ) (∑ α, t α) he)))).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr, fun α => ⟨Nat.floor_pos.2 (one α), hk α⟩,
    fun P Z₂ hP hg h₂ hc => step o _ (fun α => (hk α).trans ?_) hP hg (tower_sizes z) h h₂ hc, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun α => (t α : ℝ)) (fun α _ => (t α).coe_nonneg) (Finset.mem_univ α))
      r.cast_nonneg
  · rw [← W.K_smul fam, mul_comm e]
    exact (hC _ _ (abs_ordWt_floor_sub o t r)).trans far

theorem exists_twist {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c) {Z : σ → IntVariableSeq} {z} (h : R.Config Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.sz (z α)) {e v : ℝ} (he : 0 < e) (hv : 0 < v) :
    ∃ τ : W.toLimData.Twist, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (nrm (W.K Z (ordWt o t)) + 2 * e) ∧
      ∀ x, ip x (W.K Z (ordWt o t)) - (v * nrm (W.K Z (ordWt o t)) + 2 * e) * nrm x ≤ τ.gain x := by
  set ω := W.K Z (ordWt o t)
  obtain ⟨r, k, hr, hk, st, close⟩ := exists_depth W.toLimData h o (fun α => (ht α).1) he
  obtain ⟨m, hm, hm'⟩ := exists_count one_pos hv
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have rate : ∀ α, m * (k α * (v / r)) < R.sz (z α) := fun α => by
    have hα : (0 : ℝ) < t α := (ht α).1
    calc m * (k α * (v / r)) ≤ m * (r * t α * (v / r)) := by gcongr; exact (hk α).2
      _ = m * v * t α := by field_simp
      _ < 1 * t α := by gcongr
      _ ≤ R.sz (z α) := (one_mul _).trans_le (ht α).2
  obtain ⟨u, pt, ok, cop, sqf, fixed, near⟩ := exists_places W h st (fun α => (hk α).1) m (div_pos hv hr') rate
  have near' : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ r * (2 * e) := fun β => by
    have := (dist_triangle _ _ _).trans (add_le_add (near β) ((W.ν_lip _ _ _ (ok β).1).trans close))
    linarith
  have h𝔞 : ∀ β, (LimitPlaceIndex.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (nrm ω + 2 * e) := fun β => by
    have h₁ := dist_base_le W.toLimData (ok β).1 _ _ (near' β)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans_eq ?_) hv.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => cop i h, sqf, fixed, _, h𝔞⟩,
    hm.le, rfl, fun x => ?_⟩
  have one : ∀ β, v * (ip x ω - 2 * e * nrm x) ≤ (LimitPlaceIndex.fin (u β)).depth R * W.auxiliaryFunction₃ _ x (pt β) := fun β => by
    rw [(ok β).2]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (le_busemann_of_near W.toLimData (ok β).1 x _ _ (near' β)) (div_pos hv hr').le)
    rw [NNReal.coe_natCast]
    field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_sub] at total
  refine le_trans ?_ total
  have round : (1 - m * v) * ip x ω ≤ v * (nrm x * nrm ω) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (BoxCone.abs_cone_inner_le x ω) (abs_nonneg _) hv.le
  have tail : m * v * (2 * e * nrm x) ≤ 2 * e * nrm x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith

theorem exists_rate (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

theorem rpow_mul_le {m v : ℝ} (hm : 0 ≤ m) (hv : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hv]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hv.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))

end AbcFoundations.Heights.OrderTwist
