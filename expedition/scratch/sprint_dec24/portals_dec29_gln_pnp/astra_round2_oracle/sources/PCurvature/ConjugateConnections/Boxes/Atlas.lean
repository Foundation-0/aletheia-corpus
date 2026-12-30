import PCurvature.ConjugateConnections.Boxes.HolomorphicRows

noncomputable section
namespace PCurvatureTheory.Conjugate.Boxes
open Polynomial Matrix Filter Topology Real Metric Finset
open scoped PowerSeries

variable {F μ κ ι : Type} [Field F] [NumberField F] [Fintype μ] [Fintype κ]

theorem vecMul_le {Z : ℂ → Matrix μ κ ℂ} {a : ℂ} {R : ℝ} (hZ : ∀ x ∈ closedBall a R, ∀ i j, AnalyticAt ℂ (Z · i j) x) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ closedBall a R, ∀ (v : μ → ℂ) (c : ℝ), (∀ i, ‖v i‖ ≤ exp (c * N)) → ∀ j, ‖(v ᵥ* Z x) j‖ ≤ exp ((c + 1) * N) := by
  choose M hM using fun i j => (isCompact_closedBall a R).exists_bound_of_continuousOn fun x hx => (hZ x hx i j).continuousAt.continuousWithinAt
  filter_upwards [eventually_all.2 fun j => const_le (∑ i, M i j)] with N hN x hx v c hv j
  refine le_trans ?_ (hN j c)
  rw [mul_comm, Finset.mul_sum]
  exact norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (hv i) (hM i j x hx)

variable [DecidableEq μ] {Z : ℂ → Matrix μ μ ℂ} {x : ℂ}

theorem analytic_det (hZ : ∀ i j, AnalyticAt ℂ (Z · i j) x) : AnalyticAt ℂ (fun x => (Z x).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hZ _ _)

theorem analytic_inv (hZ : ∀ i j, AnalyticAt ℂ (Z · i j) x) (h : (Z x).det ≠ 0) (i j : μ) : AnalyticAt ℂ (fun x => (Z x)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((analytic_det hZ).inv h).mul (analytic_det fun k l => ?_)
  by_cases h : k = j <;> simp [updateRow_apply, h, analyticAt_const, hZ]

structure Atlas (e : F →+* ℂ) (Y : (F ≃ₐ[ℚ] F) → ℂ → ℂ → Matrix μ μ ℂ) (a : ι → ℂ) (R : ι → ℝ) (m : ι → ι → Matrix μ μ F) : Prop where
  pos (i) : 0 < R i
  le_one (i) : R i ≤ 1
  analytic (τ i) : ∀ x ∈ closedBall (a i) (R i), ∀ k l, AnalyticAt ℂ (Y τ (a i) · k l) x
  det (τ i) : ∀ x ∈ closedBall (a i) (R i), (Y τ (a i) x).det ≠ 0
  trans (τ i j) : ∀ x ∈ ball (a i) (R i), x ∈ ball (a j) (R j) → Y τ (a i) x = Y τ (a j) x * (m i j).map fun y => e (τ y)

variable {e : F →+* ℂ} {Y : (F ≃ₐ[ℚ] F) → ℂ → ℂ → Matrix μ μ ℂ}

theorem exists_atlas {q : ℂ[X]} {c : ℂ → ℂ → Matrix μ μ F} (hY : ∀ τ, Realises q (conj e τ c) (Y τ)) :
    ∃ R m, Atlas e Y (fun a : {a // q.eval a ≠ 0} => a) R m ∧ ∀ a, ∀ x ∈ closedBall a.1 (R a), q.eval x ≠ 0 := by
  have (a : {a // q.eval a ≠ 0}) : ∀ᶠ z in 𝓝 a.1, q.eval z ≠ 0 ∧ ∀ τ, (∀ i j, AnalyticAt ℂ (Y τ a · i j) z) ∧ (Y τ a z).det ≠ 0 ∧
      ∀ᶠ x in 𝓝 z, Y τ a x = Y τ z x * conj e τ c a z := by
    refine (q.continuousAt.eventually_ne a.2).and (eventually_all.2 fun τ => ?_)
    obtain ⟨h, unit, near⟩ := hY τ a a.2
    exact (eventually_all.2 fun i => eventually_all.2 fun j => (h i j).eventually_analyticAt).and
      (((analytic_det h).continuousAt.eventually_ne ((isUnit_iff_isUnit_det _).1 unit).ne_zero).and near)
  choose n _ hn using fun a => (nhds_basis_closedBall_pow (r := 2⁻¹) (by norm_num) (by norm_num)).eventually_iff.1 (this a)
  suffices ∀ a b, ∃ m : Matrix μ μ F, ∀ τ, ∀ x ∈ ball a.1 (2⁻¹ ^ n a), x ∈ ball b.1 (2⁻¹ ^ n b) → Y τ a.1 x = Y τ b.1 x * m.map fun y => e (τ y) by
    choose m hm using this
    exact ⟨_, m, ⟨fun a => by positivity, fun a => pow_le_one₀ (by norm_num) (by norm_num), fun τ a x hx => ((hn a hx).2 τ).1,
      fun τ a x hx => ((hn a hx).2 τ).2.1, fun τ a b => hm a b τ⟩, fun a x hx => (hn a hx).1⟩
  intro a b
  obtain h | ⟨z, ha, hb⟩ := em' (ball a.1 (2⁻¹ ^ n a) ∩ ball b.1 (2⁻¹ ^ n b)).Nonempty
  · exact ⟨0, fun τ x ha hb => (h ⟨x, ha, hb⟩).elim⟩
  refine ⟨(c b z)⁻¹ * c a z, fun τ x xa xb => Matrix.ext fun i j => ?_⟩
  have good a {x} (hx : x ∈ ball _ _) := (hn a (ball_subset_closedBall hx)).2 τ
  let σ : F →+* ℂ := e.comp τ
  have unit : (c b z).det ≠ 0 := fun h => (good b hb).2.1 <| by
    rw [(good b hb).2.2.self_of_nhds, det_mul, show (conj e τ c b z).det = _ from (σ.map_det _).symm, h, map_zero, mul_zero]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (U := ball a.1 _ ∩ ball b.1 _) (fun x hx => (good a hx.1).1 i j)
    (fun x hx => analytic_mul_const (good b hx.2).1 _ i j) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected ⟨ha, hb⟩ ?_ ⟨xa, xb⟩
  filter_upwards [(good a ha).2.2, (good b hb).2.2] with x ha hb
  rw [ha, hb, Matrix.mul_assoc]
  change _ = (Y τ z x * ((c b z).map σ * ((c b z)⁻¹ * c a z).map σ)) i j
  rw [← Matrix.map_mul, mul_nonsing_inv_cancel_left _ _ unit.isUnit]
  rfl

variable {a : ι → ℂ} {R : ι → ℝ} {m : ι → ι → Matrix μ μ F}

theorem Atlas.exists_rows (A : Atlas e Y a R m) (s : Finset ι) (p : s) (b : Matrix μ κ F) {t : ℝ} (t0 : 0 < t) (ht : t ≤ 1 / 4) (c : ℝ) (w : ℕ) :
    ∃ S : _ → Set (s × μ → ℂ[X]), Hull.Boxed₁ (.conj e) S ∧ ∀ τ : F ≃ₐ[ℚ] F, ∀ᶠ N : ℕ in atTop,
      (∀ h : μ → ℂ[X], (∀ i, Size N (exp (-N)) (h i)) →
        (∀ j, PowerSeries.X ^ N ∣ seriesAt (fun x => ((fun k => (h k).eval x) ᵥ* (Y τ (a p) x * b.map fun y => e (τ y))) j) (a p)) →
        ∃ n ≥ w * N, (fun j => part (fun x => ((fun k => (h k).eval x) ᵥ* Y τ (a j.1) x) j.2) (a j.1) n) ∈ S (τ, N)) ∧
      ∀ f ∈ S (τ, N), let u i x k := (f (i, k)).eval x
        (∀ i : s, ∀ x ∈ closedBall (a i) (4⁻¹ * R i), (∀ k, ‖u i x k‖ ≤ exp ((log (‖a i‖ + 2) + 1 + 1) * N)) ∧
          ∀ j : s, x ∈ closedBall (a j) (4⁻¹ * R j) → ∀ k, ‖(u i x - u j x ᵥ* (m i j).map fun y => e (τ y)) k‖ ≤ exp (c * N)) ∧
        ∀ x ∈ closedBall (a p) (t * R p), ∀ k, ‖(u p x ᵥ* b.map fun y => e (τ y)) k‖ ≤ exp ((log (‖a p‖ + 2) + 1 + log (2 * t) + 1 + 1) * N) := by
  let B (i : s) := log (‖a i‖ + 2) + 1
  let E : (s × μ) ⊕ (s × s × μ) ⊕ κ → Ineq F μ s
    | .inl (i, k) => ⟨i, i, Pi.single k 1, 0, 4⁻¹, B i⟩
    | .inr (.inl (i, j, k)) => ⟨i, j, Pi.single k 1, (m i j · k), 4⁻¹, c - 1⟩
    | .inr (.inr k) => ⟨p, p, (b · k), 0, t, B p + log (2 * t) + 1⟩
  obtain ⟨S, boxed, hS⟩ := exists_box e (a ·.1) (A.pos ·.1) E (by rintro (_ | _ | _); exacts [by norm_num [E], by norm_num [E], ⟨t0, ht⟩]) B w
  refine ⟨S, boxed, fun τ => ?_⟩
  have single (k : μ) : (fun x => e (τ x)) ∘ Pi.single k 1 = Pi.single k 1 := by ext l; by_cases h : l = k <;> simp [h]
  have hb x hx := analytic_mul_const (A.analytic τ p x hx) (b.map fun y => e (τ y))
  filter_upwards [hS τ, eventually_all.2 fun i : s => vecMul_le (A.analytic τ i), vecMul_le hb, const_le 2] with N hS le le' two
  refine ⟨fun h size dvd => ?_, fun f hf => ⟨fun i x hi => ⟨fun k => ?_, fun j hj k => ?_⟩, fun x hx k => ?_⟩⟩
  · have small i x (hx : x ∈ closedBall (a i) (R i)) k : ‖(h k).eval x‖ ≤ exp (log (‖a i‖ + 2) * N) := by
      rw [mul_comm, exp_nat_mul, exp_log (by positivity)]
      exact (norm_eval_le (size k) x).trans (pow_le_pow_left₀ (by positivity) (by linarith [norm_le_of_mem_closedBall hx, A.le_one i]) N)
    refine hS.1 (fun x i => (fun k => (h k).eval x) ᵥ* Y τ (a i) x) (fun i k x hx => analytic_row h (A.analytic τ i x hx) k)
      (fun i k x hx => le i x hx _ _ (small i x hx) k) ?_
    rintro (⟨i, k⟩ | ⟨i, j, k⟩ | k) x hi hj <;> dsimp only [E] at hi hj
    · have hx : x ∈ closedBall (a i) (R i) := mem_closedBall.2 (by linarith [A.pos i])
      simpa [E, Ineq.form, single] using le i x hx _ _ (small i x hx) k
    · suffices (E (.inr (.inl (i, j, k)))).form (fun y => e (τ y)) (fun i => (fun k => (h k).eval x) ᵥ* Y τ (a i) x) = 0 by simp [this, exp_nonneg]
      simp only [E, Ineq.form, LinearMap.coe_mk, AddHom.coe_mk, single, dotProduct_single_one]
      rw [A.trans τ i j x (mem_ball.2 (by linarith [A.pos i])) (mem_ball.2 (by linarith [A.pos j])), ← vecMul_vecMul]
      exact sub_self _
    · have := norm_part_sub_le (A.pos p) (fun x hx => analytic_row h (hb x hx) k) (fun x hx => le' x hx _ _ (small p x hx) k) hi (by linarith) N
      rw [eval_part, sum_eq_zero fun l hl => by rw [PowerSeries.X_pow_dvd_iff.1 (dvd k) l (mem_range.1 hl), zero_mul],
        ← exp_log (by positivity : 0 < 2 * t), ← exp_nat_mul, ← exp_add, mul_comm (N : ℝ), ← add_mul, zero_sub, norm_neg, ← vecMul_vecMul] at this
      simpa [E, Ineq.form, -vecMul_vecMul] using! this.trans (two _)
  · simpa [E, Ineq.form, single] using hS.2 f hf (.inl (i, k)) x (by simpa using hi) (by simpa using hi)
  · simpa [E, Ineq.form, single] using! hS.2 f hf (.inr (.inl (i, j, k))) x (by simpa using hi) (by simpa using hj)
  · simpa [E, Ineq.form] using! hS.2 f hf (.inr (.inr k)) x (by simpa using hx) (by simpa using hx)

theorem exists_order {η : ℝ} (hη : 0 < η) (D : ℕ) : ∃ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∃ n ≤ N, δ * N ≤ n ∧ (D + 1) * n ≤ η * N := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((D + 1) / η)
  have k0 : 0 < k := Nat.cast_pos.1 (hk.trans' (by positivity))
  refine ⟨(2 * k)⁻¹, by positivity, (eventually_ge_atTop k).mono fun N hN => ⟨N / k, N.div_le_self k, ?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ (by positivity)]
    norm_cast
    nlinarith [Nat.lt_mul_div_succ N k0, Nat.div_pos hN k0]
  · grw [(div_le_iff₀' hη).1 hk.le, mul_assoc, ← Nat.cast_mul, Nat.mul_div_le]

end PCurvatureTheory.Conjugate.Boxes
